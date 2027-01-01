module
public import Tsunagi.Syntax
public import Tsunagi.Door
public import Tsunagi.Data.Digits
/-! What a program counts and measures, for Prometheus. `tsu counter orders "orders that were taken" (kind : text)` makes a part `orders`, which takes `kind` and counts one more. All numbers are in one cell, and `page` writes them down in the text format of Prometheus, together with what Linux says of the program: processor time, memory, and how much is open.

How somebody gets that page is not said here: `httpMetrics` in `tsunagi-http` answers with it. -/

@[expose] public section
namespace Tsunagi.metrics

/-! ## The numbers -/

inductive Kind | counter | gauge | histogram
  deriving DecidableEq, Repr
def Kind.text : Kind → String | .counter => "counter" | .gauge => "gauge" | .histogram => "histogram"

/-- What is declared: all that does not change. -/
structure Metric where
  /-- As Prometheus sees it, with its unit and `_total`. -/
  name : String
  help : String
  kind : Kind
  labels : List String := []
  /-- For a histogram: the bounds of its buckets in milliseconds, the smallest first. -/
  bounds : List Nat := []
  deriving Repr

/-- From a thousandth of a second to ten seconds. -/
def usualBounds : List Nat := [1, 2, 5, 10, 25, 50, 100, 250, 500, 1000, 2500, 5000, 10000]

inductive Value where
  | number (n : Int)
  /-- How many were in each bucket and not in the one before it, with one more bucket for all that took longer, and the sum in milliseconds. -/
  | times (counts : Array Nat) (sum : Nat)
  deriving Repr

inductive Change where
  | add (n : Int)
  | set (n : Int)
  | took (milliseconds : Nat)
  deriving Repr

/-- Which bucket. What took 4 milliseconds took less than 5, so with a bound of 4 it is in the next one: a bucket never has something in it that took longer than it says. -/
def bucket (bounds : List Nat) (milliseconds : Nat) : Nat := (bounds.findIdx? (milliseconds < ·)).getD bounds.length

def Value.start (m : Metric) : Value := match m.kind with
  | .counter | .gauge => .number 0
  | .histogram => .times (.replicate (m.bounds.length + 1) 0) 0
def Value.change (m : Metric) : Value → Change → Value
  | .number n, .add more => .number (n + more)
  | .number _, .set n => .number n
  | .times counts sum, .took t => .times (counts.modify (bucket m.bounds t) (· + 1)) (sum + t)
  | v, _ => v

/-- All numbers of one name, by the values of its labels. -/
structure Family where
  metric : Metric
  series : Std.HashMap (List String) Value := ∅
  /-- How often something was not counted, since there are too many different labels, or another metric has the same name. -/
  lost : Nat := 0

/-- Taken apart, so that it changes in place. -/
def Family.change (most : Nat) (m : Metric) (labels : List String) (c : Change) : Family → Family
  | ⟨metric, series, lost⟩ =>
    if metric.kind != m.kind || metric.labels != m.labels then ⟨metric, series, lost + 1⟩
    else if series.contains labels then ⟨metric, series.modify labels (·.change m c), lost⟩
    else if series.size < most then ⟨metric, series.insert labels ((Value.start m).change m c), lost⟩
    else ⟨metric, series, lost + 1⟩

/-- **However many different labels come, no more than `most` are kept**, so whoever can choose one cannot fill the memory. -/
theorem Family.change_fits (f : Family) (most : Nat) (m : Metric) (labels : List String) (c : Change) (h : f.series.size ≤ most) :
    (f.change most m labels c).series.size ≤ most := by
  simp only [Family.change]
  split
  · exact h
  · split
    · simpa only [Std.HashMap.size_modify] using h
    · split
      · have := Std.HashMap.size_insert_le (m := f.series) (k := labels) (v := (Value.start m).change m c)
        simp only; omega
      · exact h

structure State where
  families : Std.HashMap String Family := ∅
  /-- How many different labels each metric may have. -/
  most : Nat := 1000
  /-- When the program began, in milliseconds since 1970. -/
  began : Option Nat := none

def State.change : State → Metric → List String → Change → State
  | ⟨families, most, began⟩, m, labels, c =>
    if families.contains m.name then ⟨families.modify m.name (·.change most m labels c), most, began⟩
    else ⟨families.insert m.name (({ metric := m } : Family).change most m labels c), most, began⟩

/-! ## How they are written -/

/-- What stands between the quotes of a label. -/
def labelChar : Char → List Char
  | '\\' => ['\\', '\\']
  | '"' => ['\\', '"']
  | '\n' => ['\\', 'n']
  | c => [c]
def labelChars (l : List Char) : List Char := l.flatMap labelChar

/-- How Prometheus reads a label: up to the first quotation mark that has no `\` before it. It gives the value, and what comes after it. -/
def readLabel : List Char → Option (List Char × List Char)
  | '"' :: rest => some ([], rest)
  | '\\' :: '\\' :: rest => (readLabel rest).map fun (l, r) => ('\\' :: l, r)
  | '\\' :: '"' :: rest => (readLabel rest).map fun (l, r) => ('"' :: l, r)
  | '\\' :: 'n' :: rest => (readLabel rest).map fun (l, r) => ('\n' :: l, r)
  | '\\' :: _ => none
  | '\n' :: _ => none
  | c :: rest => (readLabel rest).map fun (l, r) => (c :: l, r)
  | [] => none
/-- **Whatever stands in a label, it is read as the same again, and ends where it should.** So nobody can write a line of their own with it. -/
theorem readLabel_labelChars (l rest : List Char) : readLabel (labelChars l ++ '"' :: rest) = some (l, rest) := by
  induction l with
  | nil => simp [labelChars, readLabel]
  | cons c l ih =>
    have one : labelChars (c :: l) = labelChar c ++ labelChars l := rfl
    rw [one, List.append_assoc]
    generalize labelChars l ++ '"' :: rest = t at ih ⊢
    unfold labelChar
    split
    · simp [readLabel, ih]
    · simp [readLabel, ih]
    · simp [readLabel, ih]
    · next a b d =>
      simp only [List.cons_append, List.nil_append]
      rw [readLabel.eq_def]
      split <;> simp_all

/-- Mostly there is nothing to mark. -/
def labelText (s : String) : String := if s.any (fun c => c == '\\' || c == '"' || c == '\n') then .ofList (labelChars s.toList) else s
/-- What is said of a metric is one line. -/
def helpText (s : String) : String := (s.replace "\\" "\\\\").replace "\n" "\\n"
/-- Milliseconds as seconds, `0.25`. -/
def seconds (milliseconds : Nat) : String :=
  let after := (digits.padded 3 (milliseconds % 1000)).dropEndWhile (· == '0') |>.toString
  if after.isEmpty then s!"{milliseconds / 1000}" else s!"{milliseconds / 1000}.{after}"

/-- `{kind="a",route="/"}`, or nothing. -/
def labelsText (all : List (String × String)) : String :=
  if all.isEmpty then "" else "{" ++ ",".intercalate (all.map fun (name, value) => s!"{name}=\"{labelText value}\"") ++ "}"
def headText (m : Metric) : String := s!"# HELP {m.name} {helpText m.help}\n# TYPE {m.name} {m.kind.text}\n"

def Value.write (m : Metric) (labels : List String) (out : String) : Value → String
  | .number n => out ++ m.name ++ labelsText (m.labels.zip labels) ++ " " ++ toString n ++ "\n"
  | .times counts sum =>
    let own := m.labels.zip labels
    -- Prometheus wants in each bucket all that were in those before it as well.
    let (out, all) := (m.bounds.zip counts.toList).foldl (init := (out, 0)) fun (out, before) (bound, n) =>
      (out ++ m.name ++ "_bucket" ++ labelsText (own ++ [("le", seconds bound)]) ++ " " ++ toString (before + n) ++ "\n", before + n)
    let all := all + counts.getD m.bounds.length 0
    let last := labelsText own
    out ++ m.name ++ "_bucket" ++ labelsText (own ++ [("le", "+Inf")]) ++ s!" {all}\n" ++ m.name ++ "_sum" ++ last ++ s!" {seconds sum}\n" ++ m.name ++ "_count" ++ last ++ s!" {all}\n"

def before : List String → List String → Bool
  | [], _ => true
  | _, [] => false
  | a :: l, b :: r => if a == b then before l r else a < b
def Family.write (f : Family) (out : String) : String :=
  (f.series.toList.mergeSort fun a b => before a.1 b.1).foldl (init := out ++ headText f.metric) fun out (labels, v) => v.write f.metric labels out

/-- What Linux says of the program. What it did not say is missing. -/
structure Process where
  milliseconds : Option Nat := none
  /-- The bytes of memory now, those that are asked for, and how much is open. -/
  now : Option (Nat × Nat × Nat) := none
  /-- The connections of `serve` and `door`. -/
  connections : Nat := 0

/-- The names are those that programs in other languages have too, so that what others have made for them fits. -/
def Process.write (p : Process) (began : Option Nat) : String :=
  let one (kind : Kind) (name help value : String) := headText { name, help, kind } ++ s!"{name} {value}\n"
  (match p.milliseconds with | some t => one .counter "process_cpu_seconds_total" "Processor time of this program, in seconds." (seconds t) | none => "")
  ++ (match p.now with
    | some (memory, asked, opened) => one .gauge "process_resident_memory_bytes" "Memory that this program uses, in bytes." (toString memory)
      ++ one .gauge "process_virtual_memory_bytes" "Memory that this program has asked for, in bytes." (toString asked)
      ++ one .gauge "process_open_fds" "Files, connections and all else that is open." (toString opened)
    | none => "")
  ++ (match began with | some t => one .gauge "process_start_time_seconds" "When this program began, in seconds since 1970." (seconds t) | none => "")
  ++ one .gauge "tsunagi_connections" "Connections of clients." (toString p.connections)

def lostMetric : Metric := { name := "tsunagi_metrics_lost_total", help := "What was not counted, since the metric has too many different labels, or two have the same name.", kind := .counter, labels := ["metric"] }
def State.write (s : State) (p : Process) : String :=
  let all := (s.families.toList.map (·.2)).mergeSort fun a b => a.metric.name ≤ b.metric.name
  let lost := all.filter (·.lost > 0)
  let out := all.foldl (fun out f => f.write out) (p.write s.began)
  if lost.isEmpty then out else lost.foldl (init := out ++ headText lostMetric) fun out f => (Value.number f.lost).write lostMetric [f.metric.name] out

/-! ## Operations -/

tsu cell state : State := {}

/-- changes one number -/
tsu function change (metric : Metric, labels : texts, by_ : Change) -> ok writes state := ok (state.change metric labels by_)
/-- One thing to count. -/
structure Entry where
  metric : Metric
  labels : List String
  change : Change
abbrev Entries := List Entry
/-- changes several at once, for libraries that know what they count -/
tsu function changeAll (all : Entries) -> ok writes state := ok (all.foldl (fun s e => s.change e.metric e.labels e.change) state)
/-- how many different labels each metric may have. It is 1000 if nothing is said. What comes after that is not counted, and `tsunagi_metrics_lost_total` says how often that was -/
tsu function limitLabels (most : nat) -> ok writes state := ok { state with most }

tsu function beganAt (milliseconds : nat) -> ok writes state := ok { state with began := some (state.began.getD milliseconds) }
/-- keeps this moment as the begin of the program, `process_start_time_seconds`. Only the first time counts -/
tsu part begin -> ok
  clockMilliseconds
  beganAt
  return ok

tsu function unknown (connections : nat) -> ok (process : Process) reads door.guests := ok { connections := connections + guests }
tsu function withTime (process : Process, milliseconds : nat) -> ok (process : Process) := ok { process with milliseconds := some milliseconds }
tsu function withNow (process : Process, memory : nat, asked : nat, opened : nat) -> ok (process : Process) := ok { process with now := some (memory, asked, opened) }
tsu function written (process : Process) -> ok (text : text) reads state := ok (state.write process)
/-- all numbers as Prometheus reads them, and what Linux says of this program -/
tsu part page -> ok (text : text)
  serving tasks=connections
  unknown
  usage memory=highest
    | ok => withTime
    | err => written; return ok
  usageNow
    | ok => withNow
    | err => written; return ok
  written
  return ok

/-! ## Declarations -/

/-- What a label can be. It is a text in the end. -/
class Label (α : Type) where
  text : α → String
instance : Label String := ⟨id⟩
instance : Label Nat := ⟨toString⟩
instance : Label Int := ⟨toString⟩
instance : Label Bool := ⟨fun b => if b then "true" else "false"⟩

/-- `tsu counter orders "orders that were taken" (kind : text)` makes the parts `orders`, which counts one more, and `orders.add`, which takes an `amount` as well. For Prometheus it is `orders_total`, with the namespace before it. -/
syntax (name := tsuCounter) (docComment)? "tsu " &"counter " ident ppSpace str (ppSpace Core.tsuCtx)? : command
/-- `tsu gauge waiting "who waits"` makes the parts `waiting`, which takes the `value` that it has now, and `waiting.up` and `waiting.down`, for one more and one less. -/
syntax (name := tsuGauge) (docComment)? "tsu " &"gauge " ident ppSpace str (ppSpace Core.tsuCtx)? : command
/-- `tsu histogram packing "how long it takes to pack"` makes a part `packing` that takes `milliseconds`. For Prometheus it is `packing_seconds`. `below 10, 100, 1000` has other bounds, in milliseconds. -/
syntax (name := tsuHistogram) (docComment)? "tsu " &"histogram " ident ppSpace str (ppSpace Core.tsuCtx)? (&" below " num,+)? : command

/-- `ordersTaken` is `orders_taken`, as the names of others are. -/
meta def snake (s : String) : String := .ofList <| (s.toList.foldl (init := ([], false)) fun (out, small) c =>
  if c.isUpper then (c.toLower :: (if small then '_' :: out else out), false) else if c == '.' then ('_' :: out, false) else (c :: out, c.isLower || c.isDigit)).1.reverse
/-- What Prometheus takes as a name. -/
meta def isName (s : String) : Bool := !s.isEmpty && !(s.front.isDigit) && s.all fun c => c == '_' || (c.val < 128 && c.isAlphanum)

open Lean in
set_option hygiene false in
/-- The name, and the function `NAME.metric` that all parts begin with. -/
meta def declare (x : Ident) (help : TSyntax `str) (needs : Option (TSyntax ``Core.tsuCtx)) (kind : Name) (ending : String) (bounds : Term) (own : List String) :
    MacroM (TSyntax `command × Ident × Array (TSyntax ``Core.tsuVar)) := do
  let vars ← match needs with
    | none => pure #[]
    | some n => match n with
      | `(Core.tsuCtx| ($vs,*)) => pure vs.getElems
      | _ => Macro.throwUnsupported
  let fields : Array Ident ← vars.mapM fun v => match v with
    | `(Core.tsuVar| $y:ident : $_:term) => pure (y : Ident)
    | _ => Macro.throwUnsupported
  let whole := ((← Macro.getCurrNamespace) ++ x.getId).toString (escape := false)
  let name := snake (if whole.startsWith "Tsunagi." then (whole.drop 8).toString else whole) ++ ending
  unless isName name do Macro.throwErrorAt x s!"for Prometheus this would be '{name}', but a name there has only letters from a to z, digits and '_'"
  if ["process_", "tsunagi_"].any (name.startsWith ·) then Macro.throwErrorAt x s!"for Prometheus this would be '{name}', but names that begin so are for what every program has. Take another one"
  let labels := fields.map fun y => snake (y.getId.toString (escape := false))
  for (y, i) in fields.zipIdx do
    let label := labels[i]!
    if own.contains (y.getId.toString) then Macro.throwErrorAt y s!"the part that is made here has a '{y.getId}' already. Take another name for this label"
    if label == "le" then Macro.throwErrorAt y "Prometheus keeps 'le' for the buckets of histograms. Take another name for this label"
    unless isName label && !label.startsWith "__" do Macro.throwErrorAt y s!"'{label}' cannot be the name of a label: it has only letters from a to z, digits and '_', and does not begin with '__'"
    if (labels.toList.take i).contains label then Macro.throwErrorAt y s!"the label '{label}' is there twice"
  let made := mkIdentFrom x (x.getId ++ `metric)
  let values : Array Term ← fields.mapM fun (y : Ident) => withRef y `(Tsunagi.metrics.Label.text $y)
  let f ← `(tsu function $made:ident $[$needs]? -> made (metric : Tsunagi.metrics.Metric, labels : texts) :=
    made { name := $(quote name), help := $help, kind := $(mkIdent (`Tsunagi.metrics.Kind ++ kind)), labels := $(quote labels.toList), bounds := $bounds } [$values,*])
  return (f, made, vars)

open Lean in
set_option hygiene false in
macro_rules
  | `($[$_:docComment]? tsu counter $x:ident $help:str $[$needs:tsuCtx]?) => do
    let (f, made, vars) ← declare x help needs `counter "_total" (← `([])) ["amount"]
    let more ← `(Core.tsuVar| amount : nat)
    let vars := vars.push more
    let add := mkIdentFrom x (x.getId ++ `add)
    `($f:command
      tsu function $(mkIdentFrom x (x.getId ++ `more)):ident (amount : nat) -> ok (by_ : Tsunagi.metrics.Change) := ok (.add amount)
      /-- counts so many more -/
      tsu part $add:ident ($vars,*) -> ok
        $made:ident
        $(mkIdentFrom x (x.getId ++ `more)):ident
        Tsunagi.metrics.change
        return ok
      /-- counts one more -/
      tsu part $x:ident $[$needs]? -> ok
        $made:ident
        $(mkIdentFrom x (x.getId ++ `more)):ident amount=1
        Tsunagi.metrics.change
        return ok)
  | `($[$_:docComment]? tsu gauge $x:ident $help:str $[$needs:tsuCtx]?) => do
    let (f, made, vars) ← declare x help needs `gauge "" (← `([])) ["value"]
    let vars := vars.push (← `(Core.tsuVar| value : nat))
    let name (n : Name) := mkIdentFrom x (x.getId ++ n)
    `($f:command
      tsu function $(name `to):ident (value : nat) -> ok (by_ : Tsunagi.metrics.Change) := ok (.set value)
      tsu function $(name `more):ident -> ok (by_ : Tsunagi.metrics.Change) := ok (.add 1)
      tsu function $(name `less):ident -> ok (by_ : Tsunagi.metrics.Change) := ok (.add (-1))
      /-- one more than before -/
      tsu part $(name `up):ident $[$needs]? -> ok
        $made:ident
        $(name `more):ident
        Tsunagi.metrics.change
        return ok
      /-- one less than before -/
      tsu part $(name `down):ident $[$needs]? -> ok
        $made:ident
        $(name `less):ident
        Tsunagi.metrics.change
        return ok
      /-- this is what it is now -/
      tsu part $x:ident ($vars,*) -> ok
        $made:ident
        $(name `to):ident
        Tsunagi.metrics.change
        return ok)
  | `($[$_:docComment]? tsu histogram $x:ident $help:str $[$needs:tsuCtx]? $[below $bounds:num,*]?) => do
    let bounds ← match bounds with
      | none => `(Tsunagi.metrics.usualBounds)
      | some l =>
        let l := l.getElems
        for (n, i) in l.zipIdx do
          if n.getNat == 0 then Macro.throwErrorAt n "a bound is at least 1 millisecond"
          if i > 0 && l[i - 1]!.getNat ≥ n.getNat then Macro.throwErrorAt n "each bound must be larger than the one before it"
        `([$l,*])
    let (f, made, vars) ← declare x help needs `histogram "_seconds" bounds ["milliseconds"]
    let vars := vars.push (← `(Core.tsuVar| milliseconds : nat))
    let took := mkIdentFrom x (x.getId ++ `took)
    `($f:command
      tsu function $took:ident (milliseconds : nat) -> ok (by_ : Tsunagi.metrics.Change) := ok (.took milliseconds)
      /-- this took so long -/
      tsu part $x:ident ($vars,*) -> ok
        $made:ident
        $took:ident
        Tsunagi.metrics.change
        return ok)

end Tsunagi.metrics
