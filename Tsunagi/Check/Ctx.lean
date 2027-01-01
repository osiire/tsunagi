module
public import Tsunagi.Check.Name
public import Tsunagi.Linux.Files
/-! What a program holds at a node: a list of names with types. A **value** may be used as often as one
likes, and dropped. A **resource** is something open in the kernel: it is there once, and must be
handed on until something closes it. -/

@[expose] public section
namespace Tsunagi.Core

inductive Val
  | nat | text | bytes
  /-- A file name that a client may ask for: relative, and no part starts with a dot. -/
  | path
  /-- A file name of the server itself: it starts with a dot, so no client can get it. -/
  | ownFile
  /-- Any file or directory, also outside of the directory of the program. -/
  | place
  /-- Who has this can make a `place` of any text. Only `main` can get it, and it says so in its type. -/
  | outside
  /-- A moment, for deadlines. -/
  | time
  | address
  /-- Why something failed. -/
  | reason
  /-- A list of texts. -/
  | texts
  /-- What is in a directory. -/
  | entries
  /-- Whose certificates count for TLS. -/
  | trust
  /-- What a server shows of itself for TLS: a certificate, and its key. -/
  | identity
  /-- Where an actor can be reached: the address of an inbox, with the place of its kind in the list of queues. -/
  | to (queue : Nat)
  /-- A Lean type of the program, by its place in the list of these types. -/
  | own (index : Nat)
  deriving DecidableEq, Repr

/-- What we know of the other side of a TLS connection. -/
inductive Peer
  /-- It has shown a certificate for the name that we asked for. -/
  | known
  /-- We are the server, and anybody can call. -/
  | anybody
  deriving DecidableEq, Repr

/-- **All kinds of open things that a program can hold.** Their names in programs are in `names`, and what each
promises about the kernel is in `Thing.holds` (`Tsunagi/Run/Perform.lean`). -/
inductive Thing
  | socket | bound | listener | connecting | connection
  /-- A connection on which we have ended what we send. -/
  | receiving
  /-- A connection with bytes that Linux has not taken yet. They are in it, so nobody can lose them or put
  others before them. -/
  | unsent
  /-- A connection while the two sides agree on a secret. We do not know yet who the other side is. -/
  | securing (peer : Peer)
  /-- Nobody else can read or change what goes over it, and we know that much of the other side. One gets this only
  from `handshake`. -/
  | secure (peer : Peer)
  /-- The same with bytes that Linux has not taken yet. -/
  | unsentSecure (peer : Peer)
  | file
  /-- A file that is read and written at any place. -/
  | data
  /-- One can read what others write. -/
  | input
  /-- The other end. -/
  | output
  /-- The same with bytes that Linux has not taken yet. -/
  | unsentOutput
  /-- Tells when somebody wants the program to end. -/
  | signals
  /-- A program that we started. It cannot be closed: somebody has to ask how it ended. -/
  | child
  /-- Single messages to and from any address (UDP). They can get lost. -/
  | udp
  | terminal
  /-- The terminal while each key comes at once and is not shown. It cannot be closed: somebody has to put it right. -/
  | screen
  /-- Tells what changes in a directory. -/
  | notices
  /-- What an actor gets what others send it from, with the place of its kind in the list of queues. Nothing of Linux, but it is there once all the same. -/
  | inbox (queue : Nat)
  /-- Any of those above that can be closed. -/
  | handle
  deriving DecidableEq, Repr

def Thing.names : List (String × Thing) :=
  [("socket", .socket), ("bound", .bound), ("listener", .listener), ("connecting", .connecting), ("connection", .connection),
   ("receiving", .receiving), ("unsent", .unsent), ("securing", .securing .known), ("secure", .secure .known), ("unsentSecure", .unsentSecure .known),
   ("greeting", .securing .anybody), ("served", .secure .anybody), ("unsentServed", .unsentSecure .anybody), ("file", .file), ("data", .data), ("input", .input), ("output", .output),
   ("unsentOutput", .unsentOutput), ("signals", .signals), ("child", .child), ("udp", .udp), ("terminal", .terminal),
   ("screen", .screen), ("notices", .notices), ("handle", .handle)]
def Thing.closable : Thing → Bool | .child | .screen | .inbox _ => false | _ => true
/-- Whether one can wait for it. -/
def Thing.waits : Thing → Bool
  | .listener | .connecting | .connection | .receiving | .unsent | .securing _ | .secure _ | .unsentSecure _ | .input | .output | .unsentOutput | .signals | .child | .udp | .screen | .notices => true
  | _ => false

inductive Res
  | base (t : Thing)
  /-- A state that a library made of one of them, by its place in the list of these states. It may have
  a value with it. Only its library can make it and open it, so to all others it is closed: they cannot
  even close the thing. -/
  | own (state : Nat) (value : Option Val)
  deriving DecidableEq, Repr

namespace Res
@[match_pattern] abbrev socket : Res := .base .socket
@[match_pattern] abbrev bound : Res := .base .bound
@[match_pattern] abbrev listener : Res := .base .listener
@[match_pattern] abbrev connecting : Res := .base .connecting
@[match_pattern] abbrev connection : Res := .base .connection
@[match_pattern] abbrev receiving : Res := .base .receiving
@[match_pattern] abbrev unsent : Res := .base .unsent
@[match_pattern] abbrev file : Res := .base .file
@[match_pattern] abbrev handle : Res := .base .handle
end Res

instance : Inhabited Res := ⟨.socket⟩
def Res.isOwn : Res → Bool | .own .. => true | _ => false

def Res.closable : Res → Bool | .base t => t.closable | .own .. => false

/-- What can stand for what. -/
def Res.le (a b : Res) : Bool := a == b || (b == .handle && a.closable)

inductive Ty
  | val (v : Val)
  | res (r : Res)
  /-- The outcome of a part that another thread does, by the place of the part in the program. Nothing of it is open in the kernel, but
  like something open it is there once, and somebody has to wait for it or say that nobody will. -/
  | later (part : Nat)
  /-- Something that a library wants done, by its place in the list of these, such as an answer to a call. Linux knows nothing of it. It may
  have a value with it. Only its library can make it, and take it as done. -/
  | duty (kind : Nat) (value : Option Val)
  deriving DecidableEq, Repr

/-- It must be handed on, and cannot be dropped. -/
def Ty.isOpen : Ty → Bool | .val _ => false | _ => true

abbrev Ctx := List (String × Ty)

end Tsunagi.Core
namespace Tsunagi

structure Time where ms : Nat
/-- The address of an inbox. `tsu` gives them out, and they are never used again. Do not make one up: a program that sends something to an inbox of another kind ends with an error. -/
structure To where
  /-- Which kind of queue. -/
  queue : Nat
  box : Nat
structure Address where
  ip : Linux.Ip
  port : UInt16
/-- `1.2.3.4:80` or `[2001:db8::1]:80`. -/
def Address.text (a : Address) : String := if a.ip.isSix then s!"[{a.ip.text}]:{a.port}" else s!"{a.ip.text}:{a.port}"
/-- What `text` writes. The port must not be 0. -/
def Address.read (s : String) : Option Address := do
  let (ip, port) ← if s.startsWith "[" then match (s.drop 1).toString.splitOn "]:" with
      | [ip, port] => if ip.contains ':' then some (ip, port) else none
      | _ => none
    else match s.splitOn ":" with | [ip, port] => some (ip, port) | _ => none
  let port ← Linux.Ip.number port 65536
  if port == 0 then none else return ⟨← Linux.Ip.read ip, .ofNat port⟩

end Tsunagi
namespace Tsunagi.Core

deriving instance DecidableEq for Address
deriving instance DecidableEq, Repr, Inhabited for To

/-- What the kernel knows by a number, and whether epoll knows it. `Tsunagi/Run/Perform.lean` proves that this stays true. -/
structure Handle where
  fd : UInt32
  known : Bool := false
  /-- What Linux has not taken yet: these bytes from place `from_` on. -/
  rest : ByteArray := .empty
  from_ : Nat := 0
  /-- The secrets, if this is a TLS connection. -/
  session : Option Tsunagi.Linux.Session := none

def isOwnFile (s : String) : Bool :=
  s.toList.head? == some '.' && !s.toList.contains '/' && !s.toList.contains '\x00' && s.length > 1
    && s != ".." && s.utf8ByteSize < 200

def isPlace (b : ByteArray) : Bool := !b.isEmpty && !b.data.contains 0 && b.size < 4096

end Tsunagi.Core
namespace Tsunagi

/-- The right to touch files outside of the directory of the program. No function can make one: this is private, and
`tsu` refuses a function that gets around that. -/
structure Outside where private mk ::
/-- Only for `main`. -/
@[no_expose] def Outside.given : Outside := ⟨⟩

/-- The name of a file anywhere: from `/` on, or from where the program runs. It cannot be made without an `Outside`, only
changed to a name below it. -/
structure Place where private mk ::
  bytes : ByteArray
  good : Core.isPlace bytes = true

private def Place.of? (b : ByteArray) : Option Place := if h : Core.isPlace b = true then some ⟨b, h⟩ else none
/-- `/` at the end is taken away. Then `a/` is the same as `a`. -/
@[no_expose] def Place.of (_ : Outside) (b : ByteArray) : Option Place :=
  let short := (b.data.toList.reverse.dropWhile (· == 0x2f)).reverse
  Place.of? (if short.isEmpty && !b.isEmpty then "/".toUTF8 else ⟨short.toArray⟩)
/-- What has this name in the directory. It is one name, and does not lead up. -/
@[no_expose] def Place.child (p : Place) (name : ByteArray) : Option Place :=
  if name.isEmpty || name.data.contains 0x2f || name.data.toList == [0x2e] || name.data.toList == [0x2e, 0x2e] then none
  else Place.of? (if p.bytes.data.back? == some 0x2f then p.bytes ++ name else p.bytes.push 0x2f ++ name)
/-- Where the program with this short name can be, by what `PATH` says. As a shell, but a directory there that does not begin
with `/` is left out: a file that somebody has put where we run must not be taken for `sort`. -/
def Place.programs (outside : Outside) (path : Option String) (name : String) : List Place :=
  ((path.getD "/usr/bin:/bin").splitOn ":").filterMap fun d =>
    if d.startsWith "/" then (Place.of outside d.toUTF8).bind (·.child name.toUTF8) else none
/-- To show it. Linux allows names that are no text; there it has `?`. -/
def Place.text (p : Place) : String :=
  (String.fromUTF8? p.bytes).getD (String.ofList (p.bytes.data.toList.map fun c => if c < 128 then Char.ofNat c.toNat else '?'))

end Tsunagi
namespace Tsunagi.Core

abbrev Types := List Type
variable {T : Types}

abbrev Val.den (T : Types) : Val → Type
  | .nat => Nat | .text => String | .bytes => ByteArray
  | .path => { b : ByteArray // safe b.data.toList = true }
  | .ownFile => { s : String // isOwnFile s = true }
  | .place => Place | .outside => Outside
  | .time => Time | .address => Address | .reason => Tsunagi.Linux.Reason | .to _ => Tsunagi.To
  | .texts => List String | .entries => List Tsunagi.Linux.Entry
  | .trust => Tsunagi.Linux.Trust
  | .identity => Tsunagi.Linux.Identity
  | .own i => T.getD i Unit

abbrev Res.den (T : Types) : Res → Type
  | .own _ (some v) => Handle × v.den T
  | .own _ none | .base _ => Handle

/-- The thing of the kernel in it. -/
def Res.thing : (r : Res) → r.den T → Handle
  | .own _ (some _), (h, _) => h
  | .own _ none, h | .base _, h => h

/-- The same thing, and epoll knows it now. -/
def Res.known : (r : Res) → r.den T → r.den T
  | .own _ (some _), (h, v) => ({ h with known := true }, v)
  | .own _ none, h | .base _, h => { h with known := true }
theorem Res.thing_known : (r : Res) → (a : r.den T) → r.thing (r.known a) = { r.thing a with known := true }
  | .own _ (some _), _ | .own _ none, _ | .base _, _ => rfl
/-- Whether one can wait for it: a state is waited for like what it is made of. -/
def Res.waits (bases : List Res) : Res → Bool
  | .base t => t.waits
  | .own i _ => match bases[i]? with | some (.base t) => t.waits | _ => false

theorem inbox_of_le {r : Res} {i : Nat} (h : r.le (.base (.inbox i)) = true) : r = .base (.inbox i) := by
  simpa [Res.le] using h

/-- Only a state is what stands for a state. -/
theorem Res.own_of_le {r : Res} {i v} (le : r.le (.own i v) = true) : r = .own i v := by simpa [Res.le] using le
/-- For a state nothing is compared. So this goes through as well where the number of the state is not known. -/
def Res.pass : {r r' : Res} → (le : r.le r' = true) → (a : r.den T) → r'.den T
  | _, .own _ _, le, a => own_of_le le ▸ a
  -- Apart from the others, as the number of a queue is not known where a library is made: Lean could not say there whether two are the same.
  | _, .base (.inbox _), le, a => inbox_of_le le ▸ a
  | r, .base t, le, a =>
    if e : r = .base t then e ▸ a else
      have : .base t = Res.handle := by simp [Res.le, e] at le; simpa using le.1
      this ▸ r.thing a

theorem Res.thing_pass {r r' : Res} (le : r.le r' = true) (a : r.den T) :
    r'.thing (Res.pass le a) = r.thing a := by
  cases r' with
  | own i v => have e := own_of_le le; subst e; rfl
  | base t => cases t with
    | inbox i => have e := inbox_of_le le; subst e; rfl
    | _ =>
      simp only [Res.pass]
      split
      · next e => subst e; rfl
      · next e => first
        | rfl
        | (have h := le; simp [Res.le, e] at h)

abbrev Ty.den (T : Types) : Ty → Type
  | .val v => v.den T
  | .res r => r.den T
  -- The number that the machine gave it.
  | .later _ => Nat
  | .duty _ none => Unit
  | .duty _ (some v) => v.den T

/-- What of a thing is open. -/
def Ty.handles : (t : Ty) → t.den T → List Handle
  | .val _, _ | .later _, _ | .duty _ _, _ => []
  | .res r, a => [r.thing a]

/-- The things that a context promises. -/
@[reducible] def Env (T : Types) : Ctx → Type
  | [] => Unit
  | (_, t) :: Γ => t.den T × Env T Γ

/-- The kernel's things in an environment, in order. -/
def Env.handles : {Γ : Ctx} → Env T Γ → List Handle
  | [], _ => []
  | (_, .val _) :: _, (_, rest) | (_, .later _) :: _, (_, rest) | (_, .duty _ _) :: _, (_, rest) => handles rest
  | (_, .res r) :: _, (a, rest) => r.thing a :: handles rest

def Ctx.noRes (Γ : Ctx) : Bool := Γ.all fun (_, t) => !t.isOpen

theorem Env.handles_noRes : {Γ : Ctx} → (h : Ctx.noRes Γ = true) → (e : Env T Γ) → e.handles = []
  | [], _, _ => rfl
  | (_, .val _) :: _, h, (_, rest) => by
    simp only [Ctx.noRes, List.all_cons, Ty.isOpen, Bool.not_false, Bool.true_and] at h
    exact handles_noRes h rest
  | (_, .res _) :: _, h, _ | (_, .later _) :: _, h, _ | (_, .duty _ _) :: _, h, _ => by simp [Ctx.noRes, Ty.isOpen] at h

/-- What a name stands for. -/
def Env.find (y : String) : {Γ : Ctx} → Env T Γ → Option (Sigma (Ty.den T))
  | [], _ => none
  | (x, t) :: _, (a, rest) => if x = y then some ⟨t, a⟩ else find y rest

/-- Gets `x : t` out of a context. A value stays there as well, all else does not. -/
inductive Get : Ctx → String → Ty → Ctx → Type
  | val {x v Γ} : Get ((x, .val v) :: Γ) x (.val v) ((x, .val v) :: Γ)
  | res {x r r' Γ} (le : r.le r' = true) : Get ((x, .res r) :: Γ) x (.res r') Γ
  | later {x i Γ} : Get ((x, .later i) :: Γ) x (.later i) Γ
  | duty {x i v Γ} : Get ((x, .duty i v) :: Γ) x (.duty i v) Γ
  | skip {x t Γ Γ' y s} (other : y ≠ x) (g : Get Γ x t Γ') : Get ((y, s) :: Γ) x t ((y, s) :: Γ')

def Get.run : {Γ Γ' : Ctx} → {x : String} → {t : Ty} → Get Γ x t Γ' → Env T Γ → t.den T × Env T Γ'
  | _, _, _, _, .val, (a, rest) => (a, a, rest)
  | _, _, _, _, .res le, (a, rest) => (Res.pass le a, rest)
  | _, _, _, _, .later, (a, rest) | _, _, _, _, .duty, (a, rest) => (a, rest)
  | _, _, _, _, .skip _ g, (b, rest) => let (a, rest) := g.run rest; (a, b, rest)

/-- Values that are written in the program. -/
abbrev Val.Lit : Val → Type
  | .nat => Nat | .text => String | .bytes => ByteArray
  | .path => { b : ByteArray // safe b.data.toList = true }
  | .ownFile => { s : String // isOwnFile s = true }
  | _ => Empty

def Val.Lit.den : {v : Val} → v.Lit → v.den T
  | .nat, a | .text, a | .bytes, a | .path, a | .ownFile, a => a
  | .place, a | .outside, a | .time, a | .address, a | .reason, a | .texts, a | .entries, a | .trust, a | .identity, a | .to _, a | .own _, a => a.elim

/-- Collects what an operation needs. Only `rest` is left. -/
inductive Take : (Γ needs rest : Ctx) → Type
  | done {Γ} : Take Γ [] Γ
  | var {Γ Γ' needs rest a t} (x : String) (g : Get Γ x t Γ') (more : Take Γ' needs rest) :
      Take Γ ((a, t) :: needs) rest
  | lit {Γ needs rest a v} (value : v.Lit) (more : Take Γ needs rest) : Take Γ ((a, .val v) :: needs) rest

def Take.run : {Γ needs rest : Ctx} → Take Γ needs rest → Env T Γ → Env T needs × Env T rest
  | _, _, _, .done, e => ((), e)
  | _, _, _, .var _ g more, e => let (a, e) := g.run e; let (as, e) := more.run e; ((a, as), e)
  | _, _, _, .lit v more, e => let (as, e) := more.run e; ((v.den, as), e)

/-- What is there is enough for a node, and nothing open is left over. -/
inductive Fits : (Γ needs : Ctx) → Type
  | done {Γ} (closed : Γ.noRes = true) : Fits Γ []
  | more {Γ Γ' needs x t} (g : Get Γ x t Γ') (fits : Fits Γ' needs) : Fits Γ ((x, t) :: needs)
  /-- All of it is wanted, in this order. This and the next two are only there to be fast: most edges need nothing else. -/
  | same {Γ} : Fits Γ Γ
  /-- The first thing is the next one that is wanted. -/
  | keep {Γ needs x t} (fits : Fits Γ needs) : Fits ((x, t) :: Γ) ((x, t) :: needs)
  /-- Nobody wants this value any more. -/
  | drop {Γ needs x v} (fits : Fits Γ needs) : Fits ((x, .val v) :: Γ) needs

def Fits.run : {Γ needs : Ctx} → Fits Γ needs → Env T Γ → Env T needs
  | _, _, .done _, _ => ()
  | _, _, .more g fits, e => let (a, e) := g.run e; (a, fits.run e)
  | _, _, .same, e => e
  | _, _, .keep fits, (a, e) => (a, fits.run e)
  | _, _, .drop fits, (_, e) => fits.run e

def Ctx.join (Γ Δ : Ctx) : Ctx := Γ ++ Δ
def Env.join : {Γ Δ : Ctx} → Env T Γ → Env T Δ → Env T (Γ ++ Δ)
  | [], _, _, b => b
  | _ :: _, _, (a, rest), b => (a, rest.join b)

abbrev Ctx.rename (f : String → String) (Γ : Ctx) : Ctx := Γ.map fun (x, t) => (f x, t)
def Env.rename (f : String → String) : {Γ : Ctx} → Env T Γ → Env T (Γ.rename f)
  | [], _ => ()
  | _ :: _, (a, rest) => (a, rest.rename f)

/-- `(a.rename f).join b` in one go, and without making the list of the new names, which no one reads while the program runs. Every node does this once. -/
def Env.renameJoin (f : String → String) : {Γ Δ : Ctx} → Env T Γ → Env T Δ → Env T (Γ.rename f ++ Δ)
  | [], _, _, b => b
  | _ :: _, _, (a, rest), b => (a, rest.renameJoin f b)

theorem Env.renameJoin_eq (f : String → String) : {Γ Δ : Ctx} → (a : Env T Γ) → (b : Env T Δ) →
    a.renameJoin f b = (a.rename f).join b
  | [], _, _, _ => rfl
  | _ :: _, _, (a, rest), b => congrArg (a, ·) (renameJoin_eq f rest b)

/-! ## What is promised -/

theorem Get.handles : {Γ Γ' : Ctx} → {x : String} → {t : Ty} → (g : Get Γ x t Γ') → (e : Env T Γ) →
    (t.handles (g.run e).1 ++ (g.run e).2.handles).Perm e.handles
  | _, _, _, _, .val, (_, _) | _, _, _, _, .later, (_, _) | _, _, _, _, .duty, (_, _) => .refl _
  | _, _, _, _, .res le, (a, _) => by simp [Get.run, Ty.handles, Env.handles, Res.thing_pass]
  | (_, .val _) :: _, _, _, _, .skip _ g, (_, rest) | (_, .later _) :: _, _, _, _, .skip _ g, (_, rest) | (_, .duty _ _) :: _, _, _, _, .skip _ g, (_, rest) => Get.handles g rest
  | (_, .res r) :: _, _, _, _, .skip _ g, (b, rest) =>
    (List.perm_middle (a := r.thing b)).trans ((Get.handles g rest).cons (r.thing b))

theorem Env.handles_cons {x : String} {t : Ty} {Γ : Ctx} (a : t.den T) (e : Env T Γ) :
    Env.handles (Γ := (x, t) :: Γ) (a, e)
      = t.handles a ++ e.handles := by
  cases t <;> rfl

/-- **Nothing open is lost or doubled** when an operation takes what it needs. -/
theorem Take.handles : {Γ needs rest : Ctx} → (t : Take Γ needs rest) → (e : Env T Γ) →
    ((t.run e).1.handles ++ (t.run e).2.handles).Perm e.handles
  | _, _, _, .done, _ => .refl _
  | _, _, _, .var _ g more, e => by
    have a := g.handles e
    have b := more.handles (g.run e).2
    simp only [Take.run, Env.handles_cons, List.append_assoc]
    exact (b.append_left _).trans a
  | _, _, _, .lit _ more, e => by simpa [Take.run, Env.handles] using more.handles e

/-- Nor on the way to the next node. -/
theorem Fits.handles : {Γ needs : Ctx} → (f : Fits Γ needs) → (e : Env T Γ) →
    ((f.run e).handles).Perm e.handles
  | _, _, .done closed, e => by simp [Env.handles, Env.handles_noRes closed]
  | _, _, .more g fits, e => by
    have a := g.handles e
    have b := fits.handles (g.run e).2
    simp only [Fits.run, Env.handles_cons]
    exact (b.append_left _).trans a
  | _, _, .same, _ => .refl _
  | _, _, .keep fits, (a, e) => by
    simp only [Fits.run, Env.handles_cons]
    exact (fits.handles e).append_left _
  | _, _, .drop fits, (_, e) => fits.handles e

theorem Env.handles_join : {Γ Δ : Ctx} → (a : Env T Γ) → (b : Env T Δ) →
    (a.join b).handles = a.handles ++ b.handles
  | [], _, _, _ => rfl
  | (_, .val _) :: _, _, (_, rest), b | (_, .later _) :: _, _, (_, rest), b | (_, .duty _ _) :: _, _, (_, rest), b => handles_join rest b
  | (_, .res r) :: _, _, (h, rest), b => congrArg (r.thing h :: ·) (handles_join rest b)

theorem Env.handles_rename (f : String → String) : {Γ : Ctx} → (a : Env T Γ) →
    (a.rename f).handles = a.handles
  | [], _ => rfl
  | (_, .val _) :: _, (_, rest) | (_, .later _) :: _, (_, rest) | (_, .duty _ _) :: _, (_, rest) => handles_rename f rest
  | (_, .res r) :: _, (h, rest) => congrArg (r.thing h :: ·) (handles_rename f rest)

theorem Get.other {y : String} : {Γ Γ' : Ctx} → {x : String} → {t : Ty} → (g : Get Γ x t Γ') →
    (e : Env T Γ) → x ≠ y → (g.run e).2.find y = e.find y
  | _, _, _, _, .val, (_, _), _ => rfl
  | _, _, _, _, .res _, (_, _), h | _, _, _, _, .later, (_, _), h | _, _, _, _, .duty, (_, _), h => by simp [Get.run, Env.find, h]
  | _, _, _, _, .skip _ g, (_, rest), h => by simp [Get.run, Env.find, g.other rest h]

def Take.names : {Γ needs rest : Ctx} → Take Γ needs rest → List String
  | _, _, _, .done => []
  | _, _, _, .var x _ more => x :: more.names
  | _, _, _, .lit _ more => more.names

/-- **What an operation does not name stays as it is.** Operations, functions and parts all take what
they need in this way, and see nothing else. -/
theorem Take.other {y : String} : {Γ needs rest : Ctx} → (t : Take Γ needs rest) → (e : Env T Γ) →
    y ∉ t.names → (t.run e).2.find y = e.find y
  | _, _, _, .done, _, _ => rfl
  | _, _, _, .var _ g more, e, h => by
    simp only [Take.names, List.mem_cons, not_or] at h
    simp only [Take.run]
    rw [more.other _ h.2, g.other _ (Ne.symm h.1)]
  | _, _, _, .lit _ more, e, h => more.other e h

end Tsunagi.Core
