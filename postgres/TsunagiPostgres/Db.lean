module
public import TsunagiPostgres.Pool
/-! Work with the database in plain Lean, with `do`. A `Db α` only says what to ask, and what to make of the answers: it is a value, and nothing
happens in it. `tsu plans NAME of TYPE` makes the parts that carry one out, in one transaction: all of it is kept, or nothing. -/

@[expose] public section
namespace Tsunagi.postgres

/-- What to ask one after the other, up to an `α`. Better use `Db.query` and the others below than `ask` and `attempt`. -/
inductive Db (α : Type) where
  | done (a : α)
  /-- Ends with `a` too, but nothing of what was changed is kept. If more comes after it, that is not kept either. -/
  | undone (a : α)
  /-- Ends here without an `α`, and nothing is kept. -/
  | failed (why : String)
  | ask (sql : String) (values : Values) (next : Rows → Db α)
  /-- Goes on if it is refused. -/
  | attempt (sql : String) (values : Values) (next : Except Problem Rows → Db α)

namespace Db
variable {α β : Type}

/-- The same, but nothing is kept. -/
def dropped : Db α → Db α
  | .done a | .undone a => .undone a
  | .failed why => .failed why
  | .ask sql values next => .ask sql values fun r => (next r).dropped
  | .attempt sql values next => .attempt sql values fun r => (next r).dropped
def bind : Db α → (α → Db β) → Db β
  | .done a, f => f a
  | .undone a, f => (f a).dropped
  | .failed why, _ => .failed why
  | .ask sql values next, f => .ask sql values fun r => (next r).bind f
  | .attempt sql values next, f => .attempt sql values fun r => (next r).bind f
instance : Monad Db where
  pure := .done
  bind := .bind

theorem bind_done (x : Db α) : x.bind .done = x := by
  induction x with
  | done | undone | failed => rfl
  | ask _ _ _ h | attempt _ _ _ h => simp only [bind, h]
theorem dropped_dropped (x : Db α) : x.dropped.dropped = x.dropped := by
  induction x with
  | done | undone | failed => rfl
  | ask _ _ _ h | attempt _ _ _ h => simp only [dropped, h]
theorem dropped_bind (x : Db α) (f : α → Db β) : x.dropped.bind f = (x.bind f).dropped := by
  induction x with
  | done | failed => rfl
  | undone => simp only [dropped, bind, dropped_dropped]
  | ask _ _ _ h | attempt _ _ _ h => simp only [dropped, bind, h]
theorem bind_bind {γ : Type} (x : Db α) (f : α → Db β) (g : β → Db γ) : (x.bind f).bind g = x.bind fun a => (f a).bind g := by
  induction x with
  | done | failed => rfl
  | undone => simp only [bind, dropped_bind]
  | ask _ _ _ h | attempt _ _ _ h => simp only [bind, h]
instance : LawfulMonad Db := .mk' Db (id_map := bind_done) (pure_bind := fun _ _ => rfl) (bind_assoc := bind_bind)

/-- Asks one thing: `$1` and so on in `sql` stand for `values`. If it is refused, all ends there, and nothing is kept. -/
def query (sql : String) (values : Values := []) : Db Rows := .ask sql values .done
/-- The same, but if it is refused, only this one thing is not done, and it goes on. It sets a mark before, and so asks the server two things more. -/
def tryQuery (sql : String) (values : Values := []) : Db (Except Problem Rows) := .attempt sql values .done
/-- How many rows were changed. -/
def change (sql : String) (values : Values := []) : Db Nat := return (← query sql values).count
/-- Says `text` to all who listen to this channel (`postgres.listen`), but only once the plan is done and kept. Two times the same in one plan is said once. It has less than 8000 bytes. Whoever can connect to the database can listen, whatever they may read otherwise. -/
def notify (channel text : String) : Db Unit := do let _ ← query "select pg_notify($1, $2)" [.text channel, .text text]
/-- All rows, each read with `read`. It fails if one is not as expected. -/
def all (sql : String) (values : Values) (read : Row → Option α) : Db (List α) := do
  match (← query sql values).all read with | some l => return l | none => .failed "the database has a row that is not as expected"
/-- The only row, or `none` if there is no row. It fails if there are more, or if it is not as expected. -/
def one? (sql : String) (values : Values) (read : Row → Option α) : Db (Option α) := do
  match ← all sql values read with | [] => return none | [a] => return some a | _ => .failed "the database has more than one row where there should be one"

/-- What becomes of it if `answer` answers in place of a server, for tests and proofs. `σ` is what that one remembers. What `answer` has
done is never taken back: that only PostgreSQL does. -/
def pretend {σ : Type} (answer : σ → String → Values → Except Problem Rows × σ) : Db α → σ → Except String α × σ
  | .done a, s | .undone a, s => (.ok a, s)
  | .failed why, s => (.error why, s)
  | .ask sql values next, s => match answer s sql values with
    | (.ok rows, s) => (next rows).pretend answer s
    | (.error p, s) => (.error p.text, s)
  | .attempt sql values next, s => let (r, s) := answer s sql values; (next r).pretend answer s

end Db

/-- Rows as a server would send them, for `Db.pretend`. -/
def Rows.of (rows : List Values) (tag : String := s!"SELECT {rows.length}") : Rows := { rows := (rows.map fun l => (l.map Value.written).toArray).toArray, tag }

/-- `tsu plans moves of Moved` makes a library `moves` for work that ends with a `Moved`, which can be any type of Lean, or `text`, `nat`, `bytes` or `texts`:
- `moves.Plan` is `postgres.Db Moved`;
- `moves.run` carries one out on a connection that is `ready`, and `moves.poolRun` on one of the pool. -/
syntax (name := tsuPlans) (docComment)? "tsu " &"plans " ident &" of " term : command
/-- How `tsu` calls the type, and how Lean does. If it is more than one word, `tsu` needs a name for it. -/
meta def planType (type : Lean.Term) : Lean.MacroM (Lean.Ident × Lean.Term × Bool) := do
  let known : List (Lean.Name × Lean.Name × Lean.Term) := [(`text, `String, ← `(_root_.String)), (`nat, `Nat, ← `(_root_.Nat)), (`bytes, `ByteArray, ← `(_root_.ByteArray)), (`texts, `texts, ← `(List _root_.String))]
  if type.raw.isIdent then
    let x := type.raw.getId
    match known.find? fun (a, b, _) => x == a || x == b with
    | some (word, _, lean) => return (Lean.mkIdent word, lean, false)
    | none => return (⟨type⟩, type, false)
  return (Lean.mkIdent `Result, type, true)
set_option hygiene false in
macro_rules
  | `($[$_:docComment]? tsu plans $name:ident of $type:term) => do
    let (result, type, new) ← planType type
    let named ← if new then `(abbrev Result := $type) else `(section end)
    `(
namespace $name
$named
abbrev Plan := Tsunagi.postgres.Db $type
tsu function step (plan : Plan) -> ask (sql : text, values : Tsunagi.postgres.Values) | attempt (sql : text, values : Tsunagi.postgres.Values) | done (result : $result:ident) | undone (result : $result:ident) | failed (why : text) :=
  match plan with
  | .ask sql values _ => ask sql values
  | .attempt sql values _ => attempt sql values
  | .done a => done a
  | .undone a => undone a
  | .failed why => failed why
tsu function went (plan : Plan, rows : Tsunagi.postgres.Rows) -> ok (plan : Plan) :=
  ok (match plan with | .ask _ _ next => next rows | .attempt _ _ next => next (.ok rows) | plan => plan)
tsu function wentNot (plan : Plan, problem : Tsunagi.postgres.Problem) -> ok (plan : Plan) :=
  ok (match plan with | .attempt _ _ next => next (.error problem) | plan => plan)

/-- all of the plan in one transaction, which begins together with the first question. `failed`: the plan said so. `refused`: the server did. After both, and after `lost`, nothing is kept. `unknown`: it
broke at the end, and nobody knows. `seconds` is for each question -/
tsu part run (conn : Tsunagi.postgres.ready, plan : Plan, seconds : nat) -> done (conn : Tsunagi.postgres.ready, result : $result:ident)
    | failed (conn : Tsunagi.postgres.ready, why : text) | refused (conn : Tsunagi.postgres.ready, problem : Tsunagi.postgres.Problem) | lost (why : text) | unknown (why : text)
  step
    | done | undone => return done
    | failed => return failed
    | attempt => Tsunagi.postgres.begin
        | lost => return lost
    | ask =>
      Tsunagi.postgres.beginWith
        | refused =>
          Tsunagi.postgres.undo
            | lost => return lost
          return refused
        | none | lost => return lost
      went
  repeat
    step
      | undone =>
        Tsunagi.postgres.rollback
          | lost => return lost
        return done
      | done =>
        Tsunagi.postgres.commit
          | ok => return done
          | refused => return refused
          | unknown => return unknown
      | failed =>
        Tsunagi.postgres.rollback
          | lost => return lost
        return failed
      | ask =>
        Tsunagi.postgres.queryIn
          | rows => went; continue
          | lost => return lost
          | refused =>
            Tsunagi.postgres.undo
              | lost => return lost
            return refused
      | attempt =>
        Tsunagi.postgres.mark
          | lost => return lost
        Tsunagi.postgres.queryIn
          | lost => return lost
          | rows =>
            Tsunagi.postgres.unmark
              | lost => return lost
            went
            continue
          | refused =>
            Tsunagi.postgres.undoToMark
              | lost => return lost
            wentNot
            continue

/-- the same on a connection of the pool. `none`: there was no connection, and nothing was asked. `seconds` is also for waiting for one -/
tsu part poolRun (plan : Plan, seconds : nat) -> done (result : $result:ident) | failed (why : text) | refused (problem : Tsunagi.postgres.Problem)
    | none (why : text) | lost (why : text) | unknown (why : text)
  step
    | done | undone => return done
    | failed => return failed
    | attempt => Tsunagi.postgres.poolBegin
        | none => return none
    | ask =>
      Tsunagi.postgres.poolBeginWith
        | refused => Tsunagi.postgres.poolUndo; return refused
        | none => return none
        | lost => return lost
      went
  repeat
    step
      | undone => Tsunagi.postgres.poolRollback; return done
      | done =>
        Tsunagi.postgres.poolCommit
          | ok => return done
          | refused => return refused
          | unknown => return unknown
      | failed => Tsunagi.postgres.poolRollback; return failed
      | ask =>
        Tsunagi.postgres.poolQueryIn
          | rows => went; continue
          | lost => return lost
          | refused => Tsunagi.postgres.poolUndo; return refused
      | attempt =>
        Tsunagi.postgres.poolMark
          | lost => return lost
        Tsunagi.postgres.poolQueryIn
          | lost => return lost
          | rows =>
            Tsunagi.postgres.poolUnmark
              | lost => return lost
            went
            continue
          | refused =>
            Tsunagi.postgres.poolUndoToMark
              | lost => return lost
            wentNot
            continue
end $name)

end Tsunagi.postgres
