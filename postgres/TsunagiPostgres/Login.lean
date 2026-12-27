module
public import TsunagiPostgres.Words
public import TsunagiPostgres.Scram
/-! How a connection begins: who we are, the password, and what the server says of itself. -/

@[expose] public section
namespace Tsunagi.postgres

/-- Settings of PostgreSQL for one connection, such as `("statement_timeout", "5000")`, from its beginning to its end. -/
abbrev Settings := List (String × String)
/-- What nobody else may set: how `Values.lean` and `Time.lean` read hangs on the first four, and the others would make another connection of it. -/
def ours : List String := ["client_encoding", "bytea_output", "datestyle", "timezone", "user", "database", "replication", "options"]

/-- `UTF8`, `hex` and `ISO` are what `Values.lean` and `Time.lean` can read, whatever the server is set to. With `UTC`, what a time without an offset
means does not hang on the settings of the server either. -/
def hello (user database : String) (settings : Settings := []) : Except String ByteArray := do
  if user.isEmpty || database.isEmpty then .error "a user and a database need a name"
  -- An empty name would be the end of them all.
  if settings.any (·.1.isEmpty) then .error "a setting needs a name"
  if let some (name, _) := settings.find? fun (name, _) => ours.contains name.toLower || name.startsWith "_pq_." then .error s!"{name} cannot be set here"
  let words := ["user", user, "database", database, "client_encoding", "UTF8", "bytea_output", "hex", "DateStyle", "ISO", "TimeZone", "UTC"] ++ settings.flatMap fun (name, value) => [name, value]
  let some l := words.mapM ended | .error "there is a zero in a name or a setting"
  let body := number4 196608 ++ l.foldl (· ++ ·) .empty ++ zero
  if body.size > 9000 then .error "the names and the settings are too long" else return (number4 (body.size + 4) ++ body)

inductive Stage
  | begun
  /-- We have sent our number, and wait for that of the server. -/
  | asked
  /-- We have shown that we know the password. The server must now show the same with `expected`. -/
  | shown (expected : String)
  | proved
  | inside
structure Login where
  stage : Stage := .begun
  rest : ByteArray := .empty
  size : Nat := 0

inductive Step
  | more (l : Login)
  | send (l : Login) (data : ByteArray)
  | ready (rest : ByteArray)
  | refused (p : Problem)
  | bad (why : String)

/-- The body of `R`, which says how the server wants to know who we are. -/
def Login.asks (l : Login) (password nonce : String) (body : ByteArray) : Step :=
  if body.size < 4 then .bad "the server does not speak as PostgreSQL does" else
  let said := body.extract 4 body.size
  match number4At body 0, l.stage with
  -- It need not ask, for example since it knows our user from Linux. But who has begun with the password must also end it.
  | 0, .begun | 0, .proved => .more { l with stage := .inside }
  | 10, .begun =>
    let names := (String.fromUTF8Lossy said).splitOn "\x00"
    if !names.contains "SCRAM-SHA-256" then .bad "the server wants a kind of password that is not here; only scram-sha-256 is" else
    if !scram.fits password then .bad "the server wants a password, and there is none, or it has more than the letters, digits and signs of ASCII" else
    let first := (scram.first nonce).toUTF8
    .send { l with stage := .asked } (message 0x70 ("SCRAM-SHA-256".toUTF8 ++ zero ++ number4 first.size ++ first))
  | 11, .asked => match String.fromUTF8? said with
    | none => .bad "what the server says about the password makes no sense"
    | some said => match scram.second password nonce said with
      | .error why => .bad why
      | .ok s => .send { l with stage := .shown s.expected } (message 0x70 s.message.toUTF8)
  | 12, .shown expected =>
    if said == expected.toUTF8 then .more { l with stage := .proved } else .bad "the server does not know the password, so it is not the right one"
  | 3, _ | 5, _ => .bad "the server wants the password in a way that others could read or use; only scram-sha-256 is here"
  | 0, _ | 10, _ | 11, _ | 12, _ => .bad "the server has left out a part of the password"
  | _, _ => .bad "the server wants to know who we are in a way that is not here; only scram-sha-256 is"

/-- Reads messages up to the first to which something must be said. -/
def Login.step (l : Login) (password nonce : String) (data : ByteArray) : Step :=
  let b := l.rest ++ data
  let rec go : Nat → Nat → Login → Step
    | 0, _, _ => .bad "this cannot be"
    | fuel + 1, i, l => match take b i 65536 with
      | .bad | .tooLong => .bad "the server does not speak as PostgreSQL does"
      | .part => .more { l with rest := b.extract i b.size }
      | .message kind body next => match kind, l.stage with
        | 0x45, _ => .refused (problemIn body)
        | 0x4e, _ => go fuel next l
        | 0x52, _ => match l.asks password nonce body with
          | .more l => go fuel next l
          | .send l data => .send { l with rest := b.extract next b.size } data
          | s => s
        | 0x53, .inside | 0x4b, .inside => go fuel next l
        | 0x5a, .inside => if body == ⟨#[0x49]⟩ then .ready (b.extract next b.size) else .bad "the server does not speak as PostgreSQL does"
        | _, _ => .bad "the server does not speak as PostgreSQL does"
  let size := l.size + data.size
  if size > 262144 then .bad "the server talks too much before it begins" else go (b.size / 5 + 1) 0 { l with size }

end Tsunagi.postgres
