module
public import TsunagiHttp.Multipart
/-! The parts that receive a form with files: `takeForm` in memory, `storeForm` into a directory. -/

@[expose] public section
namespace Tsunagi.http

tsu function noForm -> ok (answer : Answer) := ok (.text "This is no form.\n" 415)
tsu function typeOfBody (request : Request) -> ok (type : text) := ok ((request.header "content-type").getD "")
tsu function formIn (type : text, body : bytes) -> ok (form : Form) | bad | large | other apart :=
  match readForm type body with
  | some (.form f) => ok f
  | some .bad => bad
  | some .large => large
  | none => other

/-- a form of any kind, with or without files, of at most `most` bytes. All of it is in memory: for large files take `storeForm`. `seconds` is for all of it. `over` is as with `takeBody`, and `status` can also be 415: that was no form -/
tsu part takeForm (conn : owing, request : Request, most : nat, seconds : nat) -> got (conn : owing, form : Form) | over (status : nat)
  takeBody
    | over => return over
  typeOfBody
  formIn
    | ok => return got
    | bad => senseless
    | large => tooLarge
    | other => noForm
  owing.open it=conn
  statusOf
  sayNo
  return over

/-! ## Into a directory -/

/-- `plain`: it can have no files -/
tsu function cutterFor (request : Request, most : nat) -> ok (cutter : Cutter) | plain | no (answer : Answer) :=
  let type := (request.header "content-type").getD ""
  match boundaryOf type with
  | some b => ok (cutter b most)
  | none => if (trimmed (type.takeWhile (· != ';')).toString).toLower == "application/x-www-form-urlencoded" then plain else no (.text "This is no form.\n" 415)
tsu function cut (cutter : Cutter) -> more (cutter : Cutter) | file (cutter : Cutter, upload : Upload) | piece (cutter : Cutter, bytes : bytes) | ended (cutter : Cutter) | bad | large :=
  match cutter.next with
  | .more c => more c
  | .file c u => file c u
  | .piece c data => piece c data
  | .ended c => ended c
  | .bad => bad
  | .large => large
tsu function feed (cutter : Cutter, data : bytes) -> ok (cutter : Cutter) | large := match cutter.feed data with | some c => ok c | none => large
tsu function allOf (cutter : Cutter) -> yes (form : Form) | no := match cutter.whole with | some f => yes f | none => no

/-- the next thing in it. `no`: it was wrong, too long or too late, and `answer` says so -/
tsu part nextCut (conn : owing, cutter : Cutter, deadline : time) -> file (conn : owing, cutter : Cutter, upload : Upload) | piece (conn : owing, cutter : Cutter, bytes : bytes) | ended (conn : owing, cutter : Cutter) | whole (conn : owing, form : Form) | no (conn : owing, answer : Answer) | gone (conn : handle)
  repeat
    cut
      | file => return file
      | piece => return piece
      | ended => return ended
      | bad => senseless; return no
      | large => tooLarge; return no
      | more => takePiece
          | gone => return gone
          | bad => senseless; return no
          | late => tooLate; return no
          | whole =>
            allOf
              | no => senseless; return no
            return whole
          | got =>
            feed
              | large => tooLarge; return no

tsu function storedName (data : bytes) -> ok (name : text) := ok (hex.text data)
tsu function noFiles -> ok (names : texts, at_ : nat) := ok [] 0
tsu function oneMore (names : texts, name : text) -> ok (names : texts) := ok (name :: names)
tsu function keepFile (cutter : Cutter, upload : Upload, name : text, at_ : nat) -> ok (cutter : Cutter) := ok (cutter.keep { upload with size := at_, stored := name })
tsu function theirNames (form : Form) -> ok (names : texts) := ok ((form.files.map (·.stored)).filter (!·.isEmpty))
tsu function nextName (names : texts) -> yes (name : text, names : texts) | no := match names with | n :: l => yes n l | [] => no
/-- the place of a file in a directory, such as one from `storeForm`. `bad`: that is no name of a file -/
tsu function stored (directory : place, name : text) -> ok (path : place) | bad := match directory.child name.toUTF8 with | some p => ok p | none => bad
tsu function noPlace -> ok (why : reason) := ok .impossible

tsu function behind (at_ : nat, bytes : bytes) -> ok (at_ : nat) := ok (at_ + bytes.size)
/-- Another thread writes, since a disk can take long. -/
tsu part writePiece (data : data, at_ : nat, bytes : bytes) -> ok (data : data, at_ : nat) | failed (why : reason) apart
  writeAt place=at_
    | err => close it=data; return failed
  behind
  return ok
tsu part writeEnd (data : data) -> ok | failed (why : reason) apart
  dataToDisk
    | err => close it=data; return failed
  close it=data
  return ok
tsu part removeNames (directory : place, names : texts) -> done apart
  repeat
    nextName
      | no => return done
    stored
      | bad => continue
    removeFile
      | ok | missing | err => continue

/-- a file that can be written, with a name that nobody can guess. Only the user of this program can read it -/
tsu part newFile (directory : place) -> ok (data : data, name : text) | failed (why : reason)
  random size=16
    | err => return failed
  storedName
  stored
    | bad => noPlace; return failed
  openData path=path
    | err => return failed
  setMode mode=384
    | err => close it=data; return failed
  return ok

/-- removes the files of a form from the directory again, for example if the program does not want them -/
tsu part dropForm (directory : place, form : Form) -> done
  theirNames
  removeNames
  return done

/-- a form of any kind, of at most `most` bytes, whose files go into the directory while they come, so they can be large. There each has a name of 32 digits, `upload.stored`, which has nothing to do with what the client calls it. The directory must be there, and should be one that is not served. When it is `got`, the disk has all of them. If not, none is left. The fields are in memory, at most 1 MB. `over` is as with `takeForm`. `failed`: the disk does not take it, and an answer is still owed. `seconds` is for all of it, so think of slow connections -/
tsu part storeForm (conn : owing, request : Request, directory : place, most : nat, seconds : nat) -> got (conn : owing, form : Form) | over (status : nat) | failed (conn : owing, why : reason)
  noFiles
  cutterFor
    | plain =>
      takeForm
        | over => return over
      return got
    | no => owing.open it=conn; statusOf; sayNo; return over
  owing.open it=conn
  lengthFits
    | no => tooLarge; statusOf; sayNo; return over
  owing.make it=conn
  after
  repeat
    nextCut
      | whole => return got
      | gone => close it=conn; removeNames; justGone; return over
      | no => removeNames; owing.open it=conn; statusOf; sayNo; return over
      -- These come only behind `file`.
      | piece | ended => continue
    newFile
      | failed => removeNames; return failed
    oneMore
    noFiles names=unused
    repeat
      nextCut
        | piece =>
          writePiece
            | failed => removeNames; return failed
          continue
        | ended => break
        | gone => close it=data; close it=conn; removeNames; justGone; return over
        | no => close it=data; removeNames; owing.open it=conn; statusOf; sayNo; return over
        | whole | file => break
    writeEnd
      | failed => removeNames; return failed
    keepFile

end Tsunagi.http
