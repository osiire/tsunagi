module
public import Tsunagi.Linux.Files
/-! Connections inside of this computer, notices of changes in a directory, and other things that need more than one
call. Each proof says what is open afterwards. -/

@[expose] public section
namespace Tsunagi.Linux

/-- Just `o` is new, or nothing has changed. -/
def Opened (k : Kernel) (o : Open) (r : Except UInt32 UInt32) (k' : Kernel) : Prop :=
  match r with | .ok fd => k fd = none ∧ k' = k.set fd (some o) | .error _ => k' = k

def giveUp {α : Type} (fd e : UInt32) : Talk (Except UInt32 α) := .call (.close fd) fun _ => .done (.error e)

/-- `name` without the zero byte at its end. Linux has room for 108 bytes. -/
def listenLocal (name : ByteArray) (queue : UInt32) : Talk (Except UInt32 UInt32) :=
  if name.size ≥ 108 then .done (.error 36) else
  .call .localSocket fun
  | .error e => .done (.error e)
  | .ok fd => .call (.bindLocal fd (name.push 0)) fun
    | .error e => giveUp fd e
    | .ok _ => .call (.listen fd queue) fun
      | .error e => giveUp fd e
      | .ok _ => .done (.ok fd)

/-- A TCP socket of the right kind at this address, where it can listen. `share`: other programs can have the same port. -/
def bindTo (ip : Ip) (port : UInt16) (buffer : UInt32) (share : Bool := false) : Talk (Except UInt32 UInt32) :=
  .call (.socket false ip.isSix) fun
  | .error e => .done (.error e)
  | .ok fd => .call (.setOption fd .reuse) fun
    | .error e => giveUp fd e
    | .ok _ => if share then .call (.setOption fd .share) fun
        | .error e => giveUp fd e
        | .ok _ => rest fd
      else rest fd
where
  rest (fd : UInt32) : Talk (Except UInt32 UInt32) :=
    .call (.setOption fd (.sendBuffer buffer)) fun
    | .error e => giveUp fd e
    | .ok _ => .call (.bind fd ip port) fun
      | .error e => giveUp fd e
      | .ok _ => .done (.ok fd)

/-- The same for UDP. -/
def udpAt (ip : Ip) (port : UInt16) : Talk (Except UInt32 UInt32) :=
  .call (.udp ip.isSix) fun
  | .error e => .done (.error e)
  | .ok fd => .call (.bindUdp fd ip port) fun
    | .error e => giveUp fd e
    | .ok _ => .done (.ok fd)

def connectLocal (name : ByteArray) : Talk (Except UInt32 UInt32) :=
  if name.size ≥ 108 then .done (.error 36) else
  .call .localSocket fun
  | .error e => .done (.error e)
  | .ok fd => .call (.connectLocal fd (name.push 0)) fun
    | .error e => giveUp fd e
    | .ok _ => .done (.ok fd)

/-- The directory must be there. After that, `recv` gives what `noticesIn` can read. -/
def watchDirectory (path : ByteArray) (reach : Reach := .below) : Talk (Except UInt32 UInt32) :=
  .call (.openDir (path.push 0) reach) fun
  | .error e => .done (.error e)
  | .ok dir => .call .notices fun
    | .error e => giveUp dir e
    | .ok fd => .call (.watchDir fd dir) fun
      | .error e => .call (.close fd) fun _ => giveUp dir e
      | .ok _ => .call (.close dir) fun _ => .done (.ok fd)

/-- The names of what has changed, and whether something is missing: then one has to look for oneself. -/
def noticesIn (b : ByteArray) : List String × Bool := go b.size 0 [] false
where
  number (i : Nat) : Nat := (b.data.getD i 0).toNat + 256 * ((b.data.getD (i + 1) 0).toNat + 256 * ((b.data.getD (i + 2) 0).toNat + 256 * (b.data.getD (i + 3) 0).toNat))
  -- struct inotify_event: which directory, what, cookie, the size of the name with zero bytes after it, the name.
  go : Nat → Nat → List String → Bool → List String × Bool
  | 0, _, names, lost => (names.reverse, lost)
  | fuel + 1, i, names, lost =>
    if i + 16 > b.size then (names.reverse, lost) else
    let size := number (i + 12)
    let raw := (b.extract (i + 16) (i + 16 + size)).data.toList.takeWhile (· != 0)
    -- 0x4000: there was too much. 0x8000: the directory is gone.
    if number (i + 4) / 0x4000 % 4 != 0 then go fuel (i + 16 + size) names true else
    match String.fromUTF8? ⟨raw.toArray⟩ with
    | some s => go fuel (i + 16 + size) (s :: names) lost
    | none => go fuel (i + 16 + size) names true

/-- Bytes that are free for us on the disk of a directory, and all. -/
def spaceAt (path : ByteArray) (reach : Reach := .below) : Talk (Except UInt32 (Nat × Nat)) :=
  .call (.openDir (path.push 0) reach) fun
  | .error e => .done (.error e)
  | .ok dir => .call (.space dir) fun r => .call (.close dir) fun _ => .done r

/-- After so many seconds of silence Linux asks the other side whether it is still there, and after three questions
without an answer the connection is broken. -/
def keepAlive (fd : UInt32) (seconds : Nat) : Talk (Except UInt32 UInt32) :=
  let idle := max 1 (min seconds 32767)
  .call (.setOption fd (.keepIdle (.ofNat idle))) fun
  | .error e => .done (.error e)
  | .ok _ => .call (.setOption fd (.keepInterval (.ofNat (max 1 (idle / 3))))) fun
    | .error e => .done (.error e)
    | .ok _ => .call (.setOption fd (.keepCount 3)) fun
      | .error e => .done (.error e)
      | .ok _ => .call (.setOption fd .keepAlive) .done

/-- The first of them that is a file that we may run. -/
def firstRunnable {α : Type} (name : α → ByteArray) : List α → Talk (Option α)
  | [] => .done none
  | a :: rest => .call (.runnable ((name a).push 0)) fun
    | .ok n => if n = 1 then .done (some a) else firstRunnable name rest
    | .error _ => firstRunnable name rest

/-! ## The proofs -/
set_option linter.unusedSimpArgs false
section
variable {k : Kernel}

theorem giveUp_safe {α : Type} {fd e : UInt32} {o : Open} (free : k fd = none) (c : o.phase.closable = true) :
    (giveUp fd e : Talk (Except UInt32 α)).safe (k.set fd (some o)) fun r k' => k' = k ∧ r = .error e :=
  ⟨by simp [may.eq_def, Kernel.is, Kernel.set_same, c], fun _ _ h => by cases h; exact ⟨set_set k fd free _, rfl⟩,
    fun _ => ⟨by simp [failed, set_set k fd free], rfl⟩⟩

theorem listenLocal_safe (name : ByteArray) (queue : UInt32) :
    (listenLocal name queue).safe k (Opened k { phase := .listening, nonblocking := true }) := by
  unfold listenLocal; split
  · rfl
  next short =>
  refine ⟨rfl, fun fd k₁ h => ?_, fun _ => rfl⟩
  obtain ⟨free, rfl⟩ := give_some h
  have at_ (o : Open) := Kernel.set_same k fd (some o)
  have size : (name.push 0).size ≤ 108 := by simp only [ByteArray.size_push]; omega
  refine ⟨by simp [may.eq_def, Kernel.is, at_, isName_push]; omega, fun _ k₁ h => ?_, fun e => ?_⟩
  · simp only [after.eq_def, change_at (at_ _), set_twice] at h; cases h
    refine ⟨by simp [may.eq_def, Kernel.is, at_], fun _ k₁ h => ?_, fun e => ?_⟩
    · simp only [after.eq_def, change_at (at_ _), set_twice] at h; cases h; exact ⟨free, rfl⟩
    · exact Talk.safe_mono (giveUp_safe free rfl) fun r _ h => by obtain ⟨rfl, rfl⟩ := h; rfl
  · exact Talk.safe_mono (giveUp_safe free rfl) fun r _ h => by obtain ⟨rfl, rfl⟩ := h; rfl

theorem bindTo_safe (ip : Ip) (port : UInt16) (buffer : UInt32) (share : Bool) :
    (bindTo ip port buffer share).safe k (Opened k { phase := .bound, six := ip.isSix }) := by
  refine ⟨rfl, fun fd k₁ h => ?_, fun _ => rfl⟩
  obtain ⟨free, rfl⟩ := give_some h
  have at_ (o : Open) := Kernel.set_same k fd (some o)
  have up (e : UInt32) (o : Open) (c : o.phase.closable = true) :
      (giveUp fd e : Talk (Except UInt32 UInt32)).safe (k.set fd (some o)) (Opened k { phase := .bound, six := ip.isSix }) :=
    Talk.safe_mono (giveUp_safe free c) fun r _ h => by obtain ⟨rfl, rfl⟩ := h; rfl
  have rest : (bindTo.rest ip port buffer fd).safe (k.set fd (some { phase := .fresh, six := ip.isSix })) (Opened k { phase := .bound, six := ip.isSix }) := by
    refine ⟨by simp [may.eq_def, Kernel.is, at_, Phase.isSocket], fun _ k₁ h => ?_, fun e => up e _ rfl⟩; cases h
    refine ⟨by simp [may.eq_def, Kernel.is, at_], fun _ k₁ h => ?_, fun e => up e _ rfl⟩
    simp only [after.eq_def, change_at (at_ _), set_twice] at h; cases h; exact ⟨free, rfl⟩
  refine ⟨by simp [may.eq_def, Kernel.is, at_, Phase.isSocket], fun _ k₁ h => ?_, fun e => up e _ rfl⟩; cases h
  dsimp only; split
  · refine ⟨by simp [may.eq_def, Kernel.is, at_, Phase.isSocket], fun _ k₁ h => ?_, fun e => up e _ rfl⟩; cases h
    exact rest
  · exact rest

theorem udpAt_safe (ip : Ip) (port : UInt16) :
    (udpAt ip port).safe k (Opened k { phase := .udp, nonblocking := true }) := by
  refine ⟨rfl, fun fd k₁ h => ?_, fun _ => rfl⟩
  obtain ⟨free, rfl⟩ := give_some h
  have at_ (o : Open) := Kernel.set_same k fd (some o)
  refine ⟨by simp [may.eq_def, Kernel.is, at_], fun _ k₁ h => by cases h; exact ⟨free, rfl⟩, fun e => ?_⟩
  exact Talk.safe_mono (giveUp_safe free rfl) fun r _ h => by obtain ⟨rfl, rfl⟩ := h; rfl

theorem connectLocal_safe (name : ByteArray) :
    (connectLocal name).safe k (Opened k { phase := .connected, nonblocking := true }) := by
  unfold connectLocal; split
  · rfl
  next short =>
  refine ⟨rfl, fun fd k₁ h => ?_, fun _ => rfl⟩
  obtain ⟨free, rfl⟩ := give_some h
  have at_ (o : Open) := Kernel.set_same k fd (some o)
  have size : (name.push 0).size ≤ 108 := by simp only [ByteArray.size_push]; omega
  refine ⟨by simp [may.eq_def, Kernel.is, at_, isName_push]; omega, fun _ k₁ h => ?_, fun e => ?_⟩
  · simp only [after.eq_def, change_at (at_ _), set_twice] at h; cases h; exact ⟨free, rfl⟩
  · exact Talk.safe_mono (giveUp_safe free rfl) fun r _ h => by obtain ⟨rfl, rfl⟩ := h; rfl

theorem watchDirectory_safe (path : ByteArray) (reach : Reach) :
    (watchDirectory path reach).safe k (Opened k { phase := .notices, nonblocking := true }) := by
  refine ⟨isName_push _, fun dir k₁ h => ?_, fun _ => rfl⟩
  obtain ⟨free, rfl⟩ := give_some h
  refine ⟨rfl, fun fd k₁ h => ?_, fun e => ?_⟩
  · obtain ⟨free', rfl⟩ := give_some h
    have ne : fd ≠ dir := by rintro rfl; simp [Kernel.set] at free'
    have free'' : k fd = none := by simpa [Kernel.set, ne] using free'
    have back : ((k.set dir (some { phase := .dir })).set fd (some { phase := .notices, nonblocking := true })).set dir none
        = k.set fd (some { phase := .notices, nonblocking := true }) := by
      funext x; by_cases a : x = dir <;> by_cases b : x = fd <;> simp [Kernel.set, a, b, free, Ne.symm ne]
      · exact fun h => absurd h ne
    refine ⟨by simp [may.eq_def, Kernel.is, Kernel.set, Ne.symm ne], fun _ k₁ h => ?_, fun e => ?_⟩
    · cases h
      exact ⟨by simp [may.eq_def, Kernel.is, Kernel.set, Ne.symm ne, Phase.closable], fun _ _ h => by cases h; exact ⟨free'', back⟩,
        fun _ => ⟨free'', back⟩⟩
    · have rest : (giveUp dir e : Talk (Except UInt32 UInt32)).safe (k.set dir (some { phase := .dir })) (Opened k { phase := .notices, nonblocking := true }) :=
        Talk.safe_mono (giveUp_safe free rfl) fun r _ h => by obtain ⟨rfl, rfl⟩ := h; rfl
      refine ⟨by simp [failed, may.eq_def, Kernel.is, Kernel.set, Phase.closable], fun _ _ h => ?_, fun _ => ?_⟩
      · cases h; simp only [failed, set_set _ fd free']; exact rest
      · simp only [failed, set_set _ fd free']; exact rest
  · exact Talk.safe_mono (giveUp_safe free rfl) fun r _ h => by obtain ⟨rfl, rfl⟩ := h; rfl

theorem spaceAt_safe (path : ByteArray) (reach : Reach) : (spaceAt path reach).safe k fun _ k' => k' = k := by
  refine ⟨isName_push _, fun dir k₁ h => ?_, fun _ => rfl⟩
  obtain ⟨free, rfl⟩ := give_some h
  have last (r : Except UInt32 (Nat × Nat)) : (Talk.call (.close dir) fun _ => .done r).safe (k.set dir (some { phase := .dir })) fun _ k' => k' = k :=
    ⟨by simp [may.eq_def, Kernel.is, Kernel.set_same, Phase.closable], fun _ _ h => by cases h; exact set_set k dir free _,
      fun _ => set_set k dir free _⟩
  exact ⟨by simp [may.eq_def, Kernel.is, Kernel.set], fun _ k₁ h => by cases h; exact last _, fun e => last _⟩

theorem firstRunnable_safe {α : Type} (name : α → ByteArray) (l : List α) : (firstRunnable name l).safe k fun _ k' => k' = k := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    refine ⟨isName_push _, fun _ _ h => ?_, fun _ => ih⟩
    cases h; dsimp only; split
    · rfl
    · exact ih

theorem keepAlive_safe {fd : UInt32} {o : Open} (h : k fd = some o) (p : o.phase.isSocket = true) (seconds : Nat) :
    (keepAlive fd seconds).safe k fun _ k' => k' = k := by
  have m (x : SocketOption) : may k (.setOption fd x) = true := by simp [may.eq_def, Kernel.is, h, p]
  refine ⟨m _, fun _ _ h => ?_, fun _ => rfl⟩; cases h
  refine ⟨m _, fun _ _ h => ?_, fun _ => rfl⟩; cases h
  refine ⟨m _, fun _ _ h => ?_, fun _ => rfl⟩; cases h
  exact ⟨m _, fun _ _ h => by cases h; rfl, fun _ => rfl⟩
end
end Tsunagi.Linux
