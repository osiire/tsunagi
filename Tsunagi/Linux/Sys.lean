module
public import Tsunagi.Linux.Spec
/-! Makes the calls of the table: each is one function of `Linux/sys.c`, and that one system call.
Nothing is decided here. An error is the error number. -/

@[expose] public section
namespace Tsunagi.Linux
namespace Sys
abbrev Out (α : Type) := BaseIO (Except UInt32 α)
instance {α} : Inhabited (Out α) := ⟨(pure (Except.error 0) : BaseIO (Except UInt32 α))⟩

/-- As C gives it: whether it is IPv6, the two halves (IPv4 is in the second one), the zone, and the port. -/
abbrev Address := Bool × UInt64 × UInt64 × UInt32 × UInt32
def Address.read : Address → Ip × UInt16
  | (six, high, low, zone, port) => ((if six then Ip.six high low zone else .four low.toUInt32).plain, port.toUInt16)
/-- The same in the other direction, for calls that take one. -/
def give {α : Type} (f : Bool → UInt64 → UInt64 → UInt32 → α) : Ip → α
  | .four n => f false 0 n.toUInt64 0
  | .six high low zone => f true high low zone

@[extern "tsunagi_linux_socket"] opaque socket (nonblocking six : Bool) : Out UInt32
@[extern "tsunagi_linux_set_option"] opaque setOption (fd level option value : UInt32) : Out UInt32
@[extern "tsunagi_linux_bind"] opaque bind (fd : UInt32) (six : Bool) (high low : UInt64) (zone : UInt32) (port : UInt16) : Out UInt32
@[extern "tsunagi_linux_listen"] opaque listen (fd backlog : UInt32) : Out UInt32
@[extern "tsunagi_linux_set_nonblocking"] opaque setNonblocking (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_accept"] opaque accept (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_connect"] opaque connect (fd : UInt32) (six : Bool) (high low : UInt64) (zone : UInt32) (port : UInt16) : Out UInt32
@[extern "tsunagi_linux_peer"] opaque peer (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_problem"] opaque problem (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_end_sending"] opaque endSending (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_recv"] opaque recv (fd most : UInt32) : Out ByteArray
@[extern "tsunagi_linux_send"] opaque send (fd : UInt32) (bytes : @& ByteArray) (sent : UInt64) : Out UInt32
@[extern "tsunagi_linux_close"] opaque close (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_epoll_create"] opaque epollCreate : Out UInt32
@[extern "tsunagi_linux_epoll_ctl"] opaque epollCtl (epoll what fd events : UInt32) (id : UInt64) : Out UInt32
@[extern "tsunagi_linux_epoll_wait"] opaque epollWait (epoll milliseconds : UInt32) : Out (Array Nat)
@[extern "tsunagi_linux_open"] opaque openFile (name : @& ByteArray) (anywhere : Bool) : Out UInt32
@[extern "tsunagi_linux_create"] opaque create (name : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_read"] opaque read (fd most : UInt32) : Out ByteArray
@[extern "tsunagi_linux_write"] opaque write (fd : UInt32) (bytes : @& ByteArray) (written : UInt64) : Out UInt32
@[extern "tsunagi_linux_rename"] opaque rename (old new : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_stat"] opaque stat (fd : UInt32) : Out (UInt32 × Nat)
@[extern "tsunagi_linux_sync"] opaque sync (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_clock"] opaque clock : Out Nat
@[extern "tsunagi_linux_write_pipe"] opaque writePipe (fd : UInt32) (bytes : @& ByteArray) (sent : UInt64) : Out UInt32
@[extern "tsunagi_linux_random"] opaque random (size : UInt32) : Out ByteArray
@[extern "tsunagi_linux_open_input"] opaque openInput : Out UInt32
@[extern "tsunagi_linux_open_dir"] opaque openDir (name : @& ByteArray) (anywhere : Bool) : Out UInt32
@[extern "tsunagi_linux_list"] opaque list (dir : UInt32) : Out ByteArray
@[extern "tsunagi_linux_make_dir"] opaque makeDir (dir : UInt32) (name : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_remove"] opaque remove (dir : UInt32) (name : @& ByteArray) (directory : Bool) : Out UInt32
@[extern "tsunagi_linux_info"] opaque info (dir : UInt32) (name : @& ByteArray) : Out (UInt32 × UInt32 × Nat × Nat)
@[extern "tsunagi_linux_move"] opaque move (dir : UInt32) (name : @& ByteArray) (toDir : UInt32) (new : @& ByteArray) (replace : Bool) : Out UInt32
@[extern "tsunagi_linux_open_data"] opaque openData (name : @& ByteArray) (anywhere : Bool) : Out UInt32
@[extern "tsunagi_linux_create_in"] opaque createIn (dir : UInt32) (name : @& ByteArray) (mode : UInt32) : Out UInt32
@[extern "tsunagi_linux_set_mode"] opaque setMode (fd mode : UInt32) : Out UInt32
@[extern "tsunagi_linux_read_at"] opaque readAt (fd most : UInt32) (offset : UInt64) : Out ByteArray
@[extern "tsunagi_linux_write_at"] opaque writeAt (fd : UInt32) (bytes : @& ByteArray) (written offset : UInt64) : Out UInt32
@[extern "tsunagi_linux_resize"] opaque resize (fd : UInt32) (size : UInt64) : Out UInt32
@[extern "tsunagi_linux_lock"] opaque lock (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_pipe"] opaque pipe : Out (UInt32 × UInt32)
/-- `own`: with our environment, and not with `variables`. No `errors` is 0xffffffff. -/
@[extern "tsunagi_linux_spawn"] opaque spawn (program : @& ByteArray) (arguments variables : @& Array ByteArray) (own : Bool) (input output errors : UInt32) : Out UInt32
/-- A million, if it runs still. -/
@[extern "tsunagi_linux_outcome"] opaque outcome (child : UInt32) : Out UInt32
@[extern "tsunagi_linux_signal"] opaque signal (child number : UInt32) : Out UInt32
@[extern "tsunagi_linux_signals"] opaque signals : Out UInt32
@[extern "tsunagi_linux_peer_address"] opaque peerAddress (fd : UInt32) : Out Address
@[extern "tsunagi_linux_peer_user"] opaque peerUser (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_udp"] opaque udp (six : Bool) : Out UInt32
@[extern "tsunagi_linux_send_to"] opaque sendTo (fd : UInt32) (six : Bool) (high low : UInt64) (zone : UInt32) (port : UInt16) (bytes : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_receive_from"] opaque receiveFrom (fd most : UInt32) : Out (ByteArray × Address)
@[extern "tsunagi_linux_local_socket"] opaque localSocket : Out UInt32
@[extern "tsunagi_linux_bind_local"] opaque bindLocal (fd : UInt32) (name : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_connect_local"] opaque connectLocal (fd : UInt32) (name : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_open_terminal"] opaque openTerminal : Out UInt32
@[extern "tsunagi_linux_window_size"] opaque windowSize (fd : UInt32) : Out (UInt32 × UInt32)
@[extern "tsunagi_linux_raw_on"] opaque rawOn (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_raw_off"] opaque rawOff (fd : UInt32) : Out UInt32
@[extern "tsunagi_linux_process_name"] opaque processName (name : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_no_new_privileges"] opaque noNewPrivileges : Out UInt32
@[extern "tsunagi_linux_not_dumpable"] opaque notDumpable : Out UInt32
@[extern "tsunagi_linux_set_limit"] opaque setLimit (what : UInt32) (value : UInt64) : Out UInt32
@[extern "tsunagi_linux_confine"] opaque confine : Out UInt32
@[extern "tsunagi_linux_system"] opaque system : Out (Nat × Nat × Nat × Nat)
@[extern "tsunagi_linux_usage"] opaque usage : Out (Nat × Nat)
@[extern "tsunagi_linux_space"] opaque space (dir : UInt32) : Out (Nat × Nat)
@[extern "tsunagi_linux_notices"] opaque notices : Out UInt32
@[extern "tsunagi_linux_watch_dir"] opaque watchDir (fd dir : UInt32) : Out UInt32
/-- C does not look into jobs and answers. Their types are those of the line. -/
@[extern "tsunagi_linux_crew"] opaque crew {job answer letter : Type} : Out (Crew job answer letter × UInt32)
@[extern "tsunagi_linux_thread"] opaque thread (work : BaseIO Unit) : Out UInt32
@[extern "tsunagi_linux_hand"] opaque hand {job answer letter : Type} (crew : @& Crew job answer letter) (what : job) : Out UInt32
@[extern "tsunagi_linux_next_job"] opaque nextJob {job answer letter : Type} (crew : @& Crew job answer letter) (bell : UInt32) (rest : Bool) : Out (Option job)
@[extern "tsunagi_linux_report"] opaque report {job answer letter : Type} (crew : @& Crew job answer letter) (what : answer) : Out UInt32
@[extern "tsunagi_linux_reports"] opaque reports {job answer letter : Type} (crew : @& Crew job answer letter) (bell : UInt32) : Out (List answer)
@[extern "tsunagi_linux_enlist"] opaque enlist {job answer letter : Type} (crew : @& Crew job answer letter) : Out UInt32
@[extern "tsunagi_linux_open_box"] opaque openBox {job answer letter : Type} (crew : @& Crew job answer letter) (most : UInt32) : Out (UInt32 × Nat)
@[extern "tsunagi_linux_end_box"] opaque endBox {job answer letter : Type} (crew : @& Crew job answer letter) (box : UInt32) : Out (List letter)
@[extern "tsunagi_linux_close_box"] opaque closeBox {job answer letter : Type} (crew : @& Crew job answer letter) (box : UInt32) : Out UInt32
@[extern "tsunagi_linux_post"] opaque post {job answer letter : Type} (crew : @& Crew job answer letter) (to : @& Nat) (what : letter) : Out UInt32
@[extern "tsunagi_linux_poll"] opaque poll {job answer letter : Type} (crew : @& Crew job answer letter) (box : UInt32) : Out (Option letter)
@[extern "tsunagi_linux_expect"] opaque expect {job answer letter : Type} (crew : @& Crew job answer letter) (box bell : UInt32) : Out Bool
@[extern "tsunagi_linux_news"] opaque news {job answer letter : Type} (crew : @& Crew job answer letter) (bell : UInt32) : Out (List UInt32)
@[extern "tsunagi_linux_common"] opaque common {α : Type} (first : α) : Out (Common α)
@[extern "tsunagi_linux_update"] opaque update {α β : Type} (common : @& Common α) (writes : UInt64) (f : α → β × α) : Out β
@[extern "tsunagi_linux_attempt"] opaque attempt {α β : Type} (common : @& Common α) (writes : UInt64) (f : α → Option β × α) : Out (Option β × UInt64)
@[extern "tsunagi_linux_park_at"] opaque parkAt {α job answer letter : Type} (crew : @& Crew job answer letter) (common : @& Common α) (uses seen : UInt64) (what : job) : Out UInt32
@[extern "tsunagi_linux_watch"] opaque watch {α job answer letter : Type} (crew : @& Crew job answer letter) (common : @& Common α) (uses seen : UInt64) (bell : UInt32) : Out Bool
@[extern "tsunagi_linux_park"] opaque park {job answer letter : Type} (crew : @& Crew job answer letter) (box : UInt32) (what : job) : Out UInt32
@[extern "tsunagi_linux_tls_trust"] opaque tlsTrust (pem : @& ByteArray) : Out Trust
@[extern "tsunagi_linux_tls_begin"] opaque tlsBegin (trust : @& Trust) (host : @& String) : Out Session
@[extern "tsunagi_linux_tls_identity"] opaque tlsIdentity (certificates key : @& ByteArray) : Out Identity
@[extern "tsunagi_linux_tls_join"] opaque tlsJoin (first second : @& Identity) : Out Identity
@[extern "tsunagi_linux_tls_lists"] opaque tlsLists (session : @& Session) : Out ByteArray
@[extern "tsunagi_linux_tls_revoked"] opaque tlsRevoked (session : @& Session) (lists : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_tls_greet"] opaque tlsGreet (identity : @& Identity) : Out Session
@[extern "tsunagi_linux_tls_offer"] opaque tlsOffer (session : @& Session) (names : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_tls_agreed"] opaque tlsAgreed (session : @& Session) : Out ByteArray
@[extern "tsunagi_linux_tls_shake"] opaque tlsShake (session : @& Session) : Out UInt32
@[extern "tsunagi_linux_tls_give"] opaque tlsGive (session : @& Session) (bytes : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_tls_take"] opaque tlsTake (session : @& Session) : Out ByteArray
@[extern "tsunagi_linux_tls_read"] opaque tlsRead (session : @& Session) : Out (Option ByteArray)
@[extern "tsunagi_linux_tls_write"] opaque tlsWrite (session : @& Session) (bytes : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_tls_end"] opaque tlsEnd (session : @& Session) : Out UInt32
/-- From /proc/self/cmdline. -/
def arguments : BaseIO (Except UInt32 (List String)) := do
  match ← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO with
  | .error _ => return .error 12
  | .ok all => match String.fromUTF8? (all.extract 0 (all.size - 1)) with
    | some s => return .ok ((s.splitOn "\x00").drop 1)
    | none => return .error 84
@[extern "tsunagi_linux_runnable"] opaque runnable (name : @& ByteArray) : Out UInt32
@[extern "tsunagi_linux_print"] opaque print (bytes : @& ByteArray) : Out UInt32
end Sys

def Call.run : {α : Type} → Call α → BaseIO (Except UInt32 α)
  | _, .socket nonblocking six => Sys.socket nonblocking six
  | _, .setOption fd option => let (level, number, value) := option.numbers; Sys.setOption fd level number value
  | _, .bind fd ip port | _, .bindUdp fd ip port => Sys.give (Sys.bind fd) ip port
  | _, .listen fd backlog => Sys.listen fd backlog
  | _, .setNonblocking fd => Sys.setNonblocking fd
  | _, .accept fd => Sys.accept fd
  | _, .connect fd ip port => Sys.give (Sys.connect fd) ip port
  | _, .peer fd => Sys.peer fd
  | _, .problem fd => Sys.problem fd
  | _, .endSending fd => Sys.endSending fd
  | _, .recv .socket fd most => Sys.recv fd most
  | _, .recv .pipe fd most | _, .recv .terminal fd most => Sys.read fd most
  | _, .send .socket fd bytes sent _ => Sys.send fd bytes (.ofNat sent)
  | _, .send .pipe fd bytes sent _ | _, .send .terminal fd bytes sent _ => Sys.writePipe fd bytes (.ofNat sent)
  | _, .close fd => Sys.close fd
  | _, .epollCreate => Sys.epollCreate
  | _, .epollCtl epoll what fd events id =>
    Sys.epollCtl epoll (match what with | .add => 1 | .change => 3 | .remove => 2) fd events id
  | _, .epollWait epoll milliseconds => Sys.epollWait epoll milliseconds
  | _, .openFile name reach => Sys.openFile name (reach == .anywhere)
  | _, .create name => Sys.create name
  | _, .read fd most => Sys.read fd most
  | _, .write fd bytes written => Sys.write fd bytes written
  | _, .rename old new => Sys.rename old new
  | _, .stat fd => Sys.stat fd
  | _, .sync fd => Sys.sync fd
  | _, .clock => Sys.clock
  | _, .print bytes => Sys.print bytes
  | _, .output bytes written => Sys.write 1 bytes written
  | _, .random size => Sys.random size
  | _, .arguments => Sys.arguments
  | _, .environment name => do return .ok (← IO.getEnv name)
  | _, .runnable name => Sys.runnable name
  | _, .openInput => Sys.openInput
  | _, .openDir name reach => Sys.openDir name (reach == .anywhere)
  | _, .list dir => Sys.list dir
  | _, .makeDir dir name => Sys.makeDir dir name
  | _, .remove dir name directory => Sys.remove dir name directory
  | _, .info dir name => do return (← Sys.info dir name).map fun (type, mode, size, changed) => { type, mode, size, changed }
  | _, .move dir name toDir new replace => Sys.move dir name toDir new replace
  | _, .openData name reach => Sys.openData name (reach == .anywhere)
  | _, .createIn dir name mode => Sys.createIn dir name mode
  | _, .setMode fd mode => Sys.setMode fd mode
  | _, .readAt fd most offset => Sys.readAt fd most offset
  | _, .writeAt fd bytes written offset => Sys.writeAt fd bytes written offset
  | _, .resize fd size => Sys.resize fd size
  | _, .lock fd => Sys.lock fd
  | _, .pipe => Sys.pipe
  | _, .spawn program args variables from_ to errors => Sys.spawn program args.toArray (variables.getD []).toArray variables.isNone from_ to (errors.getD 0xffffffff)
  | _, .outcome child => do return (← Sys.outcome child).map fun n => if n == 1000000 then none else some n.toNat
  | _, .signal child number => Sys.signal child number
  | _, .signals => Sys.signals
  | _, .peerAddress fd => do return (← Sys.peerAddress fd).map (·.read)
  | _, .peerUser fd => Sys.peerUser fd
  | _, .udp six => Sys.udp six
  | _, .sendTo fd ip port bytes => Sys.give (Sys.sendTo fd) ip port bytes
  | _, .receiveFrom fd most => do return (← Sys.receiveFrom fd most).map fun (data, a) => (data, a.read)
  | _, .localSocket => Sys.localSocket
  | _, .bindLocal fd name => Sys.bindLocal fd name
  | _, .connectLocal fd name => Sys.connectLocal fd name
  | _, .openTerminal => Sys.openTerminal
  | _, .windowSize fd => Sys.windowSize fd
  | _, .rawOn fd => Sys.rawOn fd
  | _, .rawOff fd => Sys.rawOff fd
  | _, .setProcess (.name name) => Sys.processName name
  | _, .setProcess .noNewPrivileges => Sys.noNewPrivileges
  | _, .setProcess .notDumpable => Sys.notDumpable
  -- RLIMIT_AS, RLIMIT_NOFILE, RLIMIT_NPROC, RLIMIT_FSIZE, RLIMIT_CPU
  | _, .setLimit what value => Sys.setLimit (match what with | .memory => 9 | .files => 7 | .processes => 6 | .fileSize => 1 | .processor => 0) value
  | _, .confine => Sys.confine
  | _, .system => do return (← Sys.system).map fun (memory, free, load, running) => { memory, free, load, running }
  | _, .usage => Sys.usage
  | _, .space dir => Sys.space dir
  | _, .notices => Sys.notices
  | _, .watchDir fd dir => Sys.watchDir fd dir
  | _, .crew _ _ _ => Sys.crew
  | _, .thread duty => Sys.thread duty.run
  | _, @Call.hand _ _ _ _ line what => Sys.hand line what
  | _, @Call.nextJob _ _ _ _ line bell rest => Sys.nextJob line bell rest
  | _, @Call.report _ _ _ _ line what => Sys.report line what
  | _, @Call.reports _ _ _ _ line bell => Sys.reports line bell
  | _, .enlist line => Sys.enlist line
  | _, .openBox line most => Sys.openBox line most
  | _, .closeBox line box => Sys.closeBox line box
  | _, @Call.endBox _ _ _ _ line box => Sys.endBox line box
  | _, @Call.post _ _ _ _ line to what => Sys.post line to what
  | _, .common first => Sys.common first
  | _, .update place writes f => Sys.update place writes f
  | _, .attempt place writes f => Sys.attempt place writes f
  | _, @Call.parkAt _ _ _ _ _ line place uses seen what => Sys.parkAt line place uses seen what
  | _, .watch line place uses seen bell => Sys.watch line place uses seen bell
  | _, @Call.poll _ _ _ _ line box => Sys.poll line box
  | _, .expect line box bell => Sys.expect line box bell
  | _, .news line bell => Sys.news line bell
  | _, @Call.park _ _ _ _ line box what => Sys.park line box what
  | _, .tlsTrust pem => Sys.tlsTrust pem
  | _, .tlsBegin trust host => Sys.tlsBegin trust host
  | _, .tlsIdentity certificates key => Sys.tlsIdentity certificates key
  | _, .tlsJoin first second => Sys.tlsJoin first second
  | _, .tlsLists session => Sys.tlsLists session
  | _, .tlsRevoked session lists => Sys.tlsRevoked session lists
  | _, .tlsGreet identity => Sys.tlsGreet identity
  | _, .tlsOffer session names => Sys.tlsOffer session names
  | _, .tlsAgreed session => Sys.tlsAgreed session
  | _, .tlsShake session => Sys.tlsShake session
  | _, .tlsGive session bytes => Sys.tlsGive session bytes
  | _, .tlsTake session => Sys.tlsTake session
  | _, .tlsRead session => Sys.tlsRead session
  | _, .tlsWrite session bytes => Sys.tlsWrite session bytes
  | _, .tlsEnd session => Sys.tlsEnd session
  | _, .now => do return .ok (← IO.monoMsNow)

def Talk.run {α : Type} : Talk α → BaseIO α
  | .done a => pure a
  | .call c next => do (next (← c.run)).run
end Tsunagi.Linux
