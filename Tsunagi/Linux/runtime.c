// What the runtime of Lean does when any program starts, without what `tsu` never uses: libuv, with a thread that waits for nothing and
// seven open files.
//
// These have the names of `libuv.cpp` in the runtime. This library comes before it, so the linker takes these and leaves that file out.
// If something brings it in after all, its own ones win, since these are weak. Then all is as Lean does it.
//
// The linker cannot say whether somebody uses libuv. So `tsu` says it (`withoutLibuv` in `Syntax.lean`), with a function of this name in the
// program. Without it, as in programs that are not made by `tsu` or that take `Std.Async`, libuv begins as always.
// Lean does not promise these names. `tests/threads.py` sees whether both ways still work with a new version.
#include <lean/lean.h>
#define WEAK __attribute__((weak))
extern WEAK void tsunagi_without_libuv(void);

void timers(void) __asm__("_ZN4lean22initialize_libuv_timerEv");
void tcp(void) __asm__("_ZN4lean27initialize_libuv_tcp_socketEv");
void udp(void) __asm__("_ZN4lean27initialize_libuv_udp_socketEv");
void signals(void) __asm__("_ZN4lean23initialize_libuv_signalEv");
void processes(void) __asm__("_ZN4lean24initialize_libuv_processEv");
void start(void *loop) __asm__("_ZN4lean10event_loop5startEv");
extern char loop[] __asm__("_ZN4lean9global_evE");
char **uv_setup_args(int argc, char **argv);
unsigned uv_version(void);

WEAK void initialize_libuv(void) {
  if (tsunagi_without_libuv) return;
  timers(); tcp(); udp(); signals(); processes();
  start(loop);
}
WEAK char **lean_setup_args(int argc, char **argv) { return uv_setup_args(argc, argv); }
WEAK lean_obj_res lean_libuv_version(lean_obj_arg unit) { (void)unit; return lean_unsigned_to_nat(uv_version()); }
