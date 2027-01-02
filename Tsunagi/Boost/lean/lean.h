// In place of `lean.h`, for `Tsunagi/Linux/sys.c`: the few things that its calls need, for the values of `own.h`. So each call is the same C as with Lean, and the comparison with the kernel (`tests/linux/real.sh`) is about it too.
#pragma once
typedef struct lean_object lean_object; typedef lean_object *lean_obj_arg, *b_lean_obj_arg, *lean_obj_res;
#define O(v) ((lean_object *)(V)(v))
INL lean_object *lean_box(size_t n) { return O(N(n)); }
INL lean_object *lean_box_uint32(uint32_t n) { return O(N(n)); }
INL lean_object *lean_box_uint64(uint64_t n) { return O(box64(n)); }
INL lean_object *lean_uint64_to_nat(uint64_t n) { return O(big(n)); }
INL lean_object *lean_alloc_ctor(unsigned tag, unsigned n, unsigned extra) { return O(ctor(tag, n, extra, (V[4]){ E, E, E, E })); }
INL void lean_ctor_set(lean_object *o, unsigned i, lean_object *x) { FIELD(o, i) = (V)x; }
INL uint8_t *lean_sarray_cptr(lean_object *o) { return B(o)->d; }
INL size_t lean_sarray_size(lean_object *o) { return B(o)->size; }
// Only for what a call is to fill: `lean_sarray_set_size` comes next, and says how much there is.
INL lean_object *lean_alloc_sarray(unsigned each, size_t size, size_t cap) { Buf *b = buffer(cap); b->used = cap; return O(view(b->d, size, b)); }
INL void lean_sarray_set_size(lean_object *o, size_t n) { Buf *b = B(o)->b; B(o)->size = n; b->used = n; }
INL void lean_dec_ref(lean_object *o) { (void)o; }
INL size_t lean_array_size(lean_object *o) { return A((V)o)->size; }
INL lean_object *lean_array_get_core(lean_object *o, size_t i) { return O(A((V)o)->d[i]); }
INL void lean_internal_panic_out_of_memory(void) { stop("no memory"); }
INL lean_object *lean_alloc_array(size_t size, size_t cap) { VBuf *b = vbuffer(cap); b->used = size; return O(arr(b->d, size, b)); }
INL void lean_array_set_core(lean_object *o, size_t i, lean_object *x) { A((V)o)->d[i] = (V)x; }
// What is outside, such as a secret connection: only where it is. Nobody counts who has it, so `calls.h` says when it ends.
typedef struct { void (*end)(void *); } lean_external_class;
INL lean_external_class *lean_register_external_class(void (*end)(void *), void (*each)(void *, lean_object *)) { (void)each; static lean_external_class all[8]; static int n; if (n == 8) stop("too many kinds"); all[n].end = end; return &all[n++]; }
INL lean_object *lean_alloc_external(lean_external_class *c, void *p) { (void)c; return O(box64((uint64_t)p)); }
INL void *lean_get_external_data(lean_object *o) { return (void *)unbox64((V)o); }
// A text has no zero byte at its end here.
FNU const char *lean_string_cstr(lean_object *s) { Buf *b = buffer(B(s)->size + 1); memcpy(b->d, B(s)->d, B(s)->size); b->d[B(s)->size] = 0; b->used = B(s)->size + 1; return (const char *)b->d; }
FNU lean_object *lean_mk_string(const char *s) { uint64_t n = strlen(s); Buf *b = buffer(n); memcpy(b->d, s, n); b->used = n; return O(view(b->d, n, b)); }
