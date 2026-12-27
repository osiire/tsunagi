// TLS by OpenSSL. It never sees a socket: it gets the bytes that came, and gives the bytes to send.
//
// Which OpenSSL: that of this computer, `libssl.so.4` or `libssl.so.3`, which is loaded when the program begins. So whoever keeps the computer
// up to date also mends the programs; they only have to be started again. If the program has `Tsunagi.TlsInside`, it is the one
// that comes with Lean: this file is compiled a second time, with INSIDE, and then is only a list of its functions.
#include <dlfcn.h>
#include <errno.h>
#include <lean/lean.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

typedef struct ssl_ctx_st SSL_CTX;
typedef struct ssl_st SSL;
typedef struct bio_st BIO;
typedef struct x509_st X509;
typedef struct ssl_method_st SSL_METHOD;
typedef struct bio_method_st BIO_METHOD;
typedef struct evp_pkey_st EVP_PKEY;
typedef struct x509_store_st X509_STORE;
typedef struct x509_store_ctx_st X509_STORE_CTX;
typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;
typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;
typedef struct stack_st OPENSSL_STACK;
typedef struct X509_crl_st X509_CRL;
typedef struct X509_extension_st X509_EXTENSION;
typedef struct asn1_string_st ASN1_STRING;
// What we use of it. There may be no headers, so it is declared here (OpenSSL 3 and 4).
#define ALL(F) \
  F(int, OPENSSL_init_ssl, (uint64_t, const OPENSSL_INIT_SETTINGS *)) \
  F(const SSL_METHOD *, TLS_client_method, (void)) \
  F(const SSL_METHOD *, TLS_server_method, (void)) \
  F(SSL_CTX *, SSL_CTX_new, (const SSL_METHOD *)) \
  F(void, SSL_CTX_free, (SSL_CTX *)) \
  F(long, SSL_CTX_ctrl, (SSL_CTX *, int, long, void *)) \
  F(uint64_t, SSL_CTX_set_options, (SSL_CTX *, uint64_t)) \
  F(void, SSL_CTX_set_verify, (SSL_CTX *, int, int (*)(int, X509_STORE_CTX *))) \
  F(X509_STORE *, SSL_CTX_get_cert_store, (const SSL_CTX *)) \
  F(int, X509_STORE_add_cert, (X509_STORE *, X509 *)) \
  F(int, SSL_CTX_set_num_tickets, (SSL_CTX *, size_t)) \
  F(int, SSL_CTX_use_certificate, (SSL_CTX *, X509 *)) \
  F(int, SSL_CTX_use_PrivateKey, (SSL_CTX *, EVP_PKEY *)) \
  F(int, SSL_CTX_check_private_key, (const SSL_CTX *)) \
  F(EVP_PKEY *, PEM_read_bio_PrivateKey, (BIO *, EVP_PKEY **, int (*)(char *, int, int, void *), void *)) \
  F(void, EVP_PKEY_free, (EVP_PKEY *)) \
  F(X509 *, PEM_read_bio_X509, (BIO *, X509 **, int (*)(char *, int, int, void *), void *)) \
  F(void, X509_free, (X509 *)) \
  F(SSL *, SSL_new, (SSL_CTX *)) \
  F(void, SSL_free, (SSL *)) \
  F(long, SSL_ctrl, (SSL *, int, long, void *)) \
  F(void, SSL_set_connect_state, (SSL *)) \
  F(void, SSL_set_accept_state, (SSL *)) \
  F(int, SSL_is_server, (const SSL *)) \
  F(void, SSL_set_hostflags, (SSL *, unsigned)) \
  F(int, SSL_set1_host, (SSL *, const char *)) \
  F(X509_VERIFY_PARAM *, SSL_get0_param, (SSL *)) \
  F(int, X509_VERIFY_PARAM_set1_ip_asc, (X509_VERIFY_PARAM *, const char *)) \
  F(void, SSL_set_bio, (SSL *, BIO *, BIO *)) \
  F(BIO *, SSL_get_rbio, (const SSL *)) \
  F(BIO *, SSL_get_wbio, (const SSL *)) \
  F(int, SSL_do_handshake, (SSL *)) \
  F(long, SSL_get_verify_result, (const SSL *)) \
  F(X509 *, SSL_get0_peer_certificate, (const SSL *)) \
  F(int, SSL_get_error, (const SSL *, int)) \
  F(int, SSL_read_ex, (SSL *, void *, size_t, size_t *)) \
  F(int, SSL_write_ex, (SSL *, const void *, size_t, size_t *)) \
  F(int, SSL_shutdown, (SSL *)) \
  F(int, SSL_pending, (const SSL *)) \
  F(BIO *, BIO_new, (const BIO_METHOD *)) \
  F(const BIO_METHOD *, BIO_s_mem, (void)) \
  F(BIO *, BIO_new_mem_buf, (const void *, int)) \
  F(int, BIO_free, (BIO *)) \
  F(int, BIO_read, (BIO *, void *, int)) \
  F(int, BIO_write, (BIO *, const void *, int)) \
  F(size_t, BIO_ctrl_pending, (BIO *)) \
  F(unsigned long, ERR_peek_error, (void)) \
  F(unsigned long, ERR_peek_last_error, (void)) \
  F(void, ERR_clear_error, (void)) \
  F(const char *, OpenSSL_version, (int)) \
  F(SSL_CTX *, SSL_get_SSL_CTX, (const SSL *)) \
  F(SSL_CTX *, SSL_set_SSL_CTX, (SSL *, SSL_CTX *)) \
  F(int, SSL_CTX_up_ref, (SSL_CTX *)) \
  F(long, SSL_CTX_callback_ctrl, (SSL_CTX *, int, void (*)(void))) \
  F(X509 *, SSL_CTX_get0_certificate, (const SSL_CTX *)) \
  F(const char *, SSL_get_servername, (const SSL *, int)) \
  F(int, SSL_set_ex_data, (SSL *, int, void *)) \
  F(void *, SSL_get_ex_data, (const SSL *, int)) \
  F(int, SSL_set_alpn_protos, (SSL *, const unsigned char *, unsigned)) \
  F(void, SSL_CTX_set_alpn_select_cb, (SSL_CTX *, int (*)(SSL *, const unsigned char **, unsigned char *, const unsigned char *, unsigned, void *), void *)) \
  F(void, SSL_get0_alpn_selected, (const SSL *, const unsigned char **, unsigned *)) \
  F(int, X509_check_host, (X509 *, const char *, size_t, unsigned, char **)) \
  F(OPENSSL_STACK *, SSL_get0_verified_chain, (const SSL *)) \
  F(OPENSSL_STACK *, OPENSSL_sk_new_null, (void)) \
  F(int, OPENSSL_sk_num, (const OPENSSL_STACK *)) \
  F(void *, OPENSSL_sk_value, (const OPENSSL_STACK *, int)) \
  F(int, OPENSSL_sk_push, (OPENSSL_STACK *, const void *)) \
  F(void, OPENSSL_sk_free, (OPENSSL_STACK *)) \
  F(int, X509_get_ext_by_NID, (const X509 *, int, int)) \
  F(X509_EXTENSION *, X509_get_ext, (const X509 *, int)) \
  F(ASN1_STRING *, X509_EXTENSION_get_data, (X509_EXTENSION *)) \
  F(const unsigned char *, ASN1_STRING_get0_data, (const ASN1_STRING *)) \
  F(int, ASN1_STRING_length, (const ASN1_STRING *)) \
  F(X509_CRL *, d2i_X509_CRL, (X509_CRL **, const unsigned char **, long)) \
  F(void, X509_CRL_free, (X509_CRL *)) \
  F(X509_STORE_CTX *, X509_STORE_CTX_new, (void)) \
  F(void, X509_STORE_CTX_free, (X509_STORE_CTX *)) \
  F(int, X509_STORE_CTX_init, (X509_STORE_CTX *, X509_STORE *, X509 *, OPENSSL_STACK *)) \
  F(void, X509_STORE_CTX_cleanup, (X509_STORE_CTX *)) \
  F(void, X509_STORE_CTX_set0_crls, (X509_STORE_CTX *, OPENSSL_STACK *)) \
  F(void, X509_STORE_CTX_set_flags, (X509_STORE_CTX *, unsigned long)) \
  F(int, X509_STORE_CTX_get_error, (const X509_STORE_CTX *)) \
  F(int, X509_verify_cert, (X509_STORE_CTX *))
struct openssl {
#define FIELD(result, name, takes) result(*name) takes;
  ALL(FIELD)
};
extern const struct openssl tsunagi_tls_own __attribute__((weak));

#ifdef INSIDE
#define DECLARE(result, name, takes) extern result name takes;
ALL(DECLARE)
#define ENTRY(result, name, takes) .name = name,
const struct openssl tsunagi_tls_own = {ALL(ENTRY)};
uint32_t tsunagi_tls_inside(uint32_t n) { return n; }
#else

static struct openssl lib;
static int found;
// Before anything else, since later the program may have given up the right to open files.
__attribute__((constructor)) static void find(void) {
  if (&tsunagi_tls_own) {
    lib = tsunagi_tls_own;
    found = 1;
    return;
  }
  // The numbers are versions of the interface. What we use of it is the same in both.
  void *l = dlopen("libssl.so.4", RTLD_NOW | RTLD_LOCAL);
  if (!l) l = dlopen("libssl.so.3", RTLD_NOW | RTLD_LOCAL);
  if (!l) return;
#define LOOK(result, name, takes) \
  if (!(*(void **)&lib.name = dlsym(l, #name))) return;
  ALL(LOOK)
  found = 1;
}
// Which one it is, or nothing if there is none. Who names this gets all of this file, see `sys.c`.
lean_obj_res tsunagi_tls_version(uint32_t n) { return lean_mk_string(found ? lib.OpenSSL_version(n) : ""); }

enum { WANT_READ = 2, CLOSED = 6, NO_CONFIG = 0x80, PEER = 1, NO_START_LINE = 108 };

static lean_obj_res wrap(unsigned tag, lean_obj_arg value) {
  lean_object *r = lean_alloc_ctor(tag, 1, 0);
  lean_ctor_set(r, 0, value);
  return r;
}
static lean_obj_res fail(uint32_t e) {
  lib.ERR_clear_error();
  return wrap(0, lean_box_uint32(e));
}
// See `Reason.of`: what is wrong with the certificate, or what OpenSSL says, which can be an alert of the other side.
static lean_obj_res bad(SSL *s) {
  long v = lib.SSL_get_verify_result(s);
  return fail(v ? 0x10000 + (v & 0xffff) : 0x20000 + (lib.ERR_peek_error() & 0xffff));
}

// The certificates of a server, each with its key. It goes when nobody uses it: a session may need it after the program has another one.
struct own {
  int uses, count;
  SSL_CTX *each[];
};
static void drop(struct own *w) {
  if (!w || __atomic_sub_fetch(&w->uses, 1, __ATOMIC_ACQ_REL)) return;
  for (int i = 0; i < w->count; i++) lib.SSL_CTX_free(w->each[i]);
  free(w);
}
// What a session of a server has besides: whose it is, and which protocols it speaks, the best first, each with its length before it.
struct side {
  struct own *own;
  size_t size;
  unsigned char speaks[256];
};
static lean_external_class *trusts, *owns, *sessions;
static void end_trust(void *p) { lib.SSL_CTX_free(p); }
static void end_own(void *p) { drop(p); }
static void end_session(void *p) {
  struct side *w = lib.SSL_get_ex_data(p, 0);
  lib.SSL_free(p);
  if (w) drop(w->own);
  free(w);
}
static void nothing(void *p, b_lean_obj_arg f) { (void)p, (void)f; }
static SSL *session(b_lean_obj_arg o) { return lean_get_external_data(o); }

static int no_password(char *to, int size, int writing, void *p) {
  // Without this, OpenSSL would ask on the terminal.
  (void)to, (void)size, (void)writing, (void)p;
  return -1;
}

static void classes(void) {
  trusts = lean_register_external_class(end_trust, nothing);
  owns = lean_register_external_class(end_own, nothing);
  sessions = lean_register_external_class(end_session, nothing);
}
static SSL_CTX *begin(const SSL_METHOD *method) {
  static pthread_once_t once = PTHREAD_ONCE_INIT;
  pthread_once(&once, classes); // two threads can come at the same time
  lib.ERR_clear_error();
  SSL_CTX *c = lib.SSL_CTX_new(method);
  if (c && !lib.SSL_CTX_ctrl(c, 123 /* the lowest version: */, 0x0303 /* TLS 1.2 */, NULL)) {
    lib.SSL_CTX_free(c);
    return NULL;
  }
  if (c) lib.SSL_CTX_set_options(c, 1ull << 30 /* no renegotiation */ | 1ull << 17 /* no compression */);
  return c;
}
// Gives all certificates in a PEM text to `add`, and says how many. One that cannot be read spoils it all, and then it is 0:
// this is not what somebody wanted.
static int each(b_lean_obj_arg pem, int (*add)(SSL_CTX *, X509 *, int), SSL_CTX *c) {
  if (lean_sarray_size(pem) > 1 << 26) return 0;
  BIO *b = lib.BIO_new_mem_buf(lean_sarray_cptr(pem), lean_sarray_size(pem));
  if (!b) return 0;
  int count = 0, ok = 1;
  X509 *x;
  while (ok && (x = lib.PEM_read_bio_X509(b, NULL, no_password, NULL))) {
    ok = add(c, x, count++);
    lib.X509_free(x);
  }
  ok = ok && (lib.ERR_peek_last_error() & 0x7fffff) == NO_START_LINE;
  lib.BIO_free(b);
  lib.ERR_clear_error();
  return ok ? count : 0;
}
static int add_trust(SSL_CTX *c, X509 *x, int i) {
  (void)i;
  return lib.X509_STORE_add_cert(lib.SSL_CTX_get_cert_store(c), x);
}
static int add_own(SSL_CTX *c, X509 *x, int i) {
  return i == 0 ? lib.SSL_CTX_use_certificate(c, x) : lib.SSL_CTX_ctrl(c, 89 /* one more to show */, 1, x) != 0;
}

lean_obj_res tsunagi_tls_trust(b_lean_obj_arg pem) {
  // No file may change what is safe: openssl.cnf is not read.
  if (!found) return wrap(0, lean_box_uint32(ENOSYS));
  if (!lib.OPENSSL_init_ssl(NO_CONFIG, NULL)) return fail(ENOMEM);
  SSL_CTX *c = begin(lib.TLS_client_method());
  if (!c) return fail(ENOMEM);
  lib.SSL_CTX_set_verify(c, PEER, NULL);
  if (each(pem, add_trust, c)) return wrap(1, lean_alloc_external(trusts, c));
  lib.SSL_CTX_free(c);
  return fail(EINVAL);
}

// The client has said which name it wants. Is there a certificate for it, that one is shown, and else the first.
static int choose(SSL *s, int *alert, void *p) {
  (void)alert, (void)p;
  struct side *side = lib.SSL_get_ex_data(s, 0);
  struct own *w = side ? side->own : NULL;
  const char *name = lib.SSL_get_servername(s, 0);
  if (!w || w->count < 2 || !name) return 3 /* nothing to say about it */;
  for (int i = 0; i < w->count; i++)
    if (lib.X509_check_host(lib.SSL_CTX_get0_certificate(w->each[i]), name, 0, 4 | 0x20 /* as in `begin` */, NULL) == 1) {
      if (i && !lib.SSL_set_SSL_CTX(s, w->each[i])) return 2 /* an alert */;
      return 0;
    }
  return 3;
}

// The client has said which protocols it speaks. The first of ours that is among them counts.
static int pick(SSL *s, const unsigned char **out, unsigned char *size, const unsigned char *in, unsigned n, void *p) {
  (void)p;
  struct side *w = lib.SSL_get_ex_data(s, 0);
  if (!w || !w->size) return 3 /* nothing to say about it */;
  for (size_t i = 0; i < w->size; i += 1 + w->speaks[i])
    for (unsigned j = 0; j < n; j += 1 + in[j])
      if (in[j] == w->speaks[i] && j + 1 + in[j] <= n && !memcmp(in + j + 1, w->speaks + i + 1, in[j])) {
        *out = in + j + 1;
        *size = in[j];
        return 0;
      }
  return 2 /* an alert */;
}

// The key must belong to the first certificate. It must not have a password.
lean_obj_res tsunagi_tls_identity(b_lean_obj_arg certificates, b_lean_obj_arg key) {
  if (!found) return wrap(0, lean_box_uint32(ENOSYS));
  if (!lib.OPENSSL_init_ssl(NO_CONFIG, NULL)) return fail(ENOMEM);
  if (lean_sarray_size(key) > 1 << 20) return fail(EINVAL);
  SSL_CTX *c = begin(lib.TLS_server_method());
  BIO *b = lib.BIO_new_mem_buf(lean_sarray_cptr(key), lean_sarray_size(key));
  if (!c || !b) {
    lib.SSL_CTX_free(c);
    lib.BIO_free(b);
    return fail(ENOMEM);
  }
  // Every connection agrees anew: nothing is kept of the old ones, here or at the other side.
  lib.SSL_CTX_set_options(c, 1ull << 14 /* no tickets */);
  lib.SSL_CTX_ctrl(c, 44 /* what is kept: */, 0, NULL);
  lib.SSL_CTX_set_num_tickets(c, 0);
  EVP_PKEY *k = lib.PEM_read_bio_PrivateKey(b, NULL, no_password, NULL);
  lib.BIO_free(b);
  int ok = k && each(certificates, add_own, c) && lib.SSL_CTX_use_PrivateKey(c, k) && lib.SSL_CTX_check_private_key(c);
  lib.EVP_PKEY_free(k);
  lib.ERR_clear_error();
  ok = ok && lib.SSL_CTX_callback_ctrl(c, 53 /* when the name is known: */, (void (*)(void))choose);
  if (ok) lib.SSL_CTX_set_alpn_select_cb(c, pick, NULL);
  struct own *w = ok ? malloc(sizeof *w + sizeof c) : NULL;
  if (!w) {
    lib.SSL_CTX_free(c);
    return fail(ok ? ENOMEM : EINVAL);
  }
  *w = (struct own){1, 1};
  w->each[0] = c;
  return wrap(1, lean_alloc_external(owns, w));
}
// All of both. For a name that both have, the first counts.
lean_obj_res tsunagi_tls_join(b_lean_obj_arg first, b_lean_obj_arg second) {
  struct own *a = lean_get_external_data(first), *b = lean_get_external_data(second);
  int n = a->count + b->count;
  if (n > 1000) return fail(EINVAL);
  struct own *w = malloc(sizeof *w + n * sizeof *w->each);
  if (!w) return fail(ENOMEM);
  *w = (struct own){1, n};
  for (int i = 0; i < n; i++) lib.SSL_CTX_up_ref(w->each[i] = i < a->count ? a->each[i] : b->each[i - a->count]);
  return wrap(1, lean_alloc_external(owns, w));
}

// One end of a connection, with places for what came and what is to be sent.
static SSL *end_of(SSL_CTX *with) {
  SSL *s = lib.SSL_new(with);
  if (!s) return NULL;
  BIO *in = lib.BIO_new(lib.BIO_s_mem()), *out = lib.BIO_new(lib.BIO_s_mem());
  if (!in || !out) {
    lib.BIO_free(in);
    lib.BIO_free(out);
    lib.SSL_free(s);
    return NULL;
  }
  lib.SSL_set_bio(s, in, out);
  return s;
}
// The name is checked before by `isHost`. An empty one would mean: any.
lean_obj_res tsunagi_tls_begin(b_lean_obj_arg trust, b_lean_obj_arg host) {
  const char *name = lean_string_cstr(host);
  if (!*name) return fail(EINVAL);
  SSL *s = end_of(lean_get_external_data(trust));
  if (!s) return fail(ENOMEM);
  lib.SSL_set_connect_state(s);
  lib.SSL_set_hostflags(s, 4 /* no `w*.example.com` */ | 0x20 /* the name counts only where it belongs */);
  // An address, or a name. Only a name is told to the other side.
  if (!lib.X509_VERIFY_PARAM_set1_ip_asc(lib.SSL_get0_param(s), name) &&
      !(lib.SSL_set1_host(s, name) && lib.SSL_ctrl(s, 55 /* the name for the server */, 0, (void *)name))) {
    lib.SSL_free(s);
    return fail(EINVAL);
  }
  lib.ERR_clear_error();
  return wrap(1, lean_alloc_external(sessions, s));
}
lean_obj_res tsunagi_tls_greet(b_lean_obj_arg identity) {
  struct own *w = lean_get_external_data(identity);
  SSL *s = end_of(w->each[0]);
  struct side *side = calloc(1, sizeof *side);
  if (!s || !side || !lib.SSL_set_ex_data(s, 0, side)) {
    free(side);
    lib.SSL_free(s);
    return fail(ENOMEM);
  }
  __atomic_add_fetch(&w->uses, 1, __ATOMIC_RELAXED);
  side->own = w;
  lib.SSL_set_accept_state(s);
  lib.ERR_clear_error();
  return wrap(1, lean_alloc_external(sessions, s));
}
// Which protocols we speak over it, before the first step: ALPN. `names` are the names, each with its length before it.
lean_obj_res tsunagi_tls_offer(b_lean_obj_arg o, b_lean_obj_arg names) {
  SSL *s = session(o);
  struct side *w = lib.SSL_get_ex_data(s, 0);
  const unsigned char *p = lean_sarray_cptr(names);
  size_t n = lean_sarray_size(names), i = 0;
  while (i < n && p[i]) i += 1 + p[i];
  if (!n || n > sizeof w->speaks || i != n) return fail(EINVAL);
  if (w) {
    memcpy(w->speaks, p, n);
    w->size = n;
  } else if (lib.SSL_set_alpn_protos(s, p, n)) return fail(ENOMEM);
  return wrap(1, lean_box_uint32(0));
}
// On which one both have agreed, or nothing.
lean_obj_res tsunagi_tls_agreed(b_lean_obj_arg o) {
  const unsigned char *p = NULL;
  unsigned n = 0;
  lib.SSL_get0_alpn_selected(session(o), &p, &n);
  lean_object *a = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(a), p, n);
  return wrap(1, a);
}

// 1: all from now on is secret, and if we have called, the other side is who it should be. 0: we need more from it.
lean_obj_res tsunagi_tls_shake(b_lean_obj_arg o) {
  SSL *s = session(o);
  lib.ERR_clear_error();
  int r = lib.SSL_do_handshake(s);
  if (r == 1 && !lib.SSL_is_server(s) && (lib.SSL_get_verify_result(s) || !lib.SSL_get0_peer_certificate(s))) return bad(s);
  if (r == 1) return wrap(1, lean_box_uint32(1));
  return lib.SSL_get_error(s, r) == WANT_READ ? wrap(1, lean_box_uint32(0)) : bad(s);
}
lean_obj_res tsunagi_tls_give(b_lean_obj_arg o, b_lean_obj_arg bytes) {
  size_t n = lean_sarray_size(bytes);
  if (n > 1 << 30 || (n && lib.BIO_write(lib.SSL_get_rbio(session(o)), lean_sarray_cptr(bytes), n) != (int)n)) return fail(ENOMEM);
  return wrap(1, lean_box_uint32(n));
}
lean_obj_res tsunagi_tls_take(b_lean_obj_arg o) {
  BIO *b = lib.SSL_get_wbio(session(o));
  size_t n = lib.BIO_ctrl_pending(b);
  if (n > INT32_MAX) return fail(ENOMEM);
  lean_object *a = lean_alloc_sarray(1, 0, n);
  int got = n ? lib.BIO_read(b, lean_sarray_cptr(a), n) : 0;
  lean_sarray_set_size(a, got < 0 ? 0 : got);
  return wrap(1, a);
}
// All that can be read from what was given, or nothing (none) if the other side has properly ended.
lean_obj_res tsunagi_tls_read(b_lean_obj_arg o) {
  SSL *s = session(o);
  // What was given is longer than what is in it.
  size_t room = lib.BIO_ctrl_pending(lib.SSL_get_rbio(s)) + lib.SSL_pending(s) + 1, size = 0, got = 0;
  lean_object *a = lean_alloc_sarray(1, 0, room);
  lib.ERR_clear_error();
  while (size < room && lib.SSL_read_ex(s, lean_sarray_cptr(a) + size, room - size, &got)) size += got;
  lean_sarray_set_size(a, size);
  if (!size) {
    int e = lib.SSL_get_error(s, 0);
    if (e != WANT_READ) {
      lean_dec_ref(a);
      return e == CLOSED ? wrap(1, lean_box(0)) : bad(s);
    }
  }
  lib.ERR_clear_error();
  return wrap(1, wrap(1, a));
}
lean_obj_res tsunagi_tls_write(b_lean_obj_arg o, b_lean_obj_arg bytes) {
  SSL *s = session(o);
  size_t n = lean_sarray_size(bytes), done = 0, part = 0;
  lib.ERR_clear_error();
  while (done < n) {
    if (!lib.SSL_write_ex(s, lean_sarray_cptr(bytes) + done, n - done, &part)) return bad(s);
    done += part;
  }
  return wrap(1, lean_box_uint32(n));
}
lean_obj_res tsunagi_tls_end(b_lean_obj_arg o) {
  lib.ERR_clear_error();
  return lib.SSL_shutdown(session(o)) < 0 ? bad(session(o)) : wrap(1, lean_box_uint32(0));
}

// Whether somebody has called a certificate back. Who gives certificates out keeps lists of those (CRL), and each certificate says where its
// list is. We only say where, and look into what was fetched. The last of the chain is whom we trust: about that one nobody else can speak.
static ASN1_STRING *place(X509 *x) {
  int i = lib.X509_get_ext_by_NID(x, 103 /* where the lists are */, -1);
  return i < 0 ? NULL : lib.X509_EXTENSION_get_data(lib.X509_get_ext(x, i));
}
// What the certificates say about it, one after the other, in DER.
lean_obj_res tsunagi_tls_lists(b_lean_obj_arg o) {
  OPENSSL_STACK *chain = lib.SSL_get0_verified_chain(session(o));
  size_t size = 0;
  for (int round = 0;; round++) {
    lean_object *a = round ? lean_alloc_sarray(1, size, size) : NULL;
    size_t at = 0;
    for (int i = 0; i < lib.OPENSSL_sk_num(chain) - 1; i++) {
      ASN1_STRING *p = place(lib.OPENSSL_sk_value(chain, i));
      size_t n = p ? lib.ASN1_STRING_length(p) : 0;
      if (a && n) memcpy(lean_sarray_cptr(a) + at, lib.ASN1_STRING_get0_data(p), n);
      at += n;
    }
    if (a) return wrap(1, a);
    size = at;
  }
}
// `bytes` is lists in DER, one after the other. 0: no certificate that names a list is on it. Else X509_V_ERR: 23 is called back, and all
// others mean that we do not know. OpenSSL looks who has signed the list, whether it is too old, and whether it speaks of this certificate.
lean_obj_res tsunagi_tls_revoked(b_lean_obj_arg o, b_lean_obj_arg bytes) {
  SSL *s = session(o);
  OPENSSL_STACK *chain = lib.SSL_get0_verified_chain(s), *lists = lib.OPENSSL_sk_new_null();
  X509_STORE_CTX *c = lib.X509_STORE_CTX_new();
  const unsigned char *p = lean_sarray_cptr(bytes), *end = p + lean_sarray_size(bytes);
  int answer = 0, ok = lists && c && chain;
  lib.ERR_clear_error();
  while (ok && p < end) {
    X509_CRL *l = lib.d2i_X509_CRL(NULL, &p, end - p);
    if (!l) break;
    if (!lib.OPENSSL_sk_push(lists, l)) lib.X509_CRL_free(l), ok = 0;
  }
  for (int i = 0; ok && answer != 23 && i < lib.OPENSSL_sk_num(chain) - 1; i++) {
    X509 *x = lib.OPENSSL_sk_value(chain, i);
    if (!place(x)) continue;
    if (!lib.X509_STORE_CTX_init(c, lib.SSL_CTX_get_cert_store(lib.SSL_get_SSL_CTX(s)), x, chain)) ok = 0;
    if (ok) {
      lib.X509_STORE_CTX_set0_crls(c, lists);
      lib.X509_STORE_CTX_set_flags(c, 4 /* look into the lists */);
      if (lib.X509_verify_cert(c) != 1) {
        int e = lib.X509_STORE_CTX_get_error(c);
        if (!answer || e == 23) answer = e ? e : 1;
      }
    }
    lib.X509_STORE_CTX_cleanup(c);
  }
  lib.X509_STORE_CTX_free(c);
  for (int i = 0; lists && i < lib.OPENSSL_sk_num(lists); i++) lib.X509_CRL_free(lib.OPENSSL_sk_value(lists, i));
  lib.OPENSSL_sk_free(lists);
  lib.ERR_clear_error();
  return ok ? wrap(1, lean_box_uint32(answer)) : fail(ENOMEM);
}
#endif
