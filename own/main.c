#include "one.c"
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
int main(int c, char **v) {
  FILE *f = fopen(v[1], "rb"); fseek(f, 0, 2); long n = ftell(f); rewind(f); uint8_t *all = malloc(n); if (fread(all, 1, n, f) != (size_t)n) return 1;
  if (c > 2) { FILE *o = fopen(v[2], "wb");
    for (long i = 0; i < n;) { uint32_t k; memcpy(&k, all + i, 4); again(); Bytes b = { TEXT, 0, k, all + i + 4, 0 }; Bytes *r = (Bytes *)f_Own_one((V)&b, N(1798000000 + i)); uint32_t s = r->size; fwrite(&s, 4, 1, o); fwrite(r->d, 1, s, o); i += 4 + k; } fclose(o); return 0; }
  static const char *what[] = { "load", "browser" }; long i = 0;
  for (int w = 0; w < 2; w++) { uint32_t k; memcpy(&k, all + i, 4); Bytes b = { TEXT, 0, k, all + i + 4, 0 }; uint64_t s = 0; double best = 1e18;
    for (int r = 0; r < 7; r++) { double a = now(); for (int j = 0; j < 200000; j++) { again(); s += ((Bytes *)f_Own_one((V)&b, N(1798000000 + j)))->size; } a = (now() - a) / 200000; if (a < best) best = a; }
    printf("%s: %.0f ns, region %ld bytes, chunks %lu (%lu)\n", what[w], best, (long)(here.at - here.first->d), chunks, s % 10); i += 4 + k; }
}
