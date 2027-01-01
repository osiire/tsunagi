#include "gz.c"
#include <time.h>
int main(int c, char **a) { static uint8_t d[1 << 20]; FILE *f = fopen(a[1], "rb"); size_t n = fread(d, 1, atoi(a[2]), f); int k = atoi(a[3]); stay(); leave(0); here.at = here.end = 0; more(&here, 8);
  struct timespec s, e; Bytes *r = 0; for (int i = -1; i < k; i++) { if (!i) clock_gettime(CLOCK_MONOTONIC, &s); again(); Bytes b = { TEXT, 0, n, d, 0 }; r = (Bytes *)f_Tsunagi_gzip_pack((V)&b); }
  clock_gettime(CLOCK_MONOTONIC, &e); fprintf(stderr, "C that copies: %zu bytes -> %lu, %.0f us, %lu places copied each time\n", n, r->size, ((e.tv_sec - s.tv_sec) * 1e9 + e.tv_nsec - s.tv_nsec) / 1e3 / k, copies / (k + 1)); fwrite(r->d, 1, r->size, stdout); }
