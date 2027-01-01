#include "gz.c"
int main(void) { static uint8_t d[1 << 24]; size_t n = fread(d, 1, sizeof d, stdin), i = 0; stay(); leave(0); here.at = here.end = 0; more(&here, 8);
  while (i < n) { uint32_t k; memcpy(&k, d + i, 4); i += 4; again(); uint8_t *own = malloc(k ? k : 1); memcpy(own, d + i, k); Bytes b = { TEXT, 0, k, own, 0 }; Bytes *r = (Bytes *)f_Tsunagi_gzip_pack((V)&b); uint32_t s = r->size; fwrite(&s, 4, 1, stdout); fwrite(r->d, 1, s, stdout); free(own); i += k; }
#ifdef CHECK
  fprintf(stderr, "%lu changes in place were looked after\n", deaths);
#endif
}
