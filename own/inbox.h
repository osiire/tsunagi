// Inboxes. Included by `tasks.h`.
//
// A letter is one block of memory with all that is in it. Who receives it gets the block itself, and not a copy.
// An address is the place of the inbox and how often that place was used. So what is sent to an inbox that was closed does not get into the next one there.
typedef struct { _Alignas(64) int lock; uint32_t kind, most, count, next; uint64_t used; Block *first, *last; Task *waiter; } Box;
enum { BOXES = 1 << 22 };
static Box *boxes; static uint32_t topBox = 1, freeBox; static int boxesLock;
static void hasLetter(Task *t);   // it slept, and goes on
#define TO(i) ((uint64_t)boxes[i].used << 22 | (i))

FNU int openBox(uint32_t kind, uint32_t most) {
  lockAt(&boxesLock);
  if (!boxes) { void *p = mmap(0, BOXES * sizeof *boxes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (p == MAP_FAILED) stop("no memory"); TELL(boxes, p); }
  uint32_t i = freeBox; if (i) freeBox = boxes[i].next; else { if (topBox == BOXES) stop("too many inboxes"); i = topBox; TELL(topBox, i + 1); }
  unlockAt(&boxesLock);
  Box *b = &boxes[i]; lockAt(&b->lock); b->used++; b->kind = kind; b->most = most; unlockAt(&b->lock); return i;
}
FNU void dropLetter(Block *l) { if (l->live == 2) { H *h = (H *)l->d; shut(h->fd); } free(l); }
// What still lies there goes too, and what is open in it is closed.
FNU void closeBox(int i) {
  Box *b = &boxes[i]; lockAt(&b->lock); b->used++; Block *l = b->first; b->first = b->last = 0; TELL(b->count, 0); unlockAt(&b->lock);
  while (l) { Block *n = l->next; dropLetter(l); l = n; }
  lockAt(&boxesLock); b->next = freeBox; freeBox = i; unlockAt(&boxesLock);
}
// An odd count of uses: it is open. 0 ok, 1 full, 2 gone.
FNU int sendLetter(V to, uint32_t kind, V v, const H *h) {
  uint64_t a = U(FIELD(to, 1)), used = a >> 22; uint32_t i = a & (BOXES - 1); if (!(used & 1) || i >= LOOK(topBox)) return 2;
  Box *b = &LOOK(boxes)[i]; if (U(FIELD(to, 0)) != kind) stop("something was sent to an inbox of another kind");
  // First without the lock, so that nothing is copied for an inbox that is full.
  lockAt(&b->lock); int no = b->used != used ? 2 : b->count >= b->most; unlockAt(&b->lock); if (no) return no;
  size_t n = h ? sizeof *h + measure(h->rest) + measure(h->val) : measure(v);
  Block *l = malloc(sizeof *l + n); if (!l) stop("no memory"); COUNTED(blocks, 1); COUNTED(kept_bytes, n); l->next = 0; l->size = n; l->live = h ? 2 : 0; uint8_t *at = (uint8_t *)l->d;
  if (h) { H *o = (H *)at; *o = *h; at += sizeof *h; o->rest = moved(h->rest, &at); l->root = o->val = moved(h->val, &at); } else l->root = moved(v, &at);
  lockAt(&b->lock);
  if (b->used != used || b->count >= b->most) { no = b->used != used ? 2 : 1; unlockAt(&b->lock); free(l); return no; }
  if (b->last) b->last->next = l; else b->first = l; b->last = l; b->count++;
  Task *t = b->waiter; b->waiter = 0; if (t) t->listed = 0;
  unlockAt(&b->lock); if (t) hasLetter(t); return 0;
}
// Whether there was one. What is in it belongs to the task, until it waits without needing it any more.
FNU int takeLetter(Task *t, int i, V *v, H *h) {
  Box *b = &boxes[i]; lockAt(&b->lock); Block *l = b->first; if (!l) { unlockAt(&b->lock); return 0; }
  b->first = l->next; if (!b->first) b->last = 0; b->count--; unlockAt(&b->lock);
  if (h) *h = *(H *)l->d; else *v = l->root;
  if (l->size) { l->live = 0; l->next = t->own; t->own = l; } else free(l);
  return 1;
}
