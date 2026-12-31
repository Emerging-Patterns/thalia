// Which computation is in a step of which database. Everything here runs on the event loop.
//
// Trusted, of Bend's native runtime, which documents none of it: the third argument of an effect,
// IoWork* w, is the record of the computation that asks (io_step). It has one address for every
// effect of that computation, over its waits too, and no other computation that lives has it.
//
// The assert fails the build of a Bend that registers effects of another type. That the address
// still names the computation is no type, so held.bend's `named` asks at every `open`, which
// refuses when it doesn't.
_Static_assert(_Generic(&io_eff, void (*)(u32, Term (*)(Env, Term*, IoWork*)): 1, default: 0),
  "held.c needs effects as in bend 2.0.41");

typedef struct { IoWork* who; u32 db; } EzHeld;
static EzHeld* ez_held;
static u32     ez_held_len;
static u32     ez_held_cap;

static u32 ez_held_find(IoWork* who, u32 db) {
  u32 i = 0;
  while (i < ez_held_len && (ez_held[i].who != who || ez_held[i].db != db)) {
    i += 1;
  }
  return i;
}

#ifdef CID(enter)

// False: this computation is in a step of the database already.
Term ez_enter_run(Env e, Term* f, IoWork* w) {
  u32 db = (u32)f[0];
  if (ez_held_find(w, db) < ez_held_len) {
    return term_pak(CID(False), 0);
  }
  if (ez_held_len == ez_held_cap) {
    ez_held_cap = ez_held_cap == 0 ? 64 : ez_held_cap * 2;
    ez_held     = io_mem(realloc(ez_held, ez_held_cap * sizeof(EzHeld)));
  }
  ez_held[ez_held_len++] = (EzHeld){ w, db };
  return term_pak(CID(True), 0);
}

static void __attribute__((constructor)) ez_enter_use(void) {
  io_eff(CID(enter), ez_enter_run);
}

#endif

#ifdef CID(leave)

Term ez_leave_run(Env e, Term* f, IoWork* w) {
  u32 i = ez_held_find(w, (u32)f[0]);
  if (i < ez_held_len) {
    ez_held[i] = ez_held[--ez_held_len];
  }
  return term_pak(CID(Unit), 0);
}

static void __attribute__((constructor)) ez_leave_use(void) {
  io_eff(CID(leave), ez_leave_run);
}

#endif

#ifdef CID(tells)

// The native runtime is one that names computations.
Term ez_tells_run(Env e, Term* f, IoWork* w) {
  return term_pak(CID(True), 0);
}

static void __attribute__((constructor)) ez_tells_use(void) {
  io_eff(CID(tells), ez_tells_run);
}

#endif
