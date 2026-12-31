// SQLite
// ======
// libsqlite3 loaded with dlopen. Databases and statements cross as ids. They go round: an id is given
// out again only after all the others, and never while it is in use.
// Every failure is a SQLite result code with a message, as sqlite/effs/sqlite.js answers.
//
// Changed from bend-kit-sqlite 0.1.1.0 (see CHANGES.md): a step that is likely to take long runs
// on a helper thread of Bend's runtime, so the program's other work goes on meanwhile. What that
// rests on is at stmt.step below.

#ifndef EZSQLITE_EFFS
#define EZSQLITE_EFFS

// A program may import bend-kit-sqlite too, and both files are then in one C file: every name here
// is made this copy's own, and given back at the end.
#define SqliteDb           ez_SqliteDb
#define SqliteSt           ez_SqliteSt
#define SqliteSlot         ez_SqliteSlot
#define SqliteReg          ez_SqliteReg
#define SqliteTime         ez_SqliteTime
#define sqlite_lib         ez_sqlite_lib
#define sqlite_load        ez_sqlite_load
#define sqlite_dbs         ez_sqlite_dbs
#define sqlite_sts         ez_sqlite_sts
#define sqlite_hash        ez_sqlite_hash
#define sqlite_rehash      ez_sqlite_rehash
#define sqlite_put         ez_sqlite_put
#define sqlite_get         ez_sqlite_get
#define sqlite_taken       ez_sqlite_taken
#define sqlite_set         ez_sqlite_set
#define sqlite_del         ez_sqlite_del
#define sqlite_unit        ez_sqlite_unit
#define sqlite_bad         ez_sqlite_bad
#define sqlite_nul         ez_sqlite_nul
#define sqlite_range       ez_sqlite_range
#define sqlite_err         ez_sqlite_err
#define sqlite_bound       ez_sqlite_bound
#define sqlite_bind_at     ez_sqlite_bind_at
#define sqlite_column_at   ez_sqlite_column_at
#define sqlite_column_of   ez_sqlite_column_of
#define sqlite_times       ez_sqlite_times
#define sqlite_time        ez_sqlite_time
#define sqlite_timed       ez_sqlite_timed
#define sqlite_now         ez_sqlite_now
#define sqlite_stepped     ez_sqlite_stepped
#define sqlite_step_call   ez_sqlite_step_call
#define sqlite_step_pack   ez_sqlite_step_pack
#define db_open_run        ez_db_open_run
#define db_open_use        ez_db_open_use
#define db_close_run       ez_db_close_run
#define db_close_use       ez_db_close_use
#define stmt_prepare_run   ez_stmt_prepare_run
#define stmt_prepare_use   ez_stmt_prepare_use
#define sqlite_take        ez_sqlite_take
#define sqlite_prepared    ez_sqlite_prepared
#define stmt_prepare_kept_run ez_stmt_prepare_kept_run
#define stmt_prepare_kept_use ez_stmt_prepare_kept_use
#define stmt_finalize_run  ez_stmt_finalize_run
#define stmt_finalize_use  ez_stmt_finalize_use
#define stmt_bind_text_run ez_stmt_bind_text_run
#define stmt_bind_text_use ez_stmt_bind_text_use
#define stmt_bind_int_run  ez_stmt_bind_int_run
#define stmt_bind_int_use  ez_stmt_bind_int_use
#define stmt_bind_null_run ez_stmt_bind_null_run
#define stmt_bind_null_use ez_stmt_bind_null_use
#define stmt_bind_blob_run ez_stmt_bind_blob_run
#define stmt_bind_blob_use ez_stmt_bind_blob_use
#define stmt_step_run      ez_stmt_step_run
#define stmt_step_use      ez_stmt_step_use
#define stmt_reset_run     ez_stmt_reset_run
#define stmt_reset_use     ez_stmt_reset_use
#define stmt_column_kind_run ez_stmt_column_kind_run
#define stmt_column_kind_use ez_stmt_column_kind_use
#define stmt_column_text_run ez_stmt_column_text_run
#define stmt_column_text_use ez_stmt_column_text_use
#define stmt_column_int_run ez_stmt_column_int_run
#define stmt_column_int_use ez_stmt_column_int_use
#define stmt_column_blob_run ez_stmt_column_blob_run
#define stmt_column_blob_use ez_stmt_column_blob_use
#define EzIo               ez_EzIo
#define db_wal_size_run    ez_db_wal_size_run
#define db_wal_size_use    ez_db_wal_size_use

#if defined(CID(db.open)) || defined(CID(db.close)) || defined(CID(stmt.prepare)) || defined(CID(stmt.finalize)) \
  || defined(CID(stmt.bind.text)) || defined(CID(stmt.bind.int)) || defined(CID(stmt.bind.null))                 \
  || defined(CID(stmt.bind.blob)) || defined(CID(stmt.step)) || defined(CID(stmt.reset))                          \
  || defined(CID(stmt.column.kind)) || defined(CID(stmt.column.text)) || defined(CID(stmt.column.int))            \
  || defined(CID(stmt.column.blob)) || defined(CID(stmt.prepare.kept)) || defined(CID(db.wal.size))
#include <dlfcn.h>
#include <time.h>

// SQLite result codes this file answers with itself.
#define SQLITE_BUSY     5
#define SQLITE_NOMEM    7
#define SQLITE_CANTOPEN 14
#define SQLITE_MISMATCH 20
#define SQLITE_MISUSE   21
#define SQLITE_RANGE    25
#define SQLITE_ROW      100
#define SQLITE_DONE     101

static struct {
  int         state;
  int         (*open)(const char*, void**, int, const char*);
  int         (*close)(void*);
  const char* (*errmsg)(void*);
  const char* (*errstr)(int);
  int         (*prepare)(void*, const char*, int, void**, const char**);
  int         (*finalize)(void*);
  int         (*reset)(void*);
  int         (*step)(void*);
  int         (*bind_text)(void*, int, const char*, uint64_t, void (*)(void*), unsigned char);
  int         (*bind_int)(void*, int, int64_t);
  int         (*bind_null)(void*, int);
  int         (*bind_blob)(void*, int, const void*, uint64_t, void (*)(void*));
  int         (*bind_count)(void*);
  int         (*clear_bindings)(void*);
  int         (*column_count)(void*);
  int         (*column_type)(void*, int);
  const void* (*column_text)(void*, int);
  const void* (*column_blob)(void*, int);
  int         (*column_bytes)(void*, int);
  int64_t     (*column_int)(void*, int);
  void*       (*db_mutex)(void*);
  void        (*mutex_enter)(void*);
  void        (*mutex_leave)(void*);
  int         (*file_control)(void*, const char*, int, void*);
} sqlite_lib;

static bool sqlite_load(void) {
  if (sqlite_lib.state != 0) {
    return sqlite_lib.state > 0;
  }
  sqlite_lib.state  = -1;
  const char* paths[] = { "/usr/lib/libsqlite3.dylib", "/opt/homebrew/opt/sqlite/lib/libsqlite3.dylib",
    "libsqlite3.dylib", "libsqlite3.so.0" };
  const char* over = getenv("BEND_LIBSQLITE");
  void*       h    = over != NULL ? dlopen(over, RTLD_NOW | RTLD_LOCAL) : NULL;
  for (u64 i = 0; h == NULL && i < sizeof(paths) / sizeof(paths[0]); i += 1) {
    h = dlopen(paths[i], RTLD_NOW | RTLD_LOCAL);
  }
  if (h == NULL) {
    return false;
  }
  sqlite_lib.open         = dlsym(h, "sqlite3_open_v2");
  sqlite_lib.close        = dlsym(h, "sqlite3_close");
  sqlite_lib.errmsg       = dlsym(h, "sqlite3_errmsg");
  sqlite_lib.errstr       = dlsym(h, "sqlite3_errstr");
  sqlite_lib.prepare      = dlsym(h, "sqlite3_prepare_v2");
  sqlite_lib.finalize     = dlsym(h, "sqlite3_finalize");
  sqlite_lib.reset        = dlsym(h, "sqlite3_reset");
  sqlite_lib.step         = dlsym(h, "sqlite3_step");
  sqlite_lib.bind_text    = dlsym(h, "sqlite3_bind_text64");
  sqlite_lib.bind_int     = dlsym(h, "sqlite3_bind_int64");
  sqlite_lib.bind_null    = dlsym(h, "sqlite3_bind_null");
  sqlite_lib.bind_blob    = dlsym(h, "sqlite3_bind_blob64");
  sqlite_lib.bind_count   = dlsym(h, "sqlite3_bind_parameter_count");
  sqlite_lib.clear_bindings = dlsym(h, "sqlite3_clear_bindings");
  sqlite_lib.column_count = dlsym(h, "sqlite3_column_count");
  sqlite_lib.column_type  = dlsym(h, "sqlite3_column_type");
  sqlite_lib.column_text  = dlsym(h, "sqlite3_column_text");
  sqlite_lib.column_blob  = dlsym(h, "sqlite3_column_blob");
  sqlite_lib.column_bytes = dlsym(h, "sqlite3_column_bytes");
  sqlite_lib.column_int   = dlsym(h, "sqlite3_column_int64");
  sqlite_lib.db_mutex     = dlsym(h, "sqlite3_db_mutex");
  sqlite_lib.mutex_enter  = dlsym(h, "sqlite3_mutex_enter");
  sqlite_lib.mutex_leave  = dlsym(h, "sqlite3_mutex_leave");
  sqlite_lib.file_control = dlsym(h, "sqlite3_file_control");
  bool ok = sqlite_lib.open && sqlite_lib.close && sqlite_lib.errmsg && sqlite_lib.errstr && sqlite_lib.prepare
    && sqlite_lib.finalize && sqlite_lib.reset && sqlite_lib.step && sqlite_lib.bind_text && sqlite_lib.bind_int
    && sqlite_lib.bind_null && sqlite_lib.bind_blob && sqlite_lib.bind_count && sqlite_lib.column_count
    && sqlite_lib.column_type && sqlite_lib.column_text && sqlite_lib.column_blob && sqlite_lib.column_bytes
    && sqlite_lib.column_int && sqlite_lib.db_mutex && sqlite_lib.mutex_enter && sqlite_lib.mutex_leave
    && sqlite_lib.clear_bindings && sqlite_lib.file_control;
  sqlite_lib.state = ok ? 1 : -1;
  return ok;
}

// SQLITE_TRANSIENT: SQLite copies the bound bytes before the call returns.
#define SQLITE_COPY ((void (*)(void*))(intptr_t)-1)

// How many statements a connection keeps for stmt.prepare.kept.
#ifndef SQLITE_KEPT
#define SQLITE_KEPT 64
#endif

struct SqliteSt;
typedef struct { void* db; u32 live; u32 nkept; struct SqliteSt* kept[SQLITE_KEPT]; } SqliteDb;
// key names the SQL text; stepped: a step ran since prepare or reset. A kept statement has its sql and
// keeps its id; while idle it is hidden and does not count as open.
typedef struct SqliteSt { void* st; SqliteDb* db; bool row; u64 key; bool stepped; char* sql; u32 id; bool idle; } SqliteSt;

// Open-addressing hash table keyed by u32 id, handed out in turn from first to last (id 0 is empty).
// Backward-shift deletion avoids tombstones; capacity scales with live handles (floor 64).
typedef struct { u32 id; void* ptr; } SqliteSlot;
typedef struct { SqliteSlot* at; u32 next; u32 len; u32 cap; u32 first; u32 last; } SqliteReg;
// Database ids start apart from bend-kit-sqlite's, so that an id of one is "bad handle" to the other.
// { at, next, len, cap, first, last }; tests/wrap.sh starts them elsewhere.
#ifndef EZSQLITE_DB_IDS
#define EZSQLITE_DB_IDS { NULL, 0x80000000u, 0, 0, 0x80000000u, UINT32_MAX }
#endif
#ifndef EZSQLITE_STMT_IDS
#define EZSQLITE_STMT_IDS { NULL, 1, 0, 0, 1, UINT32_MAX }
#endif
static SqliteReg sqlite_dbs = EZSQLITE_DB_IDS;
static SqliteReg sqlite_sts = EZSQLITE_STMT_IDS;

static u32 sqlite_hash(u32 id, u32 mask) {
  return (id * 2654435761u) & mask;
}

static void sqlite_rehash(SqliteReg* r, u32 cap) {
  SqliteSlot* old     = r->at;
  u32         old_cap = r->cap;
  SqliteSlot* nw      = io_mem(calloc(cap, sizeof(SqliteSlot)));
  u32         mask    = cap - 1;
  for (u32 i = 0; i < old_cap; i += 1) {
    if (old[i].id != 0) {
      u32 j = sqlite_hash(old[i].id, mask);
      while (nw[j].id != 0) {
        j = (j + 1) & mask;
      }
      nw[j] = old[i];
    }
  }
  free(old);
  r->at  = nw;
  r->cap = cap;
}

// Whether id is in use; also one that is hidden (sqlite_set).
static bool sqlite_taken(SqliteReg* r, u32 id) {
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != 0 && r->at[i].id != id) {
    i = (i + 1) & mask;
  }
  return r->at[i].id == id;
}

// The next id in turn that is not in use; 0 when all are.
static u32 sqlite_put(SqliteReg* r, void* p) {
  if (r->len > r->last - r->first) {
    return 0;
  }
  if (r->cap == 0 || (r->len + 1) * 2 > r->cap) {
    u32 ncap = r->cap == 0 ? 64 : r->cap * 2;
    sqlite_rehash(r, ncap);
  }
  u32 id = r->next;
  while (id < r->first || id > r->last || sqlite_taken(r, id)) {
    id = id < r->first || id >= r->last ? r->first : id + 1;
  }
  r->next  = id + 1;  // 0 after UINT32_MAX, which is below first
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != 0) {
    i = (i + 1) & mask;
  }
  r->at[i] = (SqliteSlot){ id, p };
  r->len  += 1;
  return id;
}

static void* sqlite_get(SqliteReg* r, u32 id) {
  if (id == 0 || r->cap == 0) {
    return NULL;
  }
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != 0) {
    if (r->at[i].id == id) {
      return r->at[i].ptr;
    }
    i = (i + 1) & mask;
  }
  return NULL;
}

// Puts p where id is. NULL hides it: every effect then answers "bad handle" for it.
static void sqlite_set(SqliteReg* r, u32 id, void* p) {
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != id) {
    i = (i + 1) & mask;
  }
  r->at[i].ptr = p;
}

static void sqlite_del(SqliteReg* r, u32 id) {
  if (id == 0 || r->cap == 0) {
    return;
  }
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != 0 && r->at[i].id != id) {
    i = (i + 1) & mask;
  }
  if (r->at[i].id != id) {
    return;
  }
  u32 j = (i + 1) & mask;
  while (r->at[j].id != 0) {
    u32 k = sqlite_hash(r->at[j].id, mask);
    if (((i - k) & mask) < ((j - k) & mask)) {
      r->at[i] = r->at[j];
      i        = j;
    }
    j = (j + 1) & mask;
  }
  r->at[i] = (SqliteSlot){ 0, NULL };
  r->len  -= 1;
  if (r->cap > 64 && r->len * 8 < r->cap) {
    sqlite_rehash(r, r->cap / 2);
  }
}

static Term sqlite_unit(Env e) {
  return io_done(e, term_pak(CID(Unit), 0));
}

static Term sqlite_bad(Env e) {
  return io_fail(e, SQLITE_MISUSE, "bad handle");
}

static Term sqlite_nul(Env e) {
  return io_fail(e, SQLITE_MISUSE, "string contains NUL");
}

static Term sqlite_range(Env e) {
  return io_fail(e, SQLITE_RANGE, "index out of range");
}

// The SQLite failure rc with the database's message.
// The connection's mutex keeps a step on a helper thread from freeing the text while it is read.
static Term sqlite_err(Env e, void* db, int rc) {
  void* m = sqlite_lib.db_mutex(db);
  sqlite_lib.mutex_enter(m);
  Term r = io_fail(e, (u32)rc, sqlite_lib.errmsg(db));
  sqlite_lib.mutex_leave(m);
  return r;
}

static Term sqlite_bound(Env e, SqliteSt* s, int rc) {
  return rc == 0 ? sqlite_unit(e) : sqlite_err(e, s->db->db, rc);
}

// The statement for a bind at 1-based index i, or NULL with *r set. A bind ends the current row.
static SqliteSt* sqlite_bind_at(Env e, u32 id, u32 i, Term* r) {
  SqliteSt* s = sqlite_get(&sqlite_sts, id);
  if (s == NULL) {
    *r = sqlite_bad(e);
    return NULL;
  }
  if (i == 0 || i > (u32)sqlite_lib.bind_count(s->st)) {
    *r = sqlite_range(e);
    return NULL;
  }
  s->row = false;
  return s;
}

// The statement for a read of 0-based column i on the current row, or NULL with *r set.
static SqliteSt* sqlite_column_at(Env e, u32 id, u32 i, Term* r) {
  SqliteSt* s = sqlite_get(&sqlite_sts, id);
  *r          = s == NULL ? sqlite_bad(e)
       : !s->row          ? io_fail(e, SQLITE_MISUSE, "no current row")
       : i >= (u32)sqlite_lib.column_count(s->st) ? sqlite_range(e)
                                                  : 0;
  return *r == 0 ? s : NULL;
}

// The column of kind k, or NULL with *r set. Kinds: 1 integer, 2 float, 3 text, 4 blob, 5 null.
static SqliteSt* sqlite_column_of(Env e, u32 id, u32 i, int k, Term* r) {
  SqliteSt* s = sqlite_column_at(e, id, i, r);
  if (s != NULL && sqlite_lib.column_type(s->st, (int)i) != k) {
    *r = io_fail(e, SQLITE_MISMATCH, "column kind mismatch");
    return NULL;
  }
  return s;
}

#endif

#ifdef CID(db.open)

Term db_open_run(Env e, Term* f, IoWork* w) {
  u64   n    = 0;
  char* path = io_cstr(e, f[0], &n);
  if (!sqlite_load()) {
    free(path);
    return io_fail(e, SQLITE_CANTOPEN, "sqlite needs libsqlite3; set BEND_LIBSQLITE to its path");
  }
  if (io_nul(path, n)) {
    free(path);
    return sqlite_nul(e);
  }
  void* db = NULL;
  // SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_FULLMUTEX | SQLITE_OPEN_EXRESCODE
  int   rc = sqlite_lib.open(path, &db, 0x2 | 0x4 | 0x10000 | 0x02000000, NULL);
  free(path);
  if (rc != 0) {
    Term r = db != NULL ? sqlite_err(e, db, rc) : io_fail(e, (u32)rc, sqlite_lib.errstr(rc));
    sqlite_lib.close(db);
    return r;
  }
  SqliteDb* d = io_mem(malloc(sizeof(SqliteDb)));
  *d          = (SqliteDb){ .db = db };
  u32 id      = sqlite_put(&sqlite_dbs, d);
  if (id == 0) {
    sqlite_lib.close(db);
    free(d);
    return io_fail(e, SQLITE_NOMEM, "out of handles");
  }
  return io_done(e, (Term)id);
}

static void __attribute__((constructor)) db_open_use(void) {
  io_eff(CID(db.open), db_open_run);
}

#endif

#ifdef CID(db.close)

Term db_close_run(Env e, Term* f, IoWork* w) {
  u32       id = (u32)f[0];
  SqliteDb* d  = sqlite_get(&sqlite_dbs, id);
  if (d == NULL) {
    return sqlite_bad(e);
  }
  if (d->live != 0) {
    return io_fail(e, SQLITE_BUSY, "database has open statements");
  }
  for (u32 i = 0; i < d->nkept; i += 1) {
    sqlite_lib.finalize(d->kept[i]->st);
    sqlite_del(&sqlite_sts, d->kept[i]->id);
    free(d->kept[i]->sql);
    free(d->kept[i]);
  }
  d->nkept = 0;
  int rc = sqlite_lib.close(d->db);
  if (rc != 0) {
    return sqlite_err(e, d->db, rc);
  }
  free(d);
  sqlite_del(&sqlite_dbs, id);
  return sqlite_unit(e);
}

static void __attribute__((constructor)) db_close_use(void) {
  io_eff(CID(db.close), db_close_run);
}

#endif

#ifdef CID(db.wal.size)

// The start of sqlite3_file and of its sqlite3_io_methods, as SQLite's headers have them.
typedef struct EzIo {
  const struct {
    int version;
    int (*close)(void*);
    int (*read)(void*, void*, int, long long);
    int (*write)(void*, const void*, int, long long);
    int (*truncate)(void*, long long);
    int (*sync)(void*, int);
    int (*size)(void*, long long*);
  }* methods;
} EzIo;

// The bytes of the WAL, at most 2^32 - 1; 0 when there is none or it can't be told. In WAL mode
// SQLITE_FCNTL_JOURNAL_POINTER (28) hands out the WAL's file.
Term db_wal_size_run(Env e, Term* f, IoWork* w) {
  SqliteDb* d = sqlite_get(&sqlite_dbs, (u32)f[0]);
  EzIo*     file = NULL;
  long long size = 0;
  if (d == NULL || sqlite_lib.file_control(d->db, "main", 28, &file) != 0 || file == NULL
    || file->methods == NULL || file->methods->size(file, &size) != 0) {
    size = 0;
  }
  return size > UINT32_MAX ? UINT32_MAX : (u32)size;
}

static void __attribute__((constructor)) db_wal_size_use(void) {
  io_eff(CID(db.wal.size), db_wal_size_run);
}

#endif

#if defined(CID(stmt.prepare)) || defined(CID(stmt.prepare.kept))

// The idle kept statement of this text, open again under its id; NULL if there is none. *full: the
// text is there but in use, or there is no room, so a new statement of it is not to be kept.
static SqliteSt* sqlite_take(SqliteDb* d, u64 key, const char* sql, bool* full) {
  for (u32 i = 0; i < d->nkept; i += 1) {
    SqliteSt* s = d->kept[i];
    if (s->key == key && strcmp(s->sql, sql) == 0) {
      *full = true;
      if (!s->idle) {
        return NULL;
      }
      s->idle = false;
      d->live += 1;
      sqlite_set(&sqlite_sts, s->id, s);
      return s;
    }
  }
  *full = d->nkept == SQLITE_KEPT;
  return NULL;
}

// Exactly one statement: the text after it may only be ASCII whitespace.
static Term sqlite_prepared(Env e, Term* f, bool keep) {
  u64       n   = 0;
  char*     sql = io_cstr(e, f[1], &n);
  SqliteDb* d   = sqlite_get(&sqlite_dbs, (u32)f[0]);
  if (d == NULL || io_nul(sql, n)) {
    free(sql);
    return d == NULL ? sqlite_bad(e) : sqlite_nul(e);
  }
  u64 key = 14695981039346656037ull;  // FNV-1a
  for (u64 i = 0; i < n; i += 1) {
    key = (key ^ (uint8_t)sql[i]) * 1099511628211ull;
  }
  bool full = false;
  if (keep) {
    SqliteSt* kept = sqlite_take(d, key, sql, &full);
    if (kept != NULL) {
      free(sql);
      return io_done(e, (Term)kept->id);
    }
  }
  void*       st   = NULL;
  const char* tail = NULL;
  int         rc   = sqlite_lib.prepare(d->db, sql, -1, &st, &tail);
  if (rc != 0) {
    free(sql);
    return sqlite_err(e, d->db, rc);
  }
  while (st != NULL && tail != NULL && *tail != 0 && strchr(" \t\n\r\f", *tail) != NULL) {
    tail += 1;
  }
  bool more = st != NULL && tail != NULL && *tail != 0;
  if (st == NULL || more) {
    free(sql);
    sqlite_lib.finalize(st);
    return io_fail(e, SQLITE_MISUSE, st == NULL ? "SQL has no statement" : "SQL has more than one statement");
  }
  SqliteSt* s = io_mem(malloc(sizeof(SqliteSt)));
  *s          = (SqliteSt){ .st = st, .db = d, .key = key };
  u32 id      = sqlite_put(&sqlite_sts, s);
  if (id == 0) {
    free(sql);
    sqlite_lib.finalize(st);
    free(s);
    return io_fail(e, SQLITE_NOMEM, "out of handles");
  }
  d->live += 1;
  s->id = id;
  if (keep && !full) {
    s->sql             = sql;
    d->kept[d->nkept++] = s;
  } else {
    free(sql);
  }
  return io_done(e, (Term)id);
}

#endif

#ifdef CID(stmt.prepare)

Term stmt_prepare_run(Env e, Term* f, IoWork* w) {
  return sqlite_prepared(e, f, false);
}

static void __attribute__((constructor)) stmt_prepare_use(void) {
  io_eff(CID(stmt.prepare), stmt_prepare_run);
}

#endif

#ifdef CID(stmt.prepare.kept)

// As stmt.prepare, but the connection keeps the statement: stmt.finalize only puts it away, and the
// next call with this text has it again, under the same id, without preparing it. Not for a PRAGMA that
// does its work while it is prepared (query_only, foreign_keys and such).
Term stmt_prepare_kept_run(Env e, Term* f, IoWork* w) {
  return sqlite_prepared(e, f, true);
}

static void __attribute__((constructor)) stmt_prepare_kept_use(void) {
  io_eff(CID(stmt.prepare.kept), stmt_prepare_kept_run);
}

#endif

#ifdef CID(stmt.finalize)

// The rc of sqlite3_finalize repeats the last step's failure, already answered; the statement goes either way.
Term stmt_finalize_run(Env e, Term* f, IoWork* w) {
  u32       id = (u32)f[0];
  SqliteSt* s  = sqlite_get(&sqlite_sts, id);
  if (s == NULL) {
    return sqlite_bad(e);
  }
  s->db->live -= 1;
  if (s->sql != NULL) {
    // no lock, snapshot or bound text stays behind
    sqlite_lib.reset(s->st);
    sqlite_lib.clear_bindings(s->st);
    s->row     = false;
    s->stepped = false;
    s->idle    = true;
    sqlite_set(&sqlite_sts, id, NULL);
    return sqlite_unit(e);
  }
  sqlite_lib.finalize(s->st);
  free(s);
  sqlite_del(&sqlite_sts, id);
  return sqlite_unit(e);
}

static void __attribute__((constructor)) stmt_finalize_use(void) {
  io_eff(CID(stmt.finalize), stmt_finalize_run);
}

#endif

#ifdef CID(stmt.bind.text)

Term stmt_bind_text_run(Env e, Term* f, IoWork* w) {
  u64       n    = 0;
  char*     text = io_cstr(e, f[2], &n);
  Term      r    = 0;
  SqliteSt* s    = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  if (s != NULL) {
    r = io_nul(text, n) ? sqlite_nul(e)
      : sqlite_bound(e, s, sqlite_lib.bind_text(s->st, (int)(u32)f[1], text, n, SQLITE_COPY, 1));  // SQLITE_UTF8
  }
  free(text);
  return r;
}

static void __attribute__((constructor)) stmt_bind_text_use(void) {
  io_eff(CID(stmt.bind.text), stmt_bind_text_run);
}

#endif

#ifdef CID(stmt.bind.int)

Term stmt_bind_int_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  return s == NULL ? r : sqlite_bound(e, s, sqlite_lib.bind_int(s->st, (int)(u32)f[1], (int64_t)(u32)f[2]));
}

static void __attribute__((constructor)) stmt_bind_int_use(void) {
  io_eff(CID(stmt.bind.int), stmt_bind_int_run);
}

#endif

#ifdef CID(stmt.bind.null)

Term stmt_bind_null_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  return s == NULL ? r : sqlite_bound(e, s, sqlite_lib.bind_null(s->st, (int)(u32)f[1]));
}

static void __attribute__((constructor)) stmt_bind_null_use(void) {
  io_eff(CID(stmt.bind.null), stmt_bind_null_run);
}

#endif

#ifdef CID(stmt.bind.blob)

// f is stmt, index, len, words: len octets packed little-endian, four to a word.
// Copy of wire_words_octets in wire/effs/wire.c; keep them in step.
Term stmt_bind_blob_run(Env e, Term* f, IoWork* w) {
  u64*  H   = e.mem;
  Term  a   = f[3];
  u64   n   = (u64)(u32)f[2];
  bool  bad = term_tag(a) != TAG_BUF || n > (4ull << blk_cls(a)) || n > 0x7fffffff;
  u64   len = bad ? 0 : n;
  char* buf = io_mem(malloc(len + 1));
  u64   l   = bad ? 0 : blk_loc(H, a);
  char* p   = buf;
  for (u64 i = 0; i < len / 4; i += 1, p += 4) {
    u32 x = (u32)blk_read(H, false, l, (u32)i);
    p[0]  = (char)x;
    p[1]  = (char)(x >> 8);
    p[2]  = (char)(x >> 16);
    p[3]  = (char)(x >> 24);
  }
  u32 last = len % 4 ? (u32)blk_read(H, false, l, (u32)(len / 4)) : 0;
  for (u64 j = 0; j < len % 4; j += 1) {
    p[j] = (char)(last >> (8 * j));
  }
  term_drop(e, a);
  Term      r = 0;
  SqliteSt* s = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  if (s != NULL) {
    r = bad ? io_fail(e, SQLITE_MISUSE, "blob length exceeds words")
      : sqlite_bound(e, s, sqlite_lib.bind_blob(s->st, (int)(u32)f[1], buf, len, SQLITE_COPY));
  }
  free(buf);
  return r;
}

static void __attribute__((constructor)) stmt_bind_blob_use(void) {
  io_eff(CID(stmt.bind.blob), stmt_bind_blob_run);
}

#endif

#ifdef CID(stmt.step)

// A step off the loop
// -------------------
// A hand-off to a helper thread costs some 10 us, far more than most steps. So a step runs on the
// loop unless its SQL text took long (SQLITE_SLOW_NS) in one of its last SQLITE_SLOW_KEEP runs, or
// was not seen yet. A query's first step and its later ones are told apart: a sort is slow in the
// first, a sparse scan in the later ones. What was quick and turns slow holds the loop once.
//
// Trusted:
// - io_work, which Bend does not document: call runs once on a helper thread, then pack on the
//   loop. The assert below fails the build of a Bend that has no such function.
// - A helper touches nothing of Bend's: only the statement, SQLite and libc.
// - While a step runs, its statement is out of the registry: no effect can finalize, reset, bind,
//   read or step it, and its database can't close, as the statement still counts as open. A program
//   that ends meanwhile cuts the step off as a kill would, which SQLite's journal is made for.
// - The step and the reading of its error text hold the connection's mutex. Whoever else uses the
//   connection waits for it, on the loop too: one connection is one query at a time.
_Static_assert(_Generic(&io_work, Term (*)(IoWork*, void (*)(IoWork*), Term (*)(Env, IoWork*)): 1, default: 0),
  "sqlite.c needs io_work as in bend 2.0.41");

#define SQLITE_SLOW_NS   100000
#define SQLITE_SLOW_KEEP 32

// How many more runs of a SQL text go off the loop, for its first step and for its later ones.
// Direct-mapped: a text that another pushed out counts as not seen. Only the loop touches it.
typedef struct { u64 key; uint8_t off[2]; } SqliteTime;
static SqliteTime sqlite_times[16384];

static SqliteTime* sqlite_time(u64 key) {
  SqliteTime* t = &sqlite_times[key % 16384];
  if (t->key != key) {
    *t = (SqliteTime){ key, { 1, 1 } };
  }
  return t;
}

static void sqlite_timed(u64 key, bool later, u64 ns) {
  uint8_t* off = &sqlite_time(key)->off[later];
  *off = ns > SQLITE_SLOW_NS ? SQLITE_SLOW_KEEP : *off > 0 ? *off - 1 : 0;
}

static u64 sqlite_now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (u64)t.tv_sec * 1000000000ull + (u64)t.tv_nsec;
}

// What the step's rc answers. says: its error text, if it is read already.
static Term sqlite_stepped(Env e, SqliteSt* s, int rc, const char* says) {
  s->row = rc == SQLITE_ROW;
  return rc == SQLITE_ROW ? io_done(e, term_pak(CID(True), 0))
    : rc == SQLITE_DONE   ? io_done(e, term_pak(CID(False), 0))
    : says != NULL        ? io_fail(e, (u32)rc, says)
                          : sqlite_err(e, s->db->db, rc);
}

// On a helper thread. data: the statement; then code: rc, size: ns, text: the error text or NULL.
static void sqlite_step_call(IoWork* w) {
  SqliteSt* s = (SqliteSt*)w->data;
  void*     m = sqlite_lib.db_mutex(s->db->db);
  sqlite_lib.mutex_enter(m);
  u64 began = sqlite_now();
  int rc    = sqlite_lib.step(s->st);
  w->size   = sqlite_now() - began;
  w->code   = (u32)rc;
  w->text   = rc == SQLITE_ROW || rc == SQLITE_DONE ? NULL : strdup(sqlite_lib.errmsg(s->db->db));
  sqlite_lib.mutex_leave(m);
}

// Back on the loop. hand: the statement's id; word: whether this was a later step.
static Term sqlite_step_pack(Env e, IoWork* w) {
  SqliteSt* s    = (SqliteSt*)w->data;
  char*     says = w->text;
  sqlite_set(&sqlite_sts, (u32)w->hand, s);
  sqlite_timed(s->key, w->word != 0, w->size);
  w->data = NULL;
  w->text = NULL;
  Term r = sqlite_stepped(e, s, (int)w->code, says);
  free(says);
  return r;
}

// True: a row is ready. False: done. A failure keeps the statement for reset or finalize.
Term stmt_step_run(Env e, Term* f, IoWork* w) {
  u32       id = (u32)f[0];
  SqliteSt* s  = sqlite_get(&sqlite_sts, id);
  if (s == NULL) {
    return sqlite_bad(e);
  }
  bool later = s->stepped;
  s->stepped = true;
  // No mutex: a SQLite built without threads, which stays on the loop.
  if (sqlite_time(s->key)->off[later] != 0 && sqlite_lib.db_mutex(s->db->db) != NULL) {
    sqlite_set(&sqlite_sts, id, NULL);
    w->data = (char*)s;
    w->hand = (intptr_t)id;
    w->word = later;
    return io_work(w, sqlite_step_call, sqlite_step_pack);
  }
  u64 began = sqlite_now();
  int rc    = sqlite_lib.step(s->st);
  sqlite_timed(s->key, later, sqlite_now() - began);
  return sqlite_stepped(e, s, rc, NULL);
}

static void __attribute__((constructor)) stmt_step_use(void) {
  io_eff(CID(stmt.step), stmt_step_run);
}

#endif

#ifdef CID(stmt.reset)

// The rc of sqlite3_reset repeats the last step's failure, already answered; the reset happens either way.
Term stmt_reset_run(Env e, Term* f, IoWork* w) {
  SqliteSt* s = sqlite_get(&sqlite_sts, (u32)f[0]);
  if (s == NULL) {
    return sqlite_bad(e);
  }
  sqlite_lib.reset(s->st);
  s->row     = false;
  s->stepped = false;
  return sqlite_unit(e);
}

static void __attribute__((constructor)) stmt_reset_use(void) {
  io_eff(CID(stmt.reset), stmt_reset_run);
}

#endif

#ifdef CID(stmt.column.kind)

Term stmt_column_kind_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_column_at(e, (u32)f[0], (u32)f[1], &r);
  return s == NULL ? r : io_done(e, (Term)(u32)sqlite_lib.column_type(s->st, (int)(u32)f[1]));
}

static void __attribute__((constructor)) stmt_column_kind_use(void) {
  io_eff(CID(stmt.column.kind), stmt_column_kind_run);
}

#endif

#ifdef CID(stmt.column.text)

Term stmt_column_text_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  int       i = (int)(u32)f[1];
  SqliteSt* s = sqlite_column_of(e, (u32)f[0], (u32)f[1], 3, &r);
  if (s == NULL) {
    return r;
  }
  const char* p = sqlite_lib.column_text(s->st, i);  // before column_bytes, as SQLite asks
  u64         n = (u64)sqlite_lib.column_bytes(s->st, i);
  return p == NULL ? io_fail(e, SQLITE_NOMEM, sqlite_lib.errmsg(s->db->db)) : io_done(e, io_str(e, p, n));
}

static void __attribute__((constructor)) stmt_column_text_use(void) {
  io_eff(CID(stmt.column.text), stmt_column_text_run);
}

#endif

#ifdef CID(stmt.column.int)

Term stmt_column_int_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_column_of(e, (u32)f[0], (u32)f[1], 1, &r);
  if (s == NULL) {
    return r;
  }
  int64_t v = sqlite_lib.column_int(s->st, (int)(u32)f[1]);
  return v < 0 || v > UINT32_MAX ? io_fail(e, SQLITE_MISMATCH, "integer outside U32") : io_done(e, (Term)(u32)v);
}

static void __attribute__((constructor)) stmt_column_int_use(void) {
  io_eff(CID(stmt.column.int), stmt_column_int_run);
}

#endif

#ifdef CID(stmt.column.blob)

// The blob as (len, words). Copy of wire_words in wire/effs/wire.c; keep them in step.
Term stmt_column_blob_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  int       i = (int)(u32)f[1];
  SqliteSt* s = sqlite_column_of(e, (u32)f[0], (u32)f[1], 4, &r);
  if (s == NULL) {
    return r;
  }
  const char* p    = sqlite_lib.column_blob(s->st, i);  // before column_bytes, as SQLite asks
  u64         n    = (u64)sqlite_lib.column_bytes(s->st, i);
  u64         wn   = (n + 3) / 4;
  u64         d    = 0;
  Term        zero = 0;
  if (p == NULL && n != 0) {
    return io_fail(e, SQLITE_NOMEM, sqlite_lib.errmsg(s->db->db));
  }
  while ((1ull << d) < wn) {
    d += 1;
  }
  Term a = blk_new(e, false, d, 0, 1, &zero);
  u64  l = blk_loc(e.mem, a);
  for (u64 k = 0; k < n / 4; k += 1, p += 4) {
    blk_write(e.mem, false, l, (u32)k, (u32)(uint8_t)p[0] | (u32)(uint8_t)p[1] << 8 | (u32)(uint8_t)p[2] << 16 | (u32)(uint8_t)p[3] << 24);
  }
  if (n % 4) {
    u32 x = 0;
    for (u64 j = 0; j < n % 4; j += 1) {
      x |= (u32)(uint8_t)p[j] << (8 * j);
    }
    blk_write(e.mem, false, l, (u32)(n / 4), x);
  }
  return io_done(e, io_tup(e, (Term)n, a));
}

static void __attribute__((constructor)) stmt_column_blob_use(void) {
  io_eff(CID(stmt.column.blob), stmt_column_blob_run);
}

#endif

#undef SqliteDb
#undef SqliteSt
#undef SqliteSlot
#undef SqliteReg
#undef SqliteTime
#undef sqlite_lib
#undef sqlite_load
#undef sqlite_dbs
#undef sqlite_sts
#undef sqlite_hash
#undef sqlite_rehash
#undef sqlite_put
#undef sqlite_get
#undef sqlite_taken
#undef sqlite_set
#undef sqlite_del
#undef sqlite_unit
#undef sqlite_bad
#undef sqlite_nul
#undef sqlite_range
#undef sqlite_err
#undef sqlite_bound
#undef sqlite_bind_at
#undef sqlite_column_at
#undef sqlite_column_of
#undef sqlite_times
#undef sqlite_time
#undef sqlite_timed
#undef sqlite_now
#undef sqlite_stepped
#undef sqlite_step_call
#undef sqlite_step_pack
#undef db_open_run
#undef db_open_use
#undef db_close_run
#undef db_close_use
#undef stmt_prepare_run
#undef stmt_prepare_use
#undef sqlite_take
#undef sqlite_prepared
#undef stmt_prepare_kept_run
#undef stmt_prepare_kept_use
#undef stmt_finalize_run
#undef stmt_finalize_use
#undef stmt_bind_text_run
#undef stmt_bind_text_use
#undef stmt_bind_int_run
#undef stmt_bind_int_use
#undef stmt_bind_null_run
#undef stmt_bind_null_use
#undef stmt_bind_blob_run
#undef stmt_bind_blob_use
#undef stmt_step_run
#undef stmt_step_use
#undef stmt_reset_run
#undef stmt_reset_use
#undef stmt_column_kind_run
#undef stmt_column_kind_use
#undef stmt_column_text_run
#undef stmt_column_text_use
#undef stmt_column_int_run
#undef stmt_column_int_use
#undef stmt_column_blob_run
#undef stmt_column_blob_use
#undef EzIo
#undef db_wal_size_run
#undef db_wal_size_use

#endif
