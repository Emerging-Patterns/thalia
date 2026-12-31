// The JavaScript lane hands an effect nothing that names the computation that
// asks, so here every step is let in: see held.bend.
function ez_enter(db) {
  return { $: CID(True) };
}

function ez_leave(db) {
  return { $: CID(Unit) };
}

io_eff(CID(enter), ez_enter);
io_eff(CID(leave), ez_leave);
