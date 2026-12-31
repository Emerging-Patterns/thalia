# proofs of laws/ReadersNeedWal.bend
import Base
import ../src/pool.bend as Pool
import ../laws/ReadersNeedWal.bend as Laws

def Laws.a_write_takes_the_writer(_A, _writer, _reader):
  {==}

def Laws.a_read_takes_a_reader(_A, _writer, _reader):
  {==}

def Laws.wal_has_readers(_asked):
  {==}

def Laws.no_other_mode_does(mode, asked, other):
  %Equal.sym(Bool, String.eq(mode, "wal"), False{}, other) :
    {Bool.pick(U32, _, asked, 0) == 0 : U32}
  {==}
