# proofs of laws/HeadIsAnsweredAsGet.bend
import Base
import ../laws/HeadIsAnsweredAsGet.bend as Laws

def Laws.head_as_get(_title, _version, _routes, _target, _headers, _body):
  {==}

def Laws.other_itself(method, other):
  Equal.cong(Bool, String, xx => Bool.pick(String, xx, "GET", method),
    String.eq(method, "HEAD"), False{}, other)
