# proofs of laws/QueryAndHeadersAreNotWritten.bend
import Base
import ezhttp@0.47.0.0/src/http.bend as Http
import ../laws/QueryAndHeadersAreNotWritten.bend as Laws
import ezhttp@0.47.0.0/src/qs.bend as Qs
import ../src/line.bend as Line

# the path of a target ends before a `?`, whatever follows
law query_cut:
  for path: String
  for +query: String
  {Qs.target.path(path ++ SCon{'?', query}) == Qs.target.path(path) : String}

def query_cut(path, query):
  match path:
    case SNil{}:
      {==}
    case SCon{+hd, +tl}:
      %Equal.sym(String, Qs.target.path(tl ++ SCon{'?', query}),
        Qs.target.path(tl), query_cut(tl, query)) :
        {Qs.target.path.at(Char.is_eq(hd, '?'), hd, _u => _)
          == Qs.target.path.at(Char.is_eq(hd, '?'), hd,
            _u => Qs.target.path(tl)) : String}
      {==}

def Laws.only_method_and_path(method, path, query, headers, body, status, ms):
  %Equal.sym(String, Qs.target.path(path ++ SCon{'?', query}),
    Qs.target.path(path), query_cut(path, query)) :
    {Line.escape(method) ++ SCon{' ', Line.escape(_)
        ++ SCon{' ', Line.escape(U32.show(status))
        ++ SCon{' ', Line.escape(Nat.show(ms)) ++ "ms"}}}
      == Line.line(Http.Request{method, path, [], ""}, status, ms) : String}
  {==}
