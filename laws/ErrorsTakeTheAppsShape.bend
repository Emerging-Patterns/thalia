# `T.serve_errors(errors, ..)` answers as `T.serve_with` does, with every error
# in the shape of `T.errors(shape, told)`: a handler's refusal, what thalia
# refuses itself (a path or a method without a route, a body that isn't JSON,
# inputs that don't fit) and its 500 for an answer that isn't of its shape.
# Only the body changes: the status and the headers are those of the reply
# without a shape, and so is an answer that is no error. `told` is given the
# status and why: one text, or every problem, each with its kind, which is the
# entry's "type", where and what. One rule for what goes wrong while an error is
# put into the shape, a value that is not of it (a text past its length), a
# status that is none, or a header that can't be sent: the reply is the one
# without a shape, and `told` is not asked again.
# A refusal with problems, `T.Wrong`, has the status and headers that `T.No`
# has. Without a shape a refusal is written, to the octet, as it was before
# refusals were told from answers. The document tells of the shape where it told
# of thalia's.
#
# Not promised: what a plugin answers of its own is the plugin's, and the
# replies that ezhttp's server writes itself are ezhttp's.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.60.0.0/src/http.bend as Http
import ezhttp@0.60.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/shape.bend as S
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/object.bend as Object
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/check.bend as Check
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/json_schema.bend as J
import ./defs/Headers.bend as Defs
import ./defs/Shaped.bend as Shaped
import ../main.bend as T
import ../src/route.bend as R
import ../src/document.bend as D
import ../src/plugin.bend as P
import ../src/declared.bend as Declared

# LAW: without a shape a refusal is written as the answer of its status with its
# reason as `detail` is, whatever the reason, with headers put on it and with
# none
law written_as_before:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  ({R.reply(R.Refused{status, reason})
      == R.reply(R.Said{status, R.detail(reason)}) : Http.Reply}
    & {R.reply(R.Turned{headers, status, reason})
      == R.reply(R.Headed{headers, status, R.detail(reason)}) : Http.Reply})

# LAW: with one, a refusal of thalia's own is sent as a handler's with no header
# is, so what follows says of both
law one_of_thalias:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +status: U32
  for +reason: Value.Json
  {T.shown(shape, told, R.Refused{status, reason})
    == T.shown(shape, told, R.Turned{Nil{}, status, reason}) : Http.Reply}

# LAW: only the body of a refusal is another: the status and the headers are the
# same, whatever the shape and what is made of it
law only_the_body:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  {Shaped.bare(T.shown(shape, told, R.Turned{headers, status, reason}))
    == Shaped.bare(R.reply(R.Turned{headers, status, reason})) : Http.Reply}

# LAW: the body is what `told` makes of the status and the reason, when that is
# a value of its shape and the reply can be sent
law told_body:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  for +sends: Value.Json
  for +one: {Defs.status(status) == True{} : Bool}
  for +may: {Defs.all(headers) == True{} : Bool}
  for +fits: {T.answered(status, shape, told(status, T.why(reason)))
    == R.Said{status, sends} : R.Said}
  {T.shown(shape, told, R.Turned{headers, status, reason})
    == R.reply(R.Headed{headers, status, sends}) : Http.Reply}

# LAW: when it is not a value of the shape, the reply is the one without
law unfit_plain:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  for +errors: Value.Json
  for +one: {Defs.status(status) == True{} : Bool}
  for +may: {Defs.all(headers) == True{} : Bool}
  for +unfit: {T.answered(status, shape, told(status, T.why(reason)))
    == R.Refused{500, errors} : R.Said}
  {T.shown(shape, told, R.Turned{headers, status, reason})
    == R.reply(R.Turned{headers, status, reason}) : Http.Reply}

# LAW: so it is when the status is none
law no_status_plain:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  for +none: {Defs.status(status) == False{} : Bool}
  {T.shown(shape, told, R.Turned{headers, status, reason})
    == R.reply(R.Turned{headers, status, reason}) : Http.Reply}

# LAW: and when a header can't be sent
law bad_header_plain:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  for +bad: {Defs.all(headers) == False{} : Bool}
  {T.shown(shape, told, R.Turned{headers, status, reason})
    == R.reply(R.Turned{headers, status, reason}) : Http.Reply}

# LAW: an answer that is no error is as without a shape, its headers too
law answers_untouched:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +body: Value.Json
  ({T.shown(shape, told, R.Said{status, body})
      == R.reply(R.Said{status, body}) : Http.Reply}
    & {T.shown(shape, told, R.Headed{headers, status, body})
      == R.reply(R.Headed{headers, status, body}) : Http.Reply})

# LAW: every answer to a request is written by the one that is given, those
# that no route makes too: with `serve_errors` that is the shape's
law unrouted_written:
  for render: R.Said -> Http.Reply
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  {R.answer.by(render, R.Elsewhere{Nil{}}, query, headers,
      Bytes.Bytes{len, words})
    == IO.pure(Http.Reply, render(R.Refused{404, Json.str("Not Found")}))
    : IO(Http.Reply)}

# LAW: the 405 too, with its `allow`
law unallowed_written:
  for render: R.Said -> Http.Reply
  for +verb: String
  for +more: List<&2, String>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  {R.answer.by(render, R.Elsewhere{verb <> more}, query, headers,
      Bytes.Bytes{len, words})
    == IO.pure(Http.Reply, R.allowing(verb <> more,
      render(R.Refused{405, Json.str("Method Not Allowed")}))) : IO(Http.Reply)}

# LAW: and what a route says
law routed_written:
  for render: R.Said -> Http.Reply
  for run: R.Asked -> IO(R.Said)
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  {R.answer.by(render, R.Here{run, path}, query, headers,
      Bytes.Bytes{len, words})
    == IO.bind(R.Said, Http.Reply,
      run(R.Asked{path, query, headers, Bytes.Bytes{len, words}}),
      said => IO.pure(Http.Reply, render(said))) : IO(Http.Reply)}

# LAW: `serve_errors` is `serve` with what writes an answer and what makes the
# document taken from the shape, with the plugins around it
law served:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for plugins: List<&1, P.Plugin()>
  for +title: String
  for +version: String
  for routes: List<&1, T.Route()>
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  {T.serve_errors(T.Shaped{shape, told}, plugins, title, version, routes,
      method, target, headers, Bytes.Bytes{len, words})
    == P.around(plugins, Http.Request{method, target, headers, ""},
      _u => R.serve.by(said => T.shown(shape, told, said),
        docs => D.shaped(title, version, shape, docs), routes, method, target,
        headers, Bytes.Bytes{len, words})) : IO(Http.Reply)}

# LAW: a refusal with problems is its status and its problems, as a 422 has them
law wrong_said:
  for +status: U32
  for +answer: S.Shape
  for +refused: U32
  for +problems: List<&2, T.Problem>
  {T.said(status, answer, T.Wrong{refused, problems}) == R.Refused{refused,
    Json.arr_of(~T.Problem, ~T.entry, problems)} : R.Said}

# LAW: with the headers put on it
law wrong_headed:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +answer: S.Shape
  for +refused: U32
  for +problems: List<&2, T.Problem>
  {T.said(status, answer, T.with_headers(S.Of(answer), headers,
      T.Wrong{refused, problems}))
    == R.Turned{headers, refused,
      Json.arr_of(~T.Problem, ~T.entry, problems)} : R.Said}

# LAW: and no step goes on after one
law wrong_stops:
  for -A: Data
  for -B: Data
  for status: U32
  for problems: List<&2, T.Problem>
  for go: A -> IO(T.Reply<B>)
  {T.then(A, B, IO.pure(T.Reply<A>, T.Wrong{status, problems}), go)
    == IO.pure(T.Reply<B>, T.Wrong{status, problems}) : IO(T.Reply<B>)}

# LAW: what `told` is given of a text is that text
law reason_given:
  for +text: String
  {T.why(Json.str(text)) == T.Reason{text} : T.Why}

# LAW: a handler's problem is written with its kind as "type"
law written_entry:
  for +kind: String
  for +loc: List<&2, String>
  for +msg: String
  {T.entry(T.Problem{kind, loc, msg}) == Json.obj([("type", Json.str(kind)),
    ("loc", Json.arr_of(~String, ~Json.str, loc)), ("msg", Json.str(msg)),
    ("input", Json.null())]) : Value.Json}

# LAW: of one of thalia's errors, the kind is its "type", and where and what are
# read too, whatever was there
law read_off:
  for +kind: String
  for +loc: List<&2, String>
  for +msg: String
  for +input: Value.Json
  {T.problem_of(Json.obj([("type", Json.str(kind)),
      ("loc", Json.arr_of(~String, ~Json.str, loc)), ("msg", Json.str(msg)),
      ("input", input)]))
    == Some{T.Problem{kind, loc, msg}} : Maybe<&2, T.Problem>}

# LAW: and of a list of errors every problem, in order
law problems_given:
  for +problems: List<&2, T.Problem>
  {T.why(Json.arr_of(~T.Problem, ~T.entry, problems))
    == T.Problems{problems} : T.Why}

# LAW: in the document the two names that errors are told of by stand for the
# shape, whatever the routes are
law errors_named:
  for +shape: S.Shape
  for +docs: List<&2, D.Doc>
  ({Check.member(Object.object(D.reshaped(shape, docs)), "HTTPValidationError")
      == Some{J.json_schema(D.shapes(), shape)} : Maybe<&2, Value.Json>}
    & {Check.member(Object.object(D.reshaped(shape, docs)), "HTTPRefusal")
      == Some{J.json_schema(D.shapes(), shape)} : Maybe<&2, Value.Json>})

# LAW: and the paths are those of the document without a shape
law paths_unchanged:
  for +title: String
  for +version: String
  for +shape: S.Shape
  for +docs: List<&2, D.Doc>
  {Check.member(D.shaped(title, version, shape, docs), "paths")
    == Check.member(D.document(title, version, docs), "paths")
    : Maybe<&2, Value.Json>}

# LAW: `T.errors` holds the shape and the function as they are given, under a
# type that says whether the shape is declared right, which `serve_errors` asks
# to be so
law kept_as_given:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  {T.errors(shape, told) == T.Shaped{shape, told}
    : T.Shaped<T.routed(Declared.trouble("/", Nil{}, shape))>}
