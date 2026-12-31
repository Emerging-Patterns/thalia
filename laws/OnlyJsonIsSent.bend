# What thalia writes of a program's own values is JSON. `any()` and `object()`
# take any value of ezjson's `Json`, and that type has more than JSON values: the
# cells that arrays and objects are made of (JNil, JCons, JPair, JBind), and a
# number with any text. An answer that holds one where a value is due, however
# deep, is not sent: the client gets 500 and a body that says so without giving
# the value back. A route with such a value as a default, of an input or of a
# field in an input or in the answer, doesn't compile, so /openapi.json has none.
# Nor does a route whose default of a shape with `any()` or `object()` the
# compiler can't see: it has to be a literal there.
#
# Of a request no such value can come: that is ezjson's parser's to keep, as is
# that it prints a JSON value as JSON (both trusted).
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S
import ../main.bend as T
import ../src/route.bend as R
import ../src/input.bend as I
import ../src/declared.bend as Declared
import ../src/value.bend as V

# what is answered in place of an answer that is no JSON value
def refused() -> R.Said:
  R.Refused{500, Json.arr([Json.obj([("type", Json.str("json_type")),
    ("loc", Json.arr([Json.str("response")])),
    ("msg", Json.str("Input should be a JSON value")),
    ("input", Json.null())])])}

# the body of what is said
def body(said: R.Said) -> Value.Json:
  match said:
    case R.Said{_, body}:
      body
    case R.Headed{_, _, body}:
      body
    case R.Refused{_, why}:
      R.detail(why)
    case R.Turned{_, _, why}:
      R.detail(why)

# LAW: an answer whose JSON is no JSON value is not sent
law no_value_refused:
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +none: {V.is_value(S.json(answer, value), V.Whole{}) == False{} : Bool}
  ({T.said(status, answer, T.Ok{value}) == refused() : R.Said}
    & {V.is_value(body(refused()), V.Whole{}) == True{} : Bool})

# LAW: what has no members is a value, a number when its text is one's
law leaves:
  for +flag: Bool
  for +txt: String
  for +size: U32
  ({V.is_value(Value.JNull{}, V.Whole{}) == True{} : Bool}
    & ({V.is_value(Value.JBool{flag}, V.Whole{}) == True{} : Bool}
      & ({V.is_value(Value.JStr{txt}, V.Whole{}) == True{} : Bool}
        & ({V.is_value(Value.JSpan{txt, size}, V.Whole{}) == True{} : Bool}
          & {V.is_value(Value.JNum{txt}, V.Whole{}) == Value.num.ok(txt)
            : Bool}))))

# LAW: an array is one when its chain of items is, an object when that of its
# members is
law containers:
  for +chain: Value.Json
  ({V.is_value(Value.JArr{chain}, V.Whole{}) == V.is_value(chain, V.Items{})
      : Bool}
    & {V.is_value(Value.JObj{chain}, V.Whole{})
      == V.is_value(chain, V.Members{}) : Bool})

# LAW: a chain is of values, to its end
law chains:
  for +key: String
  for +size: U32
  for +head: Value.Json
  for +tail: Value.Json
  ({V.is_value(Value.JNil{}, V.Items{}) == True{} : Bool}
    & ({V.is_value(Value.JCons{head, tail}, V.Items{}) == Bool.and(
          V.is_value(head, V.Whole{}), V.is_value(tail, V.Items{})) : Bool}
      & ({V.is_value(Value.JNil{}, V.Members{}) == True{} : Bool}
        & ({V.is_value(Value.JPair{key, head, tail}, V.Members{}) == Bool.and(
              V.is_value(head, V.Whole{}), V.is_value(tail, V.Members{}))
              : Bool}
          & {V.is_value(Value.JBind{key, size, head, tail}, V.Members{})
              == Bool.and(V.is_value(head, V.Whole{}),
                V.is_value(tail, V.Members{})) : Bool}))))

# LAW: a cell is no value by itself
law cells_are_none:
  for +key: String
  for +size: U32
  for +head: Value.Json
  for +tail: Value.Json
  ({V.is_value(Value.JNil{}, V.Whole{}) == False{} : Bool}
    & ({V.is_value(Value.JCons{head, tail}, V.Whole{}) == False{} : Bool}
      & ({V.is_value(Value.JPair{key, head, tail}, V.Whole{}) == False{} : Bool}
        & {V.is_value(Value.JBind{key, size, head, tail}, V.Whole{}) == False{}
          : Bool})))

# LAW: in a route that compiles, each default is a JSON value where its shape may
# hold one that isn't
law defaults_judged:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Declared.written.all(inputs) == True{} : Bool}
    & {Declared.written(answer) == True{} : Bool})

# LAW: which are those of its inputs and, however deep, of their records and the
# answer's
law defaults_found:
  for +place: I.Place
  for +name: String
  for +says: String
  for +default: Value.Json
  for +of: S.Shape
  for +rest: S.Shape
  for +more: List<&2, I.Input>
  ({Declared.written.all(
        I.Input{place, S.Field{name, says, S.Or{default}, of}} <> more)
      == Bool.and(Bool.and(V.fit(V.loose(of), default), Declared.written(of)),
        Declared.written.all(more)) : Bool}
    & ({Declared.written(S.Row{name, says, S.Or{default}, of, rest})
        == Bool.and(Bool.and(V.fit(V.loose(of), default), Declared.written(of)),
          Declared.written(rest)) : Bool}
      & ({Declared.written(S.Row{name, says, S.Needed{}, of, rest})
          == Bool.and(Declared.written(of), Declared.written(rest)) : Bool}
        & ({Declared.written(S.Row{name, says, S.Optional{}, of, rest})
            == Bool.and(Declared.written(of), Declared.written(rest)) : Bool}
          & ({Declared.written(S.Many{of}) == Declared.written(of) : Bool}
            & ({Declared.written(S.Opt{of}) == Declared.written(of) : Bool}
              & {Declared.written(S.Named{name, of}) == Declared.written(of)
                : Bool}))))))

# LAW: and those shapes are the ones with an `any()` or an `object()` in them
law loose_shapes:
  for +name: String
  for +says: String
  for +of: S.Shape
  for +rest: S.Shape
  for +presence: S.Presence
  for +default: Value.Json
  ({V.fit(V.loose(S.Any{}), default) == V.is_value(default, V.Whole{}) : Bool}
    & ({V.fit(V.loose(S.Obj{}), default) == V.is_value(default, V.Whole{})
        : Bool}
      & ({V.loose(S.Many{of}) == V.loose(of) : Bool}
        & ({V.loose(S.Opt{of}) == V.loose(of) : Bool}
          & ({V.loose(S.Named{name, of}) == V.loose(of) : Bool}
            & {V.loose(S.Row{name, says, presence, of, rest})
              == Bool.or(V.loose(of), V.loose(rest)) : Bool})))))
