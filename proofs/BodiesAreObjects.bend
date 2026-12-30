# proofs of laws/BodiesAreObjects.bend
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import 0xedda8ad76d1b79eddcccc14afc591055/src/check.bend as Check
import ../laws/BodiesAreObjects.bend as Laws
import ../src/input.bend as I

# a body is read as what it is parsed as
law body_parsed:
  for +txt: String
  for +got: Maybe<&2, Value.Json>
  for +parsed: {Json.parse(txt) == got : Maybe<&2, Value.Json>}
  {I.body.read(txt) == I.body.at([Json.str("body")], txt, got)
    : Check.Read<Value.Json>}

def body_parsed(txt, got, parsed):
  Equal.cong(Maybe<&2, Value.Json>, Check.Read<Value.Json>,
    xx => I.body.at([Json.str("body")], txt, xx), Json.parse(txt), got, parsed)

def Laws.not_looked_at(_txt):
  {==}

def Laws.no_body(_name, _names):
  {==}

def Laws.no_json(_name, _names, first, rest, parsed):
  body_parsed(SCon{first, rest}, None{}, parsed)

def Laws.no_object(_name, _names, first, rest, value, parsed, other):
  +at = {Check.At{[Json.str("body")], value} : Check.At}
  %Equal.sym(Check.Read<Value.Json>, I.body.read(SCon{first, rest}),
    I.body.at([Json.str("body")], SCon{first, rest}, Some{value}),
    body_parsed(SCon{first, rest}, Some{value}, parsed)) :
    {_ == Check.Wrong{Check.no.record(at)} : Check.Read<Value.Json>}
  %Equal.sym(Bool, Json.is_obj(value), False{}, other) :
    {Check.after(Value.Json, Bool.pick(List<&2, Value.Json>, _, Nil{},
      Check.no.record(at)), Check.Good{value})
      == Check.Wrong{Check.no.record(at)} : Check.Read<Value.Json>}
  {==}

def Laws.object_read(_name, _names, first, rest, members, parsed):
  body_parsed(SCon{first, rest}, Some{Value.JObj{members}}, parsed)
