# proofs of laws/TextsFitTheirForm.bend
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/TextsFitTheirForm.bend as Laws
import ../src/check.bend as Check
import ../src/form.bend as Form
import ../src/number.bend as N
import ../src/facts/leaves.bend as Leaves

def Laws.length_within(text, low, high):
  {==}

def Laws.fits_read(form, text, way, fits):
  Leaves.formed_good(form, text, Check.At{way, Json.str(text)}, fits)

def Laws.short_told(text, low, high, way, short):
  %Equal.sym(Bool, Form.short(text, low), True{}, short) :
    {Check.unless(String, _, _u => Check.length("string_too_short", "least", "min_length", low, text,
        Check.At{way, Json.str(text)}), Check.unless(String, Form.long(text, high),
      _u => Check.length("string_too_long", "most", "max_length", high, text, Check.At{way, Json.str(text)}),
      Check.Good{text}))
    == Check.Wrong{[Check.wrong("string_too_short", way,
      "String should have at least " ++ N.digits(low) ++ Check.characters(low), Json.str(text),
      [("ctx", Json.obj([("min_length", Json.num(N.digits(low)))]))])]} : Check.Read<String>}
  {==}

def Laws.long_told(text, low, high, way, enough, long):
  %Equal.sym(Bool, Form.short(text, low), False{}, enough) :
    {Check.unless(String, _, _u => Check.length("string_too_short", "least", "min_length", low, text,
        Check.At{way, Json.str(text)}), Check.unless(String, Form.long(text, high),
      _u => Check.length("string_too_long", "most", "max_length", high, text, Check.At{way, Json.str(text)}),
      Check.Good{text}))
    == Check.Wrong{[Check.wrong("string_too_long", way,
      "String should have at most " ++ N.digits(high) ++ Check.characters(high), Json.str(text),
      [("ctx", Json.obj([("max_length", Json.num(N.digits(high)))]))])]} : Check.Read<String>}
  %Equal.sym(Bool, Form.long(text, high), True{}, long) :
    {Check.unless(String, _, _u => Check.length("string_too_long", "most", "max_length", high, text,
        Check.At{way, Json.str(text)}), Check.Good{text})
    == Check.Wrong{[Check.wrong("string_too_long", way,
      "String should have at most " ++ N.digits(high) ++ Check.characters(high), Json.str(text),
      [("ctx", Json.obj([("max_length", Json.num(N.digits(high)))]))])]} : Check.Read<String>}
  {==}

def Laws.no_date_time_told(text, way, not):
  %Equal.sym(Bool, Form.date_time(text), False{}, not) :
    {Check.unless(String, Bool.not(_), _u => Check.refuse(String, "datetime_parsing",
        "a valid datetime, in RFC 3339 form", Check.At{way, Json.str(text)}), Check.Good{text})
    == Check.Wrong{[Check.wrong("datetime_parsing", way, "Input should be a valid datetime, in RFC 3339 form",
      Json.str(text), Nil{})]} : Check.Read<String>}
  {==}

def Laws.no_text_told(form, way, json, no):
  %Equal.sym(Maybe<&2, String>, Json.as_str(json), None{}, no) :
    {Check.formed.on(form, _, Check.At{way, json})
    == Check.Wrong{[Check.wrong("string_type", way, "Input should be a valid string", json, Nil{})]}
    : Check.Read<String>}
  {==}
