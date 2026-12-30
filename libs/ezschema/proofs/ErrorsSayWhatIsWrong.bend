# proofs of laws/ErrorsSayWhatIsWrong.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import ../laws/ErrorsSayWhatIsWrong.bend as Laws
import ../src/check.bend as Check

def Laws.missing_said(_way, _input):
  {==}

def Laws.no_json_said(_way):
  {==}

def Laws.kind_said(_A, _kind, _says, _way, _input):
  {==}

def Laws.low_said(_A, _bound, _way, _input):
  {==}

def Laws.high_said(_A, _bound, _way, _input):
  {==}

def Laws.names_said(names, txt, way, other):
  +at = {Check.At{way, Json.str(txt)} : Check.At}
  Equal.cong(Bool, Check.Read<String>,
    xx => Check.unless(String, Bool.not(xx),
      _u => Check.none.of(Check.listed(names), at), Check.Good{txt}),
    List.contains(~String, ~String.eq, names, txt), False{}, other)

def Laws.twice_said(way, value):
  {==}
