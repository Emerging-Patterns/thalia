# proofs of laws/MapsTakeAnyNames.bend
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/MapsTakeAnyNames.bend as Laws
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/dict.bend as Dict
import ../src/facts/dict.bend as Facts
import ../src/facts/map.bend as Map

def Laws.sets_compare(members):
  Facts.twice.spec(members)

def Laws.once_none(members, once):
  Facts.seconds.none(members, once)

def Laws.none_once(members, none):
  Facts.seconds.once(members, none)

def Laws.map_tells(of, way, value, object):
  Map.tells(of, way, value, object)

def Laws.not_object(of, way, value, other):
  Map.not_object(of, way, value, other)

def Laws.read_once(of, way, value, got, read):
  Map.read_once(of, way, value, got, read)
