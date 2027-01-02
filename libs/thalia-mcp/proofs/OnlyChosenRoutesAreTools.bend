# proofs of laws/OnlyChosenRoutesAreTools.bend
import Base
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/bools.bend as Bools
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/text.bend as Text
import ezmcp@0.22.0.0/src/openapi.bend as Openapi
import ezmcp@0.22.0.0/src/rpc.bend as Rpc
import ../laws/OnlyChosenRoutesAreTools.bend as Laws
import ../src/tools.bend as Tools

def Laws.all_are_chosen(name):
  {==}

def Laws.only_the_named(names, name):
  {==}

def Laws.all_but_the_named(names, name):
  {==}

def Laws.none_of_none(which):
  {==}

def Laws.a_chosen_one_is_there(which, one, rest, yes):
  %Equal.sym(Bool, Tools.is_chosen(which, Openapi.name(one)), True{}, yes)
    : {Tools.chosen.at(_, one, Tools.chosen(which, rest)) == one <> Tools.chosen(which, rest)
      : List<&2, Openapi.Op>}
  {==}

def Laws.another_is_not(which, one, rest, no):
  %Equal.sym(Bool, Tools.is_chosen(which, Openapi.name(one)), False{}, no)
    : {Tools.chosen.at(_, one, Tools.chosen(which, rest)) == Tools.chosen(which, rest)
      : List<&2, Openapi.Op>}
  {==}

# no flag is its own opposite
law no_own_opposite:
  for +flag: Bool
  for +same: {flag == Bool.not(flag) : Bool}
  Empty

def no_own_opposite(flag, same):
  match flag:
    case True{}:
      Bools.absurd(same)
    case False{}:
      Bools.impossible(same)

# a name that is chosen and one that isn't are two
law two_names:
  for +which: Tools.Which
  for +one: String
  for +two: String
  for +same: Bool
  for +here: {String.eq(one, two) == same : Bool}
  for +apart: {Tools.is_chosen(which, one) == Bool.not(Tools.is_chosen(which, two)) : Bool}
  {same == False{} : Bool}

def two_names(which, one, two, same, here, apart):
  match same:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no_own_opposite(Tools.is_chosen(which, two),
        Equal.trans(Bool, Tools.is_chosen(which, two), Tools.is_chosen(which, one),
          Bool.not(Tools.is_chosen(which, two)),
          Equal.cong(String, Bool, xx => Tools.is_chosen(which, xx), two, one,
            Equal.sym(String, one, two, Text.text_equal(one, two, here))),
          apart)))

# what an operation more does to a search for a chosen name
law found_after:
  for +which: Tools.Which
  for +one: Openapi.Op
  for +rest: List<&2, Openapi.Op>
  for +name: String
  for +here: Bool
  for +is_here: {Tools.is_chosen(which, Openapi.name(one)) == here : Bool}
  for +yes: {Tools.is_chosen(which, name) == True{} : Bool}
  for +ih: {Openapi.find(Tools.chosen(which, rest), name) == Openapi.find(rest, name)
    : Maybe<&2, Openapi.Op>}
  {Openapi.find(Tools.chosen.at(here, one, Tools.chosen(which, rest)), name)
    == Openapi.find(one <> rest, name) : Maybe<&2, Openapi.Op>}

def found_after(which, one, rest, name, here, is_here, yes, ih):
  match here:
    case True{}:
      Equal.cong(Maybe<&2, Openapi.Op>, Maybe<&2, Openapi.Op>,
        xx => Openapi.find.at(String.eq(Openapi.name(one), name), one, xx),
        Openapi.find(Tools.chosen(which, rest), name), Openapi.find(rest, name), ih)
    case False{}:
      %Equal.sym(Bool, String.eq(Openapi.name(one), name), False{},
          two_names(which, Openapi.name(one), name, String.eq(Openapi.name(one), name), {==},
            Equal.trans(Bool, Tools.is_chosen(which, Openapi.name(one)), False{},
              Bool.not(Tools.is_chosen(which, name)), is_here,
              Equal.cong(Bool, Bool, xx => Bool.not(xx), True{}, Tools.is_chosen(which, name),
                Equal.sym(Bool, Tools.is_chosen(which, name), True{}, yes)))))
        : {Openapi.find(Tools.chosen(which, rest), name)
          == Openapi.find.at(_, one, Openapi.find(rest, name)) : Maybe<&2, Openapi.Op>}
      ih

def Laws.a_chosen_tool_is_found(which, ops, name, yes):
  match ops:
    case []:
      {==}
    case +one <> +rest:
      found_after(which, one, rest, name, Tools.is_chosen(which, Openapi.name(one)), {==}, yes,
        Laws.a_chosen_tool_is_found(which, rest, name, yes))

# and to a search for one that isn't
law lost_after:
  for +which: Tools.Which
  for +one: Openapi.Op
  for +rest: List<&2, Openapi.Op>
  for +name: String
  for +here: Bool
  for +is_here: {Tools.is_chosen(which, Openapi.name(one)) == here : Bool}
  for +no: {Tools.is_chosen(which, name) == False{} : Bool}
  for +ih: {Openapi.find(Tools.chosen(which, rest), name) == None{} : Maybe<&2, Openapi.Op>}
  {Openapi.find(Tools.chosen.at(here, one, Tools.chosen(which, rest)), name) == None{}
    : Maybe<&2, Openapi.Op>}

def lost_after(which, one, rest, name, here, is_here, no, ih):
  match here:
    case True{}:
      %Equal.sym(Bool, String.eq(Openapi.name(one), name), False{},
          two_names(which, Openapi.name(one), name, String.eq(Openapi.name(one), name), {==},
            Equal.trans(Bool, Tools.is_chosen(which, Openapi.name(one)), True{},
              Bool.not(Tools.is_chosen(which, name)), is_here,
              Equal.cong(Bool, Bool, xx => Bool.not(xx), False{}, Tools.is_chosen(which, name),
                Equal.sym(Bool, Tools.is_chosen(which, name), False{}, no)))))
        : {Openapi.find.at(_, one, Openapi.find(Tools.chosen(which, rest), name)) == None{}
          : Maybe<&2, Openapi.Op>}
      ih
    case False{}:
      ih

# a name that isn't chosen is none of the tools'
law none_found:
  for +which: Tools.Which
  for +ops: List<&2, Openapi.Op>
  for +name: String
  for +no: {Tools.is_chosen(which, name) == False{} : Bool}
  {Openapi.find(Tools.chosen(which, ops), name) == None{} : Maybe<&2, Openapi.Op>}

def none_found(which, ops, name, no):
  match ops:
    case []:
      {==}
    case +one <> +rest:
      lost_after(which, one, rest, name, Tools.is_chosen(which, Openapi.name(one)), {==}, no,
        none_found(which, rest, name, no))

def Laws.another_tool_is_unknown(which, ops, name, args, no):
  %Equal.sym(Maybe<&2, Openapi.Op>, Openapi.find(Tools.chosen(which, ops), name), None{},
      none_found(which, ops, name, no))
    : {Openapi.plan.found(name, args, _)
      == Openapi.Refused{Rpc.Err{Rpc.InvalidParams{}, "Unknown tool: " ++ name}} : Openapi.Plan}
  {==}

def Laws.all_miss_none(ops):
  {==}

def Laws.only_looks_for_its_names(names, ops):
  {==}

def Laws.but_looks_for_its_names(names, ops):
  {==}

def Laws.none_is_missing(there):
  {==}

def Laws.one_there_is_passed(name, rest, there, has):
  %Equal.sym(Bool, Openapi.taken(there, name), True{}, has)
    : {Tools.missing.at(_, name, Tools.missing(rest, there)) == Tools.missing(rest, there)
      : Maybe<&2, String>}
  {==}

def Laws.the_first_missing_is_told(name, rest, there, lacks):
  %Equal.sym(Bool, Openapi.taken(there, name), False{}, lacks)
    : {Tools.missing.at(_, name, Tools.missing(rest, there)) == Some{name} : Maybe<&2, String>}
  {==}
