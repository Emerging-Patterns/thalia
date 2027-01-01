# Which operations of the document are tools: all of them, only those named, or
# all but those named. A name is the tool's, as ezmcp gives it: the route's id,
# with each character but letters, digits, `_` and `-` as `_` (ezmcp's
# laws/ToolNamesFromOperations.bend). The tools are exactly the chosen
# operations, in the document's order, each as it was. A call of one of them is
# looked up as among all the operations, and a call of any other is refused as an
# unknown tool, so a route that is left out can't be called by who knows its
# name.
#
# A name that no operation has is not passed over: the first such is found, and
# then there are no tools at all (laws/ToolsAreTheDocuments.bend). So a name
# written wrong neither hides a route nor shows one without a word.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ezmcp@0.22.0.0/src/openapi.bend as Openapi
import ezmcp@0.22.0.0/src/rpc.bend as Rpc
import ../src/tools.bend as Tools

# LAW: every name is chosen when none is named
law all_are_chosen:
  for +name: String
  {Tools.is_chosen(Tools.All{}, name) == True{} : Bool}

# LAW: only those named
law only_the_named:
  for +names: List<&2, String>
  for +name: String
  {Tools.is_chosen(Tools.Only{names}, name) == Openapi.taken(names, name) : Bool}

# LAW: all but those named
law all_but_the_named:
  for +names: List<&2, String>
  for +name: String
  {Tools.is_chosen(Tools.But{names}, name)
    == Bool.not(Openapi.taken(names, name)) : Bool}

# LAW: no operations give no tools
law none_of_none:
  for +which: Tools.Which
  {Tools.chosen(which, []) == [] : List<&2, Openapi.Op>}

# LAW: a chosen operation is there, as it was, before the rest
law a_chosen_one_is_there:
  for +which: Tools.Which
  for +one: Openapi.Op
  for +rest: List<&2, Openapi.Op>
  for +yes: {Tools.is_chosen(which, Openapi.name(one)) == True{} : Bool}
  {Tools.chosen(which, one <> rest) == one <> Tools.chosen(which, rest)
    : List<&2, Openapi.Op>}

# LAW: another is not
law another_is_not:
  for +which: Tools.Which
  for +one: Openapi.Op
  for +rest: List<&2, Openapi.Op>
  for +no: {Tools.is_chosen(which, Openapi.name(one)) == False{} : Bool}
  {Tools.chosen(which, one <> rest) == Tools.chosen(which, rest)
    : List<&2, Openapi.Op>}

# LAW: a chosen tool is found as among all the operations
law a_chosen_tool_is_found:
  for +which: Tools.Which
  for +ops: List<&2, Openapi.Op>
  for +name: String
  for +yes: {Tools.is_chosen(which, name) == True{} : Bool}
  {Openapi.find(Tools.chosen(which, ops), name) == Openapi.find(ops, name)
    : Maybe<&2, Openapi.Op>}

# LAW: a call of any other is refused, whatever its arguments
law another_tool_is_unknown:
  for +which: Tools.Which
  for +ops: List<&2, Openapi.Op>
  for +name: String
  for +args: Value.Json
  for +no: {Tools.is_chosen(which, name) == False{} : Bool}
  {Openapi.plan(Tools.chosen(which, ops), name, args)
    == Openapi.Refused{Rpc.Err{Rpc.InvalidParams{}, "Unknown tool: " ++ name}}
    : Openapi.Plan}

# LAW: with none named, no name is missing
law all_miss_none:
  for +ops: List<&2, Openapi.Op>
  {Tools.absent(Tools.All{}, ops) == None{} : Maybe<&2, String>}

# LAW: the names of `Only` are all looked for
law only_looks_for_its_names:
  for +names: List<&2, String>
  for +ops: List<&2, Openapi.Op>
  {Tools.absent(Tools.Only{names}, ops)
    == Tools.missing(names, Openapi.names(ops)) : Maybe<&2, String>}

# LAW: and so are those of `But`
law but_looks_for_its_names:
  for +names: List<&2, String>
  for +ops: List<&2, Openapi.Op>
  {Tools.absent(Tools.But{names}, ops)
    == Tools.missing(names, Openapi.names(ops)) : Maybe<&2, String>}

# LAW: nothing is missing of no names
law none_is_missing:
  for +there: List<&2, String>
  {Tools.missing([], there) == None{} : Maybe<&2, String>}

# LAW: a name that is there is passed
law one_there_is_passed:
  for +name: String
  for +rest: List<&2, String>
  for +there: List<&2, String>
  for +has: {Openapi.taken(there, name) == True{} : Bool}
  {Tools.missing(name <> rest, there) == Tools.missing(rest, there)
    : Maybe<&2, String>}

# LAW: the first that isn't is the one told
law the_first_missing_is_told:
  for +name: String
  for +rest: List<&2, String>
  for +there: List<&2, String>
  for +lacks: {Openapi.taken(there, name) == False{} : Bool}
  {Tools.missing(name <> rest, there) == Some{name} : Maybe<&2, String>}
