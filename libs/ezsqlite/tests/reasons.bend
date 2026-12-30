# The reason of a refusal in a word, for what the tests say.
import Base
import ../main.bend as Db

def reason(+refusal: Db.Refusal()) -> String:
  Bool.pick(String, Db.is_busy(refusal), "busy",
    Bool.pick(String, Db.is_constraint(refusal), "a constraint",
      Bool.pick(String, Db.is_own(refusal), "its own", "other")))
