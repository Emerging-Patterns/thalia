# The reason of a refusal in a word, for what the tests say.
import Base
import ../main.bend as Db

def faults(+refusal: Db.Refusal()) -> String:
  Bool.pick(String, Db.is_full(refusal), "full",
    Bool.pick(String, Db.is_readonly(refusal), "read-only",
      Bool.pick(String, Db.is_io(refusal), "an I/O error",
        Bool.pick(String, Db.is_corrupt(refusal), "corrupt",
          Bool.pick(String, Db.is_closed(refusal), "closed", "other")))))

def reason(+refusal: Db.Refusal()) -> String:
  Bool.pick(String, Db.is_busy(refusal), "busy",
    Bool.pick(String, Db.is_constraint(refusal), "a constraint",
      Bool.pick(String, Db.is_own(refusal), "its own", faults(refusal))))
