# What the laws say of a status.
import Base

# whether a reply can end with this status: 200 to 599
def is_final(+status: U32) -> Bool:
  Bool.and(U32.is_ge(status, 200), U32.is_lt(status, 600))

# whether HTTP gives a reply of this status no body: 204, 205 and 304
def is_bodiless(+status: U32) -> Bool:
  Bool.or(U32.is_eq(status, 204),
    Bool.or(U32.is_eq(status, 205), U32.is_eq(status, 304)))
