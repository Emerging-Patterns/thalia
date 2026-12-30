# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import Base
import ./LAWS.bend as Laws
import ./proofs/LineCannotBeForged.bend as PLineCannotBeForged
import ./proofs/QueryAndHeadersAreNotWritten.bend as PQueryAndHeadersAreNotWritten
import ./proofs/ReplyIsHandedOn.bend as PReplyIsHandedOn
