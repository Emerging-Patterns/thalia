# thalia-log's laws. Each guarantee is one file under laws/, its prose on top
# and its quantified laws under it, proven by the file of the same name under
# proofs/; LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`.
import Base
import ./laws/LineCannotBeForged.bend as LineCannotBeForged
import ./laws/QueryAndHeadersAreNotWritten.bend as QueryAndHeadersAreNotWritten
import ./laws/ReplyIsHandedOn.bend as ReplyIsHandedOn
