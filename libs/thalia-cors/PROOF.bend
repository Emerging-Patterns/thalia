# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import Base
import ./LAWS.bend as Laws
import ./proofs/ExposingAddsNames.bend as PExposingAddsNames
import ./proofs/OneOfEachHeader.bend as POneOfEachHeader
import ./proofs/OwnRepliesCarryTheRules.bend as POwnRepliesCarryTheRules
import ./proofs/PreflightsStopHere.bend as PPreflightsStopHere
import ./proofs/RepliesVaryByOrigin.bend as PRepliesVaryByOrigin
import ./proofs/StarSendsNoCookies.bend as PStarSendsNoCookies
