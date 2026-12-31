# thalia-cors's laws. Each guarantee is one file under laws/, its prose on top
# and its quantified laws under it, proven by the file of the same name under
# proofs/; LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`.
import Base
import ./laws/ExposingAddsNames.bend as ExposingAddsNames
import ./laws/OneOfEachHeader.bend as OneOfEachHeader
import ./laws/OwnRepliesCarryTheRules.bend as OwnRepliesCarryTheRules
import ./laws/PreflightsStopHere.bend as PreflightsStopHere
import ./laws/RepliesVaryByOrigin.bend as RepliesVaryByOrigin
import ./laws/StarSendsNoCookies.bend as StarSendsNoCookies
