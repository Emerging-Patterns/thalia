# thalia-auth's laws. Each guarantee is one file under laws/, its prose on top
# and its quantified laws under it, proven by the file of the same name under
# proofs/; LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`.
import Base
import ./laws/DocumentAsksForTheToken.bend as DocumentAsksForTheToken
import ./laws/OnlyGoodTokensGoOn.bend as OnlyGoodTokensGoOn
import ./laws/OpenEntryNamesItsMethod.bend as OpenEntryNamesItsMethod
import ./laws/TokenIsTheOneShown.bend as TokenIsTheOneShown
