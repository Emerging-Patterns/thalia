# thalia-auth's laws. Each guarantee is one file under laws/, its prose on top
# and its quantified laws under it, proven by the file of the same name under
# proofs/; LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`.
import Base
import ./laws/DocumentAsksByRoute.bend as DocumentAsksByRoute
import ./laws/DocumentAsksForTheToken.bend as DocumentAsksForTheToken
import ./laws/OnlyGoodTokensGoOn.bend as OnlyGoodTokensGoOn
import ./laws/OnlyListedRoutesAreOpen.bend as OnlyListedRoutesAreOpen
import ./laws/OpenEntryNamesItsMethod.bend as OpenEntryNamesItsMethod
import ./laws/RefusalBodyIsTheApps.bend as RefusalBodyIsTheApps
import ./laws/TokenIsTheOneShown.bend as TokenIsTheOneShown
