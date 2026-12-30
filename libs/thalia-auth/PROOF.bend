# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import Base
import ./LAWS.bend as Laws
import ./proofs/DocumentAsksForTheToken.bend as PDocumentAsksForTheToken
import ./proofs/OnlyGoodTokensGoOn.bend as POnlyGoodTokensGoOn
import ./proofs/OpenEntryNamesItsMethod.bend as POpenEntryNamesItsMethod
import ./proofs/TokenIsTheOneShown.bend as PTokenIsTheOneShown
