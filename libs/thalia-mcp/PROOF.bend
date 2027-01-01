# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import Base
import ./LAWS.bend as Laws
import ./proofs/CallsGoThroughTheApp.bend as PCallsGoThroughTheApp
import ./proofs/OnlyAuthorizationIsHandedOn.bend as POnlyAuthorizationIsHandedOn
import ./proofs/OnlyChosenRoutesAreTools.bend as POnlyChosenRoutesAreTools
import ./proofs/OtherPathsGoOn.bend as POtherPathsGoOn
import ./proofs/ToolsAreTheDocuments.bend as PToolsAreTheDocuments
