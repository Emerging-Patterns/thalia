# thalia-mcp's laws. Each guarantee is one file under laws/, its prose on top
# and its quantified laws under it, proven by the file of the same name under
# proofs/; LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`.
import Base
import ./laws/CallsGoThroughTheApp.bend as CallsGoThroughTheApp
import ./laws/OnlyAuthorizationIsHandedOn.bend as OnlyAuthorizationIsHandedOn
import ./laws/OnlyChosenRoutesAreTools.bend as OnlyChosenRoutesAreTools
import ./laws/OtherPathsGoOn.bend as OtherPathsGoOn
import ./laws/ToolsAreTheDocuments.bend as ToolsAreTheDocuments
