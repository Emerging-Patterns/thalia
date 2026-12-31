# thalia-docs's laws. Each guarantee is one file under laws/, its prose on top
# and its quantified laws under it, proven by the file of the same name under
# proofs/; LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`.
import Base
import ./laws/OtherRequestsGoOn.bend as OtherRequestsGoOn
import ./laws/TheDocumentIsKept.bend as TheDocumentIsKept
import ./laws/ThePageAsksBesideItself.bend as ThePageAsksBesideItself
import ./laws/ThePageHoldsNothingOfARequest.bend as ThePageHoldsNothingOfARequest
import ./laws/WhatIsGivenStaysWhereItIsPut.bend as WhatIsGivenStaysWhereItIsPut
