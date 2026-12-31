# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import Base
import ./LAWS.bend as Laws
import ./proofs/AllowNamesTheMethods.bend as PAllowNamesTheMethods
import ./proofs/AnswersFitTheirShape.bend as PAnswersFitTheirShape
import ./proofs/AskedRouteIsTheOneThatAnswers.bend as PAskedRouteIsTheOneThatAnswers
import ./proofs/BadTextIsRefused.bend as PBadTextIsRefused
import ./proofs/BodiesAreObjects.bend as PBodiesAreObjects
import ./proofs/CookiesAreReadAsSent.bend as PCookiesAreReadAsSent
import ./proofs/DocumentHoldsTheRoutes.bend as PDocumentHoldsTheRoutes
import ./proofs/DocumentTellsTheAnswers.bend as PDocumentTellsTheAnswers
import ./proofs/DocumentTellsTheGroups.bend as PDocumentTellsTheGroups
import ./proofs/DocumentTellsTheInputs.bend as PDocumentTellsTheInputs
import ./proofs/ErrorsSayWhatIsWrong.bend as PErrorsSayWhatIsWrong
import ./proofs/ErrorsTakeTheAppsShape.bend as PErrorsTakeTheAppsShape
import ./proofs/FirstRouteAnswers.bend as PFirstRouteAnswers
import ./proofs/HandlersGetOnlyWhatFits.bend as PHandlersGetOnlyWhatFits
import ./proofs/HeadIsAnsweredAsGet.bend as PHeadIsAnsweredAsGet
import ./proofs/InputsComeFromTheirPlace.bend as PInputsComeFromTheirPlace
import ./proofs/MissingInputs.bend as PMissingInputs
import ./proofs/NeedsComeFirst.bend as PNeedsComeFirst
import ./proofs/OnlyJsonBodiesAreRead.bend as POnlyJsonBodiesAreRead
import ./proofs/HandlersHeadersAreSent.bend as PHandlersHeadersAreSent
import ./proofs/DocumentTellsTheHeaders.bend as PDocumentTellsTheHeaders
import ./proofs/OnlyJsonIsSent.bend as POnlyJsonIsSent
import ./proofs/PathInputsAreGiven.bend as PPathInputsAreGiven
import ./proofs/PathsMatchPartByPart.bend as PPathsMatchPartByPart
import ./proofs/PluginsGoAround.bend as PPluginsGoAround
import ./proofs/RefusalsAreTold.bend as PRefusalsAreTold
import ./proofs/RepeatedNamesRefused.bend as PRepeatedNamesRefused
import ./proofs/RepliesFitTheirStatus.bend as PRepliesFitTheirStatus
import ./proofs/StepsStopAtARefusal.bend as PStepsStopAtARefusal
import ./proofs/UnknownMembersRefused.bend as PUnknownMembersRefused
import ./proofs/WalkedBodiesAreRead.bend as PWalkedBodiesAreRead
import ./proofs/WrongRoutesDoNotCompile.bend as PWrongRoutesDoNotCompile
