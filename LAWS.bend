# thalia's laws. Each guarantee is one file under laws/, its prose on top and its
# quantified laws under it, proven by the file of the same name under proofs/;
# LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`. An example is never
# evidence for a guarantee. A guarantee whose prose says "Partly proven" says
# what the rest is.
#
# Trusted, not proved: that ezjson's parse and print are what JSON is, and
# that ezhttp's server gives a request as it came; both have their own laws.
import Base
import ./laws/AllowNamesTheMethods.bend as AllowNamesTheMethods
import ./laws/AnswersFitTheirShape.bend as AnswersFitTheirShape
import ./laws/AskedRouteIsTheOneThatAnswers.bend as AskedRouteIsTheOneThatAnswers
import ./laws/BadTextIsRefused.bend as BadTextIsRefused
import ./laws/BodiesAreObjects.bend as BodiesAreObjects
import ./laws/CookiesAreReadAsSent.bend as CookiesAreReadAsSent
import ./laws/DocumentHoldsTheRoutes.bend as DocumentHoldsTheRoutes
import ./laws/DocumentTellsTheAnswers.bend as DocumentTellsTheAnswers
import ./laws/DocumentTellsTheGroups.bend as DocumentTellsTheGroups
import ./laws/DocumentTellsTheInputs.bend as DocumentTellsTheInputs
import ./laws/ErrorsSayWhatIsWrong.bend as ErrorsSayWhatIsWrong
import ./laws/ErrorsTakeTheAppsShape.bend as ErrorsTakeTheAppsShape
import ./laws/FirstRouteAnswers.bend as FirstRouteAnswers
import ./laws/HandlersGetOnlyWhatFits.bend as HandlersGetOnlyWhatFits
import ./laws/HeadIsAnsweredAsGet.bend as HeadIsAnsweredAsGet
import ./laws/InputsComeFromTheirPlace.bend as InputsComeFromTheirPlace
import ./laws/MissingInputs.bend as MissingInputs
import ./laws/NeedsComeFirst.bend as NeedsComeFirst
import ./laws/OnlyJsonBodiesAreRead.bend as OnlyJsonBodiesAreRead
import ./laws/HandlersHeadersAreSent.bend as HandlersHeadersAreSent
import ./laws/DocumentTellsTheHeaders.bend as DocumentTellsTheHeaders
import ./laws/OnlyJsonIsSent.bend as OnlyJsonIsSent
import ./laws/PathInputsAreGiven.bend as PathInputsAreGiven
import ./laws/PathsMatchPartByPart.bend as PathsMatchPartByPart
import ./laws/PluginsGoAround.bend as PluginsGoAround
import ./laws/RefusalsAreTold.bend as RefusalsAreTold
import ./laws/RepeatedNamesRefused.bend as RepeatedNamesRefused
import ./laws/RepliesFitTheirStatus.bend as RepliesFitTheirStatus
import ./laws/StepsStopAtARefusal.bend as StepsStopAtARefusal
import ./laws/UnknownMembersRefused.bend as UnknownMembersRefused
import ./laws/WalkedBodiesAreRead.bend as WalkedBodiesAreRead
import ./laws/WrongRoutesDoNotCompile.bend as WrongRoutesDoNotCompile
