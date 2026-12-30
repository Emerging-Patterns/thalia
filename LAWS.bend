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
import ./laws/AnswersFitTheirShape.bend as AnswersFitTheirShape
import ./laws/BodiesAreObjects.bend as BodiesAreObjects
import ./laws/DocumentHoldsTheRoutes.bend as DocumentHoldsTheRoutes
import ./laws/DocumentTellsTheAnswers.bend as DocumentTellsTheAnswers
import ./laws/DocumentTellsTheInputs.bend as DocumentTellsTheInputs
import ./laws/ErrorsSayWhatIsWrong.bend as ErrorsSayWhatIsWrong
import ./laws/FirstRouteAnswers.bend as FirstRouteAnswers
import ./laws/HandlersGetOnlyWhatFits.bend as HandlersGetOnlyWhatFits
import ./laws/HeadIsAnsweredAsGet.bend as HeadIsAnsweredAsGet
import ./laws/InputsComeFromTheirPlace.bend as InputsComeFromTheirPlace
import ./laws/MissingInputs.bend as MissingInputs
import ./laws/NumbersBelowZero.bend as NumbersBelowZero
import ./laws/PathInputsAreGiven.bend as PathInputsAreGiven
import ./laws/PathsMatchPartByPart.bend as PathsMatchPartByPart
import ./laws/ReadValuesFit.bend as ReadValuesFit
import ./laws/RecordsFilledByName.bend as RecordsFilledByName
import ./laws/SchemasSayTheShapes.bend as SchemasSayTheShapes
import ./laws/StepsStopAtARefusal.bend as StepsStopAtARefusal
import ./laws/TextsAreReadAsNumbers.bend as TextsAreReadAsNumbers
import ./laws/UnknownMembersRefused.bend as UnknownMembersRefused
import ./laws/ValuesAreWrittenAsJson.bend as ValuesAreWrittenAsJson
import ./laws/WrittenValuesReadBack.bend as WrittenValuesReadBack
import ./laws/WrongRoutesDoNotCompile.bend as WrongRoutesDoNotCompile
import ./laws/WrongValuesAreTold.bend as WrongValuesAreTold
