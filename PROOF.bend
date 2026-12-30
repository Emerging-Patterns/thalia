# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import Base
import ./LAWS.bend as Laws
import ./proofs/AnswersFitTheirShape.bend as PAnswersFitTheirShape
import ./proofs/BodiesAreObjects.bend as PBodiesAreObjects
import ./proofs/DocumentHoldsTheRoutes.bend as PDocumentHoldsTheRoutes
import ./proofs/DocumentTellsTheAnswers.bend as PDocumentTellsTheAnswers
import ./proofs/DocumentTellsTheInputs.bend as PDocumentTellsTheInputs
import ./proofs/ErrorsSayWhatIsWrong.bend as PErrorsSayWhatIsWrong
import ./proofs/FirstRouteAnswers.bend as PFirstRouteAnswers
import ./proofs/HandlersGetOnlyWhatFits.bend as PHandlersGetOnlyWhatFits
import ./proofs/HeadIsAnsweredAsGet.bend as PHeadIsAnsweredAsGet
import ./proofs/InputsComeFromTheirPlace.bend as PInputsComeFromTheirPlace
import ./proofs/MissingInputs.bend as PMissingInputs
import ./proofs/NumbersBelowZero.bend as PNumbersBelowZero
import ./proofs/PathInputsAreGiven.bend as PPathInputsAreGiven
import ./proofs/PathsMatchPartByPart.bend as PPathsMatchPartByPart
import ./proofs/ReadValuesFit.bend as PReadValuesFit
import ./proofs/RecordsFilledByName.bend as PRecordsFilledByName
import ./proofs/SchemasSayTheShapes.bend as PSchemasSayTheShapes
import ./proofs/StepsStopAtARefusal.bend as PStepsStopAtARefusal
import ./proofs/TextsAreReadAsNumbers.bend as PTextsAreReadAsNumbers
import ./proofs/UnknownMembersRefused.bend as PUnknownMembersRefused
import ./proofs/ValuesAreWrittenAsJson.bend as PValuesAreWrittenAsJson
import ./proofs/WrittenValuesReadBack.bend as PWrittenValuesReadBack
import ./proofs/WrongRoutesDoNotCompile.bend as PWrongRoutesDoNotCompile
import ./proofs/WrongValuesAreTold.bend as PWrongValuesAreTold
