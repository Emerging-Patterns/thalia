# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import Base
import ./LAWS.bend as Laws
import ./proofs/AnswersFitTheirShape.bend as PAnswersFitTheirShape
import ./proofs/DocumentHoldsTheRoutes.bend as PDocumentHoldsTheRoutes
import ./proofs/DocumentTellsTheInputs.bend as PDocumentTellsTheInputs
import ./proofs/FirstRouteAnswers.bend as PFirstRouteAnswers
import ./proofs/HandlersGetOnlyWhatFits.bend as PHandlersGetOnlyWhatFits
import ./proofs/HeadIsAnsweredAsGet.bend as PHeadIsAnsweredAsGet
import ./proofs/MissingInputs.bend as PMissingInputs
import ./proofs/NumbersBelowZero.bend as PNumbersBelowZero
import ./proofs/PathInputsAreGiven.bend as PPathInputsAreGiven
import ./proofs/ReadValuesFit.bend as PReadValuesFit
import ./proofs/RecordsFilledByName.bend as PRecordsFilledByName
import ./proofs/StepsStopAtARefusal.bend as PStepsStopAtARefusal
import ./proofs/UnknownMembersRefused.bend as PUnknownMembersRefused
import ./proofs/WrittenValuesReadBack.bend as PWrittenValuesReadBack
import ./proofs/WrongValuesAreTold.bend as PWrongValuesAreTold
