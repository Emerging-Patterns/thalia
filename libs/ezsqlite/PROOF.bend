# The proofs of the laws in LAWS.bend.
import Base
import ./LAWS.bend as Laws
import ./proofs/AnEmptyingWaitsOnlyForRunningSteps.bend as AnEmptyingWaitsOnlyForRunningSteps
import ./proofs/ClosingTakesOneFirst.bend as ClosingTakesOneFirst
import ./proofs/ConstraintsAreToldApart.bend as ConstraintsAreToldApart
import ./proofs/ErrorsHaveTheirReason.bend as ErrorsHaveTheirReason
import ./proofs/OnlyAnEmptyingShutsTheGate.bend as OnlyAnEmptyingShutsTheGate
import ./proofs/ParametersGoByName.bend as ParametersGoByName
import ./proofs/QueriesNameWhatTheyAsk.bend as QueriesNameWhatTheyAsk
import ./proofs/ReadersNeedWal.bend as ReadersNeedWal
import ./proofs/ReadingStepsChangeNothing.bend as ReadingStepsChangeNothing
import ./proofs/RowsReadBack.bend as RowsReadBack
import ./proofs/SlowStepsLeaveAReader.bend as SlowStepsLeaveAReader
import ./proofs/StepsAreWholeOrNothing.bend as StepsAreWholeOrNothing
import ./proofs/StepsStopAtARefusal.bend as StepsStopAtARefusal
import ./proofs/TextsAreCutWhole.bend as TextsAreCutWhole
import ./proofs/TheWalIsBounded.bend as TheWalIsBounded
import ./proofs/UpgradesRunOnceInOrder.bend as UpgradesRunOnceInOrder
