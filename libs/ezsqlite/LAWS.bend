# ezsqlite's laws. Each guarantee is one file under laws/, its prose on
# top, proven by the file of the same name under proofs/. The gate: the first
# line `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`.
import Base
import ./laws/AnEmptyingWaitsOnlyForRunningSteps.bend as AnEmptyingWaitsOnlyForRunningSteps
import ./laws/ClosingTakesOneFirst.bend as ClosingTakesOneFirst
import ./laws/ConstraintsAreToldApart.bend as ConstraintsAreToldApart
import ./laws/ErrorsHaveTheirReason.bend as ErrorsHaveTheirReason
import ./laws/OnlyAnEmptyingShutsTheGate.bend as OnlyAnEmptyingShutsTheGate
import ./laws/ParametersGoByName.bend as ParametersGoByName
import ./laws/QueriesNameWhatTheyAsk.bend as QueriesNameWhatTheyAsk
import ./laws/ReadersNeedWal.bend as ReadersNeedWal
import ./laws/ReadingStepsChangeNothing.bend as ReadingStepsChangeNothing
import ./laws/RowsReadBack.bend as RowsReadBack
import ./laws/SlowStepsLeaveAReader.bend as SlowStepsLeaveAReader
import ./laws/StepsAreWholeOrNothing.bend as StepsAreWholeOrNothing
import ./laws/StepsStopAtARefusal.bend as StepsStopAtARefusal
import ./laws/TextsAreCutWhole.bend as TextsAreCutWhole
import ./laws/TheWalIsBounded.bend as TheWalIsBounded
import ./laws/UpgradesRunOnceInOrder.bend as UpgradesRunOnceInOrder
