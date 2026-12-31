# The proofs: proofs/<name>.bend proves laws/<name>.bend. The gate:
# `bend PROOF.bend` prints exactly `ALL PROOFS CHECK` as its first line.
import ./proofs/RepeatedNamesAreRefused.bend as PRepeatedNamesAreRefused
import Base
import ./LAWS.bend as Laws
import ./proofs/ErrorsSayWhatIsWrong.bend as PErrorsSayWhatIsWrong
import ./proofs/LeftOutIsNotNull.bend as PLeftOutIsNotNull
import ./proofs/LongNumbersAreWhole.bend as PLongNumbersAreWhole
import ./proofs/MapsTakeAnyNames.bend as PMapsTakeAnyNames
import ./proofs/MissingFields.bend as PMissingFields
import ./proofs/NamesComeOnce.bend as PNamesComeOnce
import ./proofs/NumbersBelowZero.bend as PNumbersBelowZero
import ./proofs/QuickReadingIsReading.bend as PQuickReadingIsReading
import ./proofs/ReadValuesFit.bend as PReadValuesFit
import ./proofs/RecordsFilledByName.bend as PRecordsFilledByName
import ./proofs/SchemasSayTheShapes.bend as PSchemasSayTheShapes
import ./proofs/StrictRecordsRefuseOthers.bend as PStrictRecordsRefuseOthers
import ./proofs/SureShapesReadBack.bend as PSureShapesReadBack
import ./proofs/TextsAreParsed.bend as PTextsAreParsed
import ./proofs/TextsAreReadAsNumbers.bend as PTextsAreReadAsNumbers
import ./proofs/ValuesAreWrittenAsJson.bend as PValuesAreWrittenAsJson
import ./proofs/WalkedIsReading.bend as PWalkedIsReading
import ./proofs/WrittenValuesReadBack.bend as PWrittenValuesReadBack
import ./proofs/WrongValuesAreTold.bend as PWrongValuesAreTold
import ./proofs/TextsFitTheirForm.bend as PTextsFitTheirForm
import ./proofs/DateTimesAreRfc3339.bend as PDateTimesAreRfc3339
