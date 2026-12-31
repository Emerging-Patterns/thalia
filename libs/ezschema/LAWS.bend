# ezschema's laws. Each guarantee is one file under laws/, its prose on top and
# its quantified laws under it, proven by the file of the same name under
# proofs/; LAWS.bend and PROOF.bend only import them. The gate: the first line
# `bend PROOF.bend` prints is exactly `ALL PROOFS CHECK`. An example is never
# evidence for a guarantee. A guarantee whose prose says "Partly proven" says
# what the rest is.
#
# Trusted, not proved: that ezjson's parse and print are what JSON is, which its
# own laws say.
import ./laws/RepeatedNamesAreRefused.bend as RepeatedNamesAreRefused
import Base
import ./laws/ErrorsSayWhatIsWrong.bend as ErrorsSayWhatIsWrong
import ./laws/LeftOutIsNotNull.bend as LeftOutIsNotNull
import ./laws/LongNumbersAreWhole.bend as LongNumbersAreWhole
import ./laws/MapsTakeAnyNames.bend as MapsTakeAnyNames
import ./laws/MissingFields.bend as MissingFields
import ./laws/NamesComeOnce.bend as NamesComeOnce
import ./laws/NumbersBelowZero.bend as NumbersBelowZero
import ./laws/QuickReadingIsReading.bend as QuickReadingIsReading
import ./laws/ReadValuesFit.bend as ReadValuesFit
import ./laws/RecordsFilledByName.bend as RecordsFilledByName
import ./laws/SchemasSayTheShapes.bend as SchemasSayTheShapes
import ./laws/StrictRecordsRefuseOthers.bend as StrictRecordsRefuseOthers
import ./laws/SureShapesReadBack.bend as SureShapesReadBack
import ./laws/TextsAreParsed.bend as TextsAreParsed
import ./laws/TextsAreReadAsNumbers.bend as TextsAreReadAsNumbers
import ./laws/ValuesAreWrittenAsJson.bend as ValuesAreWrittenAsJson
import ./laws/WalkedIsReading.bend as WalkedIsReading
import ./laws/WrittenValuesReadBack.bend as WrittenValuesReadBack
import ./laws/WrongValuesAreTold.bend as WrongValuesAreTold
import ./laws/TextsFitTheirForm.bend as TextsFitTheirForm
import ./laws/DateTimesAreRfc3339.bend as DateTimesAreRfc3339
