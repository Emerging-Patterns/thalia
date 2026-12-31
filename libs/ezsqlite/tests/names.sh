#!/usr/bin/env bash
# The reference says that shapes and fields are ezschema's, under the same
# names: every def of ezschema's entry that comes before its writing, reading
# and schemas is a def of ezsqlite's entry too, and is made of ezschema's.
cd "$(dirname "$0")/.." || exit 1
theirs=$(sed -n '/^# --- writing ---$/q; s/^def \([^(]*\)(.*/\1/p' ../ezschema/main.bend)
[ "$(wc -w <<< "$theirs")" -ge 30 ] || { echo "FAILED  ezschema's names weren't found"; exit 1; }
bad=0
for name in $theirs; do
  # the whole def: from its first line to the blank line after it
  body=$(awk -v head="def $name(" 'index($0, head) == 1 { on = 1 } on && !NF { exit } on' main.bend)
  if ! grep -qF -- "E.$name" <<< "$body"; then
    echo "FAILED  no $name, ezschema's $name"
    bad=1
  fi
done
[ "$bad" = 0 ] && echo "ok      $(wc -w <<< "$theirs") names of ezschema's"
exit $bad
