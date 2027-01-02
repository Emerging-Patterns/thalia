#!/usr/bin/env bash
# The programs on real files: what they say is in the .txt beside them.
# Needs clang as CC, and BEND_LIBSQLITE unless the system has a libsqlite3.
cd "$(dirname "$0")/.." || exit 1
bad=0
dir=$(mktemp -d)
for main in tests/values tests/edges tests/faults tests/constraints tests/beside tests/kept tests/closed tests/emptying tests/waited tests/offloop tests/pool tests/turns tests/wal tests/worker tests/many tests/left tests/strict examples/demo/main; do
  # four at a time: all at once they need 13 GB, and a runner of GitHub's has 16
  while [ "$(jobs -rp | wc -l)" -ge 4 ]; do wait -n; done
  name=${main%/main}
  bend $main.bend -o "$dir/${name##*/}" > "$dir/${name##*/}.log" 2>&1 &
done
wait
for name in values edges faults constraints beside kept closed emptying waited offloop pool turns wal many left strict demo; do
  mkdir "$dir/$name.run"
  # a file that is no database, for tests/faults.bend
  [ $name != faults ] || printf 'not a database %.0s' {1..100} > "$dir/$name.run/other.db"
  if (cd "$dir/$name.run" && "$dir/$name" > said.txt) &&
    diff "$dir/$name.run/said.txt" tests/$name.txt; then
    echo "ok      $name"
  else
    echo "FAILED  $name"
    cat "$dir/$name.log"
    bad=1
  fi
done
# a file that doesn't open ends the demo with 1
printf 'not a database %.0s' {1..100} > "$dir/other.db"
status=0
"$dir/demo" "$dir/other.db" > "$dir/other.txt" 2>&1 || status=$?
if [ $status = 1 ] && grep -qx 'not open: database: file is not a database' "$dir/other.txt"; then
  echo "ok      demo on no database"
else
  echo "FAILED  demo on no database: $status"
  cat "$dir/other.txt"
  bad=1
fi
python3 tests/together.py "$dir/worker" || bad=1
exit $bad
