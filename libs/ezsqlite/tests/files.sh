#!/usr/bin/env bash
# The programs on real files: what they say is in the .txt beside them.
# Needs clang as CC, and BEND_LIBSQLITE unless the system has a libsqlite3.
cd "$(dirname "$0")/.." || exit 1
bad=0
dir=$(mktemp -d)
for main in tests/values tests/edges tests/beside tests/kept tests/closed tests/emptying tests/offloop tests/pool tests/turns tests/wal tests/worker tests/many tests/left tests/strict examples/demo/main; do
  name=${main%/main}
  bend $main.bend -o "$dir/${name##*/}" > "$dir/${name##*/}.log" 2>&1 &
done
wait
for name in values edges beside kept closed emptying offloop pool turns wal many left strict demo; do
  mkdir "$dir/$name.run"
  if (cd "$dir/$name.run" && "$dir/$name" > said.txt) &&
    diff "$dir/$name.run/said.txt" tests/$name.txt; then
    echo "ok      $name"
  else
    echo "FAILED  $name"
    cat "$dir/$name.log"
    bad=1
  fi
done
python3 tests/together.py "$dir/worker" || bad=1
exit $bad
