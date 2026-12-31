#!/usr/bin/env bash
# tests/kept.bend asked for its document, which is closed: a client without the
# token gets a 401 whether it is kept or not, and one with it gets the same
# reply, headers and body, with `prepared` and `document` as without them. So
# does HEAD, a query, another method and another path, the two pages beside
# it, errors of the app's own, and a `prepared` that was refused. Needs clang
# as CC. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend tests/kept.bend -o "$dir/kept"
fail() { echo "$*" >&2; exit 1; }
pids=()
trap 'kill "${pids[@]}"' EXIT
declare -A at
port=18771
for how in no kept refused errors errors-no; do
  "$dir/kept" $port $how &
  pids+=($!)
  at[$how]=http://127.0.0.1:$port
  for _ in $(seq 100); do curl -s -m 5 -o /dev/null "${at[$how]}/" && break; sleep 0.1; done
  kill -0 "${pids[-1]}" || fail "no server: $how"
  port=$((port + 1))
done
token=(-H 'Authorization: Bearer open-sesame')
# the whole reply of one server
said() { local how=$1; shift; curl -s -m 5 -i "${@:2}" "${at[$how]}$1"; }
# that two servers answer the same
alike() {
  local one=$1 two=$2 path=$3; shift 3
  [ "$(said "$one" "$path" "$@" | sha256sum)" = "$(said "$two" "$path" "$@" | sha256sum)" ] \
    || fail "$two is not $one: $path $*"
}
status() { curl -s -m 5 -o /dev/null -w '%{http_code}' "$@"; }
for how in no kept refused errors errors-no; do
  for how_asked in '' -I; do
    [ "$(status $how_asked "${at[$how]}/openapi.json")" = 401 ] \
      || fail "$how: the closed document without a token $how_asked"
  done
  [ "$(status "${at[$how]}/openapi.json?x=1")" = 401 ] || fail "$how: with a query"
  [ "$(status -H 'Authorization: Bearer nope' "${at[$how]}/openapi.json")" = 401 ] \
    || fail "$how: a wrong token"
  [ "$(status "${at[$how]}/docs")" = 200 ] || fail "$how: Scalar"
  [ "$(status "${at[$how]}/swagger")" = 200 ] || fail "$how: Swagger UI"
done
said kept /openapi.json "${token[@]}" | grep -q '"HTTPBearer"' \
  || fail 'the kept document does not ask for the token'
for pair in 'no kept' 'no refused' 'errors-no errors'; do
  read -r one two <<< "$pair"
  alike "$one" "$two" /openapi.json "${token[@]}"
  alike "$one" "$two" /openapi.json -I "${token[@]}"
  alike "$one" "$two" '/openapi.json?x=1' "${token[@]}"
  alike "$one" "$two" /openapi.json -H 'Origin: https://a.example' "${token[@]}"
  alike "$one" "$two" /openapi.json
  alike "$one" "$two" /openapi.json -X POST "${token[@]}"
  alike "$one" "$two" /openapi.json -X DELETE "${token[@]}"
  alike "$one" "$two" /openapi.json/ "${token[@]}"
  alike "$one" "$two" /items/7 "${token[@]}"
  alike "$one" "$two" /items/x "${token[@]}"
  alike "$one" "$two" /docs
  alike "$one" "$two" /swagger
done
