#!/usr/bin/env bash
# examples/demo asked as a browser asks it: that the plugin sees a request's
# headers through thalia and ezhttp's server. Needs clang as CC. Not evidence
# for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend examples/demo/main.bend -o "$dir/demo"
"$dir/demo" 18767 &
demo=$!
trap 'kill $demo; rm -r "$dir"' EXIT
at=http://127.0.0.1:18767/greet/bend
for _ in $(seq 50); do curl -s -m 5 -o "$dir/first" $at && break; sleep 0.1; done
# a request's status, its header for origins and its body, on a line
asked() {
  want=$1; shift
  got=$(curl -s -m 5 -D "$dir/head" -w ' %{http_code}' "$@")
  origin=$(sed -n 's/^access-control-allow-origin: //Ip' "$dir/head" | tr -d '\r')
  [ "$got $origin" = "$want" ] || { echo "$*: $got $origin, not $want" >&2; exit 1; }
}
asked '"hello bend" 200 https://app.example' -H 'Origin: https://app.example' $at
asked '"hello bend" 200 ' -H 'Origin: https://other.example' $at
asked '"hello bend" 200 ' $at
asked ' 200 https://app.example' -X OPTIONS -H 'Origin: https://app.example' \
  -H 'Access-Control-Request-Method: GET' $at
asked ' 400 ' -X OPTIONS -H 'Origin: https://other.example' \
  -H 'Access-Control-Request-Method: GET' $at
asked '{"detail":"Method Not Allowed"} 405 https://app.example' -X OPTIONS \
  -H 'Origin: https://app.example' $at
# for caches: a reply without the headers says that it varies too
asked '"hello bend" 200 ' $at
grep -qi '^vary: origin' "$dir/head" || { echo 'no Vary without an Origin' >&2; exit 1; }
