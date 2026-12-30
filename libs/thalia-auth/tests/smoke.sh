#!/usr/bin/env bash
# examples/demo asked with and without a token: that the plugin sees a request's
# headers through thalia and ezhttp's server. Needs clang as CC. Not evidence
# for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend examples/demo/main.bend -o "$dir/demo"
"$dir/demo" 18768 &
demo=$!
trap 'kill $demo; rm -r "$dir"' EXIT
at=http://127.0.0.1:18768
for _ in $(seq 50); do curl -s -m 5 -o "$dir/first" $at/health && break; sleep 0.1; done
# a request's body, its status and how a token is asked for, on a line
asked() {
  want=$1; shift
  got=$(curl -s -m 5 -D "$dir/head" -w ' %{http_code}' "$@")
  how=$(sed -n 's/^www-authenticate: //Ip' "$dir/head" | tr -d '\r')
  [ "$got $how" = "$want" ] || { echo "$*: $got $how, not $want" >&2; exit 1; }
}
good='Authorization: Bearer open-sesame'
none='{"detail":"Not authenticated"} 401 Bearer'
asked '"hello bend" 200 ' -H "$good" $at/greet/bend
asked '"hello bend" 200 ' -H 'authorization: bearer open-sesame' $at/greet/bend
asked '"hello bend" 200 ' -H 'Authorization:   Bearer   open-sesame  ' $at/greet/bend
asked "$none" -H $'Authorization: Bearer\topen-sesame' $at/greet/bend
asked "$none" -H $'Authorization: Bearer \topen-sesame' $at/greet/bend
asked "$none" $at/greet/bend
asked "$none" -H 'Authorization: Basic open-sesame' $at/greet/bend
asked "$none" -H "$good" -H "$good" $at/greet/bend
asked "$none error=\"invalid_token\"" -H 'Authorization: Bearer closed' $at/greet/bend
asked 'true 200 ' $at/health
asked 'true 200 ' "$at/health?deep=1"
# another way to write an open path isn't open, nor is a path that isn't there
asked "$none" $at/healt%68
asked "$none" $at/nowhere
asked "$none" $at/openapi.json
