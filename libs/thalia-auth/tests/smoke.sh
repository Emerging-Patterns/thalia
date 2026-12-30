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
# "GET /notes" opens that method and HEAD, and no other
asked '"a note" 200 ' $at/notes
asked "$none" -X POST $at/notes
asked 'true 200 ' -X POST -H "$good" $at/notes
asked "$none" -X DELETE $at/notes
asked "$none" -X PUT $at/notes
asked "$none" -X OPTIONS $at/notes
asked "$none" -X get $at/notes
[ "$(curl -s -m 5 -I -o "$dir/body" -w '%{http_code}' $at/notes)" = 200 ]
# an entry without a method opens every method: the router answers, not the
# plugin
[ "$(curl -s -m 5 -X POST -o "$dir/body" -w '%{http_code}' $at/health)" = 405 ]
# the preflight of the POST is thalia-cors's to answer
[ "$(curl -s -m 5 -X OPTIONS -H 'Origin: https://app.example' \
  -H 'Access-Control-Request-Method: POST' -D "$dir/head" -o "$dir/body" \
  -w '%{http_code}' $at/notes)" = 200 ]
grep -qi '^access-control-allow-origin: https://app.example' "$dir/head"
# another way to write the path isn't open
for path in //notes /./notes /n%6Ftes /notes/ /Notes; do
  asked "$none" --path-as-is $at$path
done
# with a good one, the document says where a token is needed, and how: what is
# open is as it was
curl -s -m 5 -H "$good" -o "$dir/doc" $at/openapi.json
has() { grep -qF -- "$1" "$dir/doc" || { echo "the document lacks $1" >&2; exit 1; }; }
has '"securitySchemes":{"HTTPBearer":{"type":"http","scheme":"bearer"}}'
has '"401":{"description":"Not authenticated","content":{"application/json":{"schema":{"type":"object","properties":{"detail":{"type":"string"}},"required":["detail"]}}}}},"security":[{"HTTPBearer":[]}]}},"/health"'
has '"/health":{"get":{"operationId":"health","description":"That it is up.","responses":{"200":{"description":"Successful Response","content":{"application/json":{"schema":{"type":"boolean"}}}}}}},"/notes":'
has '"/notes":{"get":{"operationId":"notes","description":"The notes.","responses":{"200":{"description":"Successful Response","content":{"application/json":{"schema":{"type":"string"}}}}}},"post":{'
# /greet/{name} and the POST
[ "$(grep -oF '"security":' "$dir/doc" | wc -l)" = 2 ]
[ "$(curl -s -m 5 -I -H "$good" -o "$dir/body" -w '%{http_code}' $at/openapi.json)" = 200 ]
