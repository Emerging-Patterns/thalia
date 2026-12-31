#!/usr/bin/env bash
# tests/byroute asked with and without a token: that what is open by a route's
# id is what that route answers, however the target is written. Needs clang as
# CC, curl, jq and python3; `tests/byroute.sh js` runs a JavaScript build, which
# needs bun too. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
if [ "${1:-}" = js ]; then
  bend tests/byroute/main.bend -o "$dir/app.js"
  run=(bun "$dir/app.js")
else
  bend tests/byroute/main.bend -o "$dir/app"
  run=("$dir/app")
fi
"${run[@]}" 18769 plain all >"$dir/log" &
app=$!
trap 'kill $app' EXIT
at=http://127.0.0.1:18769
for _ in $(seq 50); do curl -s -m 5 -o "$dir/first" $at/items && break; sleep 0.1; done
kill -0 $app
good='Authorization: Bearer open-sesame'
# the status and body of a request without a token
asked() {
  want=$1; shift
  got=$(curl -s -m 5 --path-as-is -w ' %{http_code}' "$@")
  [ "$got" = "$want" ] || { echo "$*: $got, not $want" >&2; exit 1; }
}
no='{"detail":"Not authenticated"} 401'
# the listed routes, and HEAD with GET
asked '"list_items" 200' $at/items
asked '"list_items" 200' "$at/items?admin=1"
asked '"list_items" 200' $at/%69tems
asked '"show_item" 200' $at/items/7
asked '"show_item" 200' $at/items/a%2Fb
asked '"show_item" 200' $at/items/..
asked '"page" 200' $at/elsewhere
# a route in a group in a group
asked '"deep" 200' $at/deep
asked '"deep" 200' $at/de%65p
asked '"page" 200' $at/items%2Fexport
[ "$(curl -s -m 5 -I -o "$dir/body" -w '%{http_code}' $at/items)" = 200 ]
# the closed ones, however they are written
for target in /items/export /items/%65xport /%69tems/%65%78port \
  "/items/export?id=7" /admin /%61dmin /%61%64%6D%69%6E "/admin?x=/items" \
  /one /two /%6Fne; do
  asked "$no" "$at$target"
done
# doubled and trailing slashes, dot segments, encoded slashes: no route, so 401
for target in //items /items/ /items//export /items/export/ //admin /admin/ \
  /./admin /items/../admin /items%2Fexport/x /nowhere/at/all /a/b; do
  asked "$no" $at$target
done
# other methods
asked "$no" -X POST $at/items
asked "$no" -X DELETE $at/items/7
asked "$no" -X OPTIONS $at/items
asked "$no" -X PUT $at/items
asked "$no" -X get $at/items
[ "$(curl -s -m 5 -I -o "$dir/body" -w '%{http_code}' $at/admin)" = 401 ]
[ "$(curl -s -m 5 -I -o "$dir/body" -w '%{http_code}' $at/items/export)" = 401 ]
# the target written with the host (RFC 9112 §3.2.2): closed stays closed, and
# what is answered is what the route answers with a token
for path in /admin /%61dmin /items/export /one /openapi.json /items /items/7; do
  whole=http://elsewhere.test$path
  plain=$(curl -s -m 5 -w ' %{http_code}' --request-target $whole $at/)
  with=$(curl -s -m 5 -w ' %{http_code}' -H "$good" --request-target $whole $at/)
  case $path in
    /admin | /%61dmin | /items/export | /one) [ "$plain" = "$no" ] ||
      { echo "$whole: $plain" >&2; exit 1; } ;;
    *) [ "$plain" = "$no" ] || [ "$plain" = "$with" ] ||
      { echo "$whole: $plain, with a token $with" >&2; exit 1; } ;;
  esac
  echo "$whole: without a token ${plain##* }, with one ${with##* }"
done
# with the token every route answers
asked '"admin" 200' -H "$good" $at/%61dmin
asked '"export" 200' -H "$good" $at/items/%65xport
asked '"one" 200' -H "$good" $at/one
asked '"add_item" 200' -H "$good" -X POST $at/items
# the document is a page: read without a token, though /{page} would take its
# path; no other method
curl -s -m 5 -o "$dir/doc" $at/openapi.json
[ "$(curl -s -m 5 -I -o "$dir/body" -w '%{http_code}' $at/openapi.json)" = 200 ]
asked "$no" -X POST $at/openapi.json
asked "$no" $at/openapi.jso%6E/x
# it says of each operation what the server does
secured=$(jq -r '.paths | to_entries[] | .key as $path | .value | to_entries[]
  | select(.value.security) | "\(.key) \($path)"' "$dir/doc" | sort)
want=$(printf '%s\n' 'delete /items/{id}' 'get /admin' 'get /items/export' \
  'get /one' 'get /them' 'get /two' 'options /shut' 'post /items' | sort)
[ "$secured" = "$want" ] || { echo "secured: $secured" >&2; exit 1; }
[ "$(jq -r '.components.securitySchemes.HTTPBearer.scheme' "$dir/doc")" = bearer ]

# needs of a route's own, the app's errors, the docs pages, a kept document and
# random targets
python3 tests/byroute.py "${run[@]}"
