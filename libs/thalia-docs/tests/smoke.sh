#!/usr/bin/env bash
# examples/demo asked for its two pages: the headers they come with, the whole
# of each policy, that what each loads is what src/pins.bend says and nothing
# else, that the hash in a policy is that of the script in the page as it
# arrives, and that only a GET or a HEAD of a page's path is answered by a
# plugin. Nothing is loaded from another host: no network is needed, and no
# script of a page is run. Needs clang as CC. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend examples/demo/main.bend -o "$dir/demo"
"$dir/demo" 18769 &
demo=$!
trap 'kill $demo' EXIT
at=http://127.0.0.1:18769
for _ in $(seq 50); do curl -s -m 5 -o /dev/null $at/docs && break; sleep 0.1; done
fail() { echo "$*" >&2; exit 1; }
# the value of a header of the last reply
had() { sed -n "s/^$1: //Ip" "$dir/head" | tr -d '\r'; }
# the text a def of src/pins.bend gives
pin() {
  grep -A1 "^def pins.$1()" src/pins.bend | sed -n 's/^  "\(.*\)"$/\1/p' | grep . \
    || fail "no pin $1"
}
scalar=$(pin scalar)
swagger=$(pin swagger)
for folder in "$scalar" "$swagger"; do
  [[ "$folder" =~ ^https://cdn\.jsdelivr\.net/npm/.+@[0-9]+\.[0-9]+\.[0-9]+/ ]] \
    || fail "not at one version: $folder"
done
# that the last page loads this file, held to this hash, without credentials
loads() {
  tr '\n' ' ' < "$dir/page" | grep -qF "=\"$1\"   integrity=\"$2\" crossorigin=\"anonymous\">" \
    || fail "the page does not load $1 with its hash"
}
# ask for a page: its headers, and the hash of its own script in `sum`
asked() {
  curl -s -m 5 -D "$dir/head" -o "$dir/page" "$at$1?x=%3Cscript%3E"
  grep -q '^HTTP/1.1 200' "$dir/head" || fail "no 200 for $1"
  [ "$(had content-type)" = 'text/html; charset=utf-8' ] || fail 'content-type'
  [ "$(had x-content-type-options)" = nosniff ] || fail 'no nosniff'
  [ "$(had x-frame-options)" = DENY ] || fail 'may be framed'
  [ "$(had referrer-policy)" = no-referrer ] || fail 'referrer-policy'
  [ "$(grep -c '<script>' "$dir/page")" = 1 ] || fail 'not one inline script'
  # all between the tags: the newlines after the one and before the other too
  inner=$(sed -n '/<script>/,/<\/script>/p' "$dir/page")
  inner=${inner#"<script>"}
  inner=${inner%"</script>"}
  sum=$(printf %s "$inner" | openssl dgst -sha256 -binary | openssl base64)
  grep -qF 'data-url="./openapi.json"' "$dir/page" || fail 'not the document beside it'
  # no address of another host but the CDN's
  if grep -Eo '(src|href)="(https?:)?//[^"]*' "$dir/page" \
    | grep -v '="https://cdn\.jsdelivr\.net/npm/'; then fail 'another host'; fi
  # whatever a request says, the page is the same
  curl -s -m 5 -H 'X-Say: <script>' -H 'Authorization: Bearer nope' "$at$1?a=b" \
    | cmp - "$dir/page" || fail 'the page followed the request'
  cp "$dir/head" "$dir/get"
  curl -s -m 5 -I "$at$1" > "$dir/head"
  grep -q '^HTTP/1.1 200' "$dir/head" || fail 'no 200 for HEAD'
  [ -n "$(had content-security-policy)" ] || fail 'HEAD without the policy'
  [ "$(curl -s -m 5 -I -o /dev/null -w '%{size_download}' "$at$1")" = 0 ] \
    || fail 'HEAD with a body'
  cp "$dir/get" "$dir/head"
}
rest="img-src data:; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'"

asked /docs
loads "${scalar}standalone.js" "$(pin scalar.script)"
want="default-src 'none'; script-src ${scalar}standalone.js 'sha256-$sum'; style-src 'unsafe-inline'; $rest"
[ "$(had content-security-policy)" = "$want" ] || fail "Scalar's policy"

asked /swagger
loads "${swagger}swagger-ui.css" "$(pin swagger.style)"
loads "${swagger}swagger-ui-bundle.js" "$(pin swagger.script)"
want="default-src 'none'; script-src ${swagger}swagger-ui-bundle.js 'sha256-$sum'; style-src ${swagger}swagger-ui.css; $rest"
[ "$(had content-security-policy)" = "$want" ] || fail "Swagger UI's policy"

# every other method and path goes on, here to thalia-auth
status() { curl -s -m 5 -o /dev/null -w '%{http_code}' "$@"; }
[ "$(status -X POST $at/docs)" = 401 ] || fail 'POST /docs'
[ "$(status -H 'Authorization: Bearer open-sesame' -X POST $at/docs)" = 404 ] \
  || fail 'POST /docs with a token'
[ "$(status $at/docs/)" = 401 ] || fail '/docs/'
[ "$(status $at/Docs)" = 401 ] || fail '/Docs'
[ "$(status -X POST $at/swagger)" = 401 ] || fail 'POST /swagger'
[ "$(status $at/items/anvil)" = 200 ] || fail 'a route'
[ "$(status $at/openapi.json)" = 200 ] || fail 'the document'
