#!/usr/bin/env bash
# examples/demo asked for its page: the headers it comes with, that the hashes
# in its policy are those of the page as it arrives, and that only a GET or a
# HEAD of /docs is answered by the plugin. Needs clang as CC. Not evidence for
# any guarantee.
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
curl -s -m 5 -D "$dir/head" -o "$dir/page" "$at/docs?x=%3Cscript%3E"
grep -q '^HTTP/1.1 200' "$dir/head" || fail 'no 200 for /docs'
# the value of a header of the last reply
had() { sed -n "s/^$1: //Ip" "$dir/head" | tr -d '\r'; }
[ "$(had content-type)" = 'text/html; charset=utf-8' ] || fail 'content-type'
[ "$(had x-content-type-options)" = nosniff ] || fail 'no nosniff'
[ "$(had x-frame-options)" = DENY ] || fail 'may be framed'
[ "$(had referrer-policy)" = no-referrer ] || fail 'referrer-policy'
policy=$(had content-security-policy)
for part in "default-src 'none'" "connect-src 'self'" "frame-ancestors 'none'" \
  "base-uri 'none'" "form-action 'none'"; do
  [[ "; $policy;" == *"; $part;"* ]] || fail "the policy lacks $part"
done
[[ "$policy" != *unsafe* ]] || fail 'the policy allows something unsafe'
# each of the page's two blocks has its hash in the policy
for tag in script style; do
  [ "$(grep -c "<$tag>" "$dir/page")" = 1 ] || fail "not one <$tag>"
  sed -n "/<$tag>/,/<\/$tag>/p" "$dir/page" > "$dir/$tag"
  # all between the tags: the newlines after the one and before the other too
  inner=$(cat "$dir/$tag")
  inner=${inner#"<$tag>"}
  inner=${inner%"</$tag>"}
  sum=$(printf %s "$inner" | openssl dgst -sha256 -binary | base64)
  [[ "$policy" == *"$tag-src 'sha256-$sum'"* ]] || fail "the hash of $tag"
done
# it is the page of page/page.html, with the way to the root put in
sed 's|data-root="@ROOT@"|data-root="./"|' page/page.html > "$dir/want"
cmp "$dir/want" "$dir/page" || fail 'not the page of page/page.html'
# nothing is loaded from elsewhere
if grep -Eiq '(src|href)="?(https?:)?//' "$dir/page"; then fail 'another host'; fi
# whatever a request says, the page is the same
curl -s -m 5 -H 'X-Say: <script>' -H 'Authorization: Bearer nope' "$at/docs?a=b" \
  | cmp - "$dir/page" || fail 'the page followed the request'
curl -s -m 5 -I $at/docs > "$dir/head"
grep -q '^HTTP/1.1 200' "$dir/head" || fail 'no 200 for HEAD'
[ -n "$(had content-security-policy)" ] || fail 'HEAD without the policy'
[ "$(curl -s -m 5 -I -o /dev/null -w '%{size_download}' $at/docs)" = 0 ] \
  || fail 'HEAD with a body'
# every other method and path goes on, here to thalia-auth
status() { curl -s -m 5 -o /dev/null -w '%{http_code}' "$@"; }
[ "$(status -X POST $at/docs)" = 401 ] || fail 'POST /docs'
[ "$(status -H 'Authorization: Bearer open-sesame' -X POST $at/docs)" = 404 ] \
  || fail 'POST /docs with a token'
[ "$(status $at/docs/)" = 401 ] || fail '/docs/'
[ "$(status $at/Docs)" = 401 ] || fail '/Docs'
[ "$(status $at/items/anvil)" = 200 ] || fail 'a route'
[ "$(status $at/openapi.json)" = 200 ] || fail 'the document'
