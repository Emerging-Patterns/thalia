#!/usr/bin/env bash
# examples/demo on the C lane, on loopback: that the library compiles into a
# server and answers through ezhttp. Needs clang as CC. Not evidence for any
# guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
# the READMEs add the ezhttp that thalia is built on
ezhttp=$(grep -o 'ezhttp@[0-9.]*[0-9]' ez.toml)
if grep -ho 'ez add ezhttp@[0-9.]*[0-9]' README.md libs/*/README.md | grep -v " $ezhttp\$"; then
  echo "a README adds another ezhttp than $ezhttp" >&2; exit 1
fi
# without a server, as an app tests itself
bend examples/demo/test.bend
dir=$(mktemp -d)
bend examples/demo/main.bend -o "$dir/demo"
"$dir/demo" 18766 &
demo=$!
trap 'kill $demo' EXIT
at=http://127.0.0.1:18766
# a body is read only when the request says it is JSON
json=(-H 'Content-Type: application/json')
for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/ && break; sleep 0.1; done
# the status and the body of a request
asked() {
  want=$1; shift
  got=$(curl -s -m 5 -w ' %{http_code}' "$@")
  [ "$got" = "$want" ] || { echo "$*: $got, not $want" >&2; exit 1; }
}
asked '{"text":"hihi","length":4} 200' "$at/echo/hi?times=2"
asked '[1,2,3] 200' "$at/count?to=3"
asked '[2,4] 200' "$at/count?to=5&only=even"
asked 'true 200' "$at/less?a=-3&b=2"
asked '"en" 200' $at/language
asked '"nl" 200' -H 'accept-LANGUAGE: nl' $at/language
asked '{"times":3,"rest":1} 200' "${json[@]}" -d '{"a":7,"b":2}' $at/divide
asked '{"detail":"b is 0"} 400' "${json[@]}" -d '{"a":7,"b":0}' $at/divide
asked '{"detail":[{"type":"extra_forbidden","loc":["body","c"],"msg":"Extra inputs are not permitted","input":1}]} 422' \
  "${json[@]}" -d '{"a":7,"b":2,"c":1}' $at/divide
asked '"hi bend" 200' -X PUT "${json[@]}" -d '{"word":"hi"}' $at/greeting/bend
asked '"hello bend" 200' -X PATCH "${json[@]}" -d '{}' $at/greeting/bend
asked '"yo bend" 200' -X PATCH "${json[@]}" -d '{"word":"yo"}' $at/greeting/bend
# a field that may be left out is not one that may be null
asked '{"detail":[{"type":"string_type","loc":["body","word"],"msg":"Input should be a valid string","input":null}]} 422' \
  -X PATCH "${json[@]}" -d '{"word":null}' $at/greeting/bend
# a strict record refuses a member it has no field for, wherever it stands
asked '"hello! bend" 200' -X PATCH "${json[@]}" -d '{"voice":{"loud":true}}' $at/greeting/bend
asked '{"detail":[{"type":"extra_forbidden","loc":["body","voice","lowd"],"msg":"Extra inputs are not permitted","input":true}]} 422' \
  -X PATCH "${json[@]}" -d '{"voice":{"loud":true,"lowd":true}}' $at/greeting/bend
# a cookie, among others and from several `Cookie` headers, and its default
asked '"light" 200' $at/theme
asked '"dark" 200' -H 'Cookie: a=1; theme=dark; b=2' $at/theme
asked '"dark" 200' -H 'cookie: a=1' -H 'COOKIE: theme=dark; theme=light' $at/theme
asked '"light" 200' -H 'Cookie: Theme=dark; xtheme=dark' $at/theme
# quotes are part of the value
curl -s -m 5 -H 'Cookie: theme="dark"' $at/theme |
  jq -e '.detail[0].loc == ["cookie", "theme"]' > "$dir/head"
# curl's -d says a form's type on its own, which a page may send without asking
unsaid='{"detail":"Send the body with Content-Type: application/json"} 415'
asked "$unsaid" -d '{"a":7,"b":2}' $at/divide
asked "$unsaid" -H 'Content-Type:' -d '{"a":7,"b":2}' $at/divide
asked "$unsaid" -H 'Content-Type: text/plain' -d '{"a":7,"b":2}' $at/divide
asked "$unsaid" "${json[@]}" -H 'Content-Type: text/plain' -d '{"a":7,"b":2}' $at/divide
asked '{"times":3,"rest":1} 200' \
  -H 'content-type: Application/Problem+JSON; charset=utf-8' -d '{"a":7,"b":2}' $at/divide
# an empty body needs no type: it is told of as missing, as before
asked '{"detail":[{"type":"missing","loc":["body"],"msg":"Field required","input":null}]} 422' \
  -X PATCH -H 'Content-Type: text/plain' -d '' $at/greeting/bend
asked '[1,2,3] 200' -X GET -H 'Content-Type: text/plain' -d 'x' "$at/count?to=3"
# a header on an answer and one on a refusal, after thalia's own
had() {
  want=$1; shift
  curl -s -m 5 -D "$dir/head" -o "$dir/body" "$@"
  grep -qix "$want"$'\r' "$dir/head"
}
had 'content-language: de' -H 'Accept-Language: de' $at/language
had 'cache-control: no-store' "${json[@]}" -d '{"a":7,"b":0}' $at/divide
# one that would break the head is not sent: the request gives it, so 500
asked '{"detail":"A header of the answer can'"'"'t be sent"} 500' \
  -H $'Accept-Language: a\x01b' $at/language
asked ' 204' -X DELETE $at/greeting/bend
asked '{"detail":"Method Not Allowed"} 405' -X DELETE $at/echo/hi
# into a file: `grep -q` would leave the pipe while curl still writes to it
curl -s -m 5 -D "$dir/head" -o "$dir/body" -X DELETE $at/echo/hi
grep -qix $'allow: HEAD, GET\r' "$dir/head"
asked '{"detail":"Not Found"} 404' $at/nothing
curl -s -m 5 $at/openapi.json | jq -e '
  (.paths | keys) == ["/count", "/divide", "/echo/{text}", "/greeting/{name}",
    "/language", "/less", "/theme"]
  and .paths["/theme"].get.parameters[0].in == "cookie"
  and (.paths["/greeting/{name}"] | keys) == ["delete", "patch", "put"]
  and (.paths["/greeting/{name}"].delete.responses["204"] | has("content") | not)
  and (.paths["/divide"].post.responses | has("415"))
  and (.paths["/language"].get.responses["200"].headers["Content-Language"].schema
    == {"type": "string"})
  and (.paths["/divide"].post.responses["400"].headers | keys)
    == ["Cache-Control"]
  and (.paths["/count"].get.responses | has("415") | not)
  and (.components.schemas.Echo.required == ["text", "length"])'
