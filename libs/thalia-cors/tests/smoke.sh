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
# the server's own replies, which no plugin sees: a 413 for a body over the
# limit, and a 400 for a chunk whose size is no number
big=(-X POST -H 'Content-Length: 2000000' --data-binary x)
over="the request body is over the server's limit"
asked "$over 413 https://app.example" "${big[@]}" -H 'Origin: https://app.example' $at
asked "$over 413 " "${big[@]}" -H 'Origin: https://other.example' $at
grep -qi '^vary: origin' "$dir/head" || { echo 'no Vary on a 413' >&2; exit 1; }
# a 400 to this origin: its status line and its header for origins, if any
chunk() {
  printf 'POST /greet/bend HTTP/1.1\r\nHost: a\r\nOrigin: %s\r\n%s\r\n\r\nzz\r\n' \
    "$1" 'Transfer-Encoding: chunked' | curl -s -m 5 telnet://127.0.0.1:18767 |
    tr -d '\r' | grep -Ei '^(HTTP|access-control-allow-origin)' | tr '\n' ' '
}
for case in 'https://app.example Access-Control-Allow-Origin: https://app.example ' \
  'https://other.example '; do
  got=$(chunk "${case%% *}")
  want="HTTP/1.1 400 Bad Request ${case#* }"
  [ "$got" = "$want" ] || { echo "400 to ${case%% *}: $got, not $want" >&2; exit 1; }
done
