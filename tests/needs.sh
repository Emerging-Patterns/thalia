#!/usr/bin/env bash
# What a route behind a need answers when it is refused, octet for octet, with
# thalia's errors and with an app's own (tests/needs.bend). Needs clang as CC
# and curl. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend tests/needs.bend -o "$dir/needs"
"$dir/needs" 18769 plain &
pids=$!
"$dir/needs" 18770 shaped &
pids="$pids $!"
trap 'kill $pids' EXIT
for port in 18769 18770; do
  for i in $(seq 600); do
    curl -s -m 5 -o /dev/null "http://127.0.0.1:$port/" && break
    sleep 0.1
  done
done
for pid in $pids; do kill -0 $pid; done
# the body, the status and X-Why of a request with a body that doesn't fit
asked() {
  want=$1 port=$2; shift 2
  got=$(curl -s -m 30 -D "$dir/head" -w ' %{http_code} ' \
    -H 'Content-Type: application/json' -d '{}' "$@" \
    "http://127.0.0.1:$port/me")
  got+=$(sed -n 's/^[Xx]-[Ww]hy: \([a-z]*\)\r$/\1/p' "$dir/head")
  [ "$got" = "$want" ] || { echo "$port $*: $got, not $want" >&2; exit 1; }
}
asked '{"detail":"Not signed in."} 401 ' 18769
asked '{"detail":"Not signed in."} 401 ' 18769 -H 'X-Name: a' -H 'x-name: b'
asked '{"detail":"Not you."} 403 name' 18769 -H 'X-Name: no'
asked '{"detail":[{"type":"value_error","loc":["header","X-Name"],"msg":"Too odd","input":null}]} 409 ' \
  18769 -H 'X-Name: odd'
asked '{"code":401,"says":"Not signed in."} 401 ' 18770
asked '{"code":401,"says":"Not signed in."} 401 ' 18770 -H 'X-Name: a' \
  -H 'x-name: b'
asked '{"code":403,"says":"Not you."} 403 name' 18770 -H 'X-Name: no'
asked '{"code":409,"says":"problems"} 409 ' 18770 -H 'X-Name: odd'
echo ok
