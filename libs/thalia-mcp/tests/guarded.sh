#!/usr/bin/env bash
# tests/guarded/main.bend on the C lane, on loopback: who shows no token gets the
# API's own 401 from the endpoint too, who shows one can call what it could ask
# over HTTP, and a route that is left out is no tool. Needs clang as CC. Not
# evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend tests/guarded/main.bend -o "$dir/guarded"
"$dir/guarded" 18791 health &
server=$!
"$dir/guarded" 18792 helth &
wrong=$!
trap 'kill $server $wrong; rm -r "$dir"' EXIT
at=http://127.0.0.1:18791/mcp
for port in 18791 18792; do
  for _ in $(seq 50); do curl -s -m 5 -o "$dir/first" http://127.0.0.1:$port/health && break; sleep 0.1; done
done
# a request to the endpoint: its status, then what jq says of its body, if asked
mcp() { # STATUS JQ METHOD-AND-PARAMS CURL-ARGS...
  code=$(curl -s -m 5 -D "$dir/head" -o "$dir/body" -w '%{http_code}' -H 'Content-Type: application/json' \
    -d "{\"jsonrpc\":\"2.0\",\"id\":1,$3}" "${@:4}")
  [ "$code" = "$1" ] && jq -e "$2" "$dir/body" > "$dir/said" ||
    { echo "$3 ${*:4}: $code $(cat "$dir/body")" >&2; exit 1; }
}
good=(-H 'Authorization: Bearer good')
list='"method":"tools/list"'
call() { echo "\"method\":\"tools/call\",\"params\":{\"name\":\"$1\",\"arguments\":$2}"; }
# without a token, a wrong one, or two
mcp 401 '.detail == "Not authenticated"' "$list" $at
grep -qi '^www-authenticate: Bearer' "$dir/head" || { echo "no challenge" >&2; exit 1; }
mcp 401 '.detail == "Not authenticated"' "$(call echo '{"text":"hi"}')" $at
mcp 401 '.detail' "$list" -H 'Authorization: Bearer bad' $at
mcp 401 '.detail' "$list" "${good[@]}" "${good[@]}" $at
# with one. A Cookie is not handed on
mcp 200 '[.result.tools[].name] == ["echo"]' "$list" "${good[@]}" $at
mcp 200 '.result.content[0].text == "\"hi, none\"" and .result.isError == false' \
  "$(call echo '{"text":"hi"}')" "${good[@]}" -H 'Cookie: session=secret' $at
# a route that is left out can't be called by its name either
mcp 200 '.error.message == "Unknown tool: health"' "$(call health '{}')" "${good[@]}" $at
# a name that no route has is told, and no tool is shown
code=$(curl -s -m 5 -o "$dir/body" -w '%{http_code}' "${good[@]}" -H 'Content-Type: application/json' \
  -d "{\"jsonrpc\":\"2.0\",\"id\":1,$list}" http://127.0.0.1:18792/mcp)
[ "$code" = 500 ] && [ "$(cat "$dir/body")" = "no tool is named helth" ] ||
  { echo "a wrong name: $code $(cat "$dir/body")" >&2; exit 1; }
