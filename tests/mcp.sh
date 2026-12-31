#!/usr/bin/env bash
# examples/mcp on the C lane, on loopback: its routes are asked as MCP tools
# and over HTTP, both on the same notes. Needs clang as CC. Not evidence for
# any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend examples/mcp/main.bend -o "$dir/mcp"
"$dir/mcp" 18790 &
server=$!
trap 'kill $server' EXIT
at=http://127.0.0.1:18790
json=(-H 'Content-Type: application/json')
for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/notes && break; sleep 0.1; done
# a request to the MCP endpoint, and what jq has to say of the reply
mcp() {
  got=$(curl -s -m 5 "${json[@]}" -H 'MCP-Protocol-Version: 2025-06-18' -d "{\"jsonrpc\":\"2.0\",\"id\":1,$1}" $at/mcp)
  jq -e "$2" <<< "$got" > /dev/null || { echo "$1: $got" >&2; exit 1; }
}
# a call of a tool
call() { mcp "\"method\":\"tools/call\",\"params\":{\"name\":\"$1\",\"arguments\":$2}" "$3"; }
mcp '"method":"initialize","params":{"protocolVersion":"2025-06-18"}' \
  '.result.serverInfo.name == "notes"'
mcp '"method":"tools/list"' '[.result.tools[].name] == ["list_notes", "add_note", "delete_note"]'
call add_note '{"requestBody":{"text":"café"}}' \
  '.result.structuredContent == {"id": 0, "text": "café"} and .result.isError == false'
# refused by the tool's input schema, so no route is asked
call delete_note '{"id":"one"}' '.error.code == -32602'
# refused by the route: the model is told why
call add_note '{"requestBody":{"text":""}}' \
  '.result.isError and (.result.content[0].text | fromjson | .detail[0].type) == "string_too_short"'
call forget '{}' '.error.message == "Unknown tool: forget"'
# HTTP and the tools keep the same notes
got=$(curl -s -m 5 "${json[@]}" -d '{"text":"milk"}' $at/notes)
[ "$got" = '{"id":1,"text":"milk"}' ] || { echo "POST /notes: $got" >&2; exit 1; }
call list_notes '{}' '(.result.content[0].text | fromjson | map(.text)) == ["café", "milk"]'
call delete_note '{"id":0}' '.result.isError == false'
got=$(curl -s -m 5 $at/notes)
[ "$got" = '[{"id":1,"text":"milk"}]' ] || { echo "GET /notes: $got" >&2; exit 1; }
# a deleted note's id is not given again
call add_note '{"requestBody":{"text":"eggs"}}' '.result.structuredContent.id == 2'
# a body reaches the routes as its octets, here one that is no UTF-8
got=$(printf '{"text":"\377"}' | curl -s -m 5 "${json[@]}" --data-binary @- $at/notes | jq -r '.detail[0].type')
[ "$got" = json_invalid ] || { echo "a body that is no UTF-8: $got" >&2; exit 1; }
# a page of another site may not call a tool
got=$(curl -s -m 5 -o /dev/null -w '%{http_code}' "${json[@]}" -H 'Origin: http://evil.example' \
  -d '{"jsonrpc":"2.0","id":1,"method":"tools/list"}' $at/mcp)
[ "$got" = 403 ] || { echo "a foreign origin: $got, not 403" >&2; exit 1; }
