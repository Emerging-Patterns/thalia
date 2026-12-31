#!/usr/bin/env bash
# tests/own-error: that the 401 of an app with errors of its own shape is the
# body it gave, and that /openapi.json tells of that body. Needs clang as CC,
# curl and jq. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend tests/own-error/main.bend -o "$dir/app"
app=
trap '[ -z "$app" ] || kill $app' EXIT
at=http://127.0.0.1:18771
body='{"code":401,"message":"Not authenticated"}'
for how in by-path by-route; do
  "$dir/app" 18771 $how &
  app=$!
  for _ in $(seq 50); do curl -s -m 5 -o "$dir/first" $at/openapi.json && break; sleep 0.1; done
  kill -0 $app
  got=$(curl -s -m 5 -D "$dir/head" -w ' %{http_code}' $at/hello)
  [ "$got" = "$body 401" ] || { echo "$how: $got" >&2; exit 1; }
  grep -qi '^www-authenticate: Bearer' "$dir/head"
  got=$(curl -s -m 5 -w ' %{http_code}' -H 'Authorization: Bearer closed' $at/hello)
  [ "$got" = "$body 401" ] || { echo "$how: $got" >&2; exit 1; }
  curl -s -m 5 -o "$dir/doc" $at/openapi.json
  # the live body against the schema the document gives for it: the same
  # members, all required, each of its type
  jq -e --argjson body "$body" '
    .paths["/hello"].get.responses["401"].content["application/json"].schema as $s
    | $s.type == "object"
    and ($s.required | sort) == ($body | keys)
    and ($s.properties | keys) == ($body | keys)
    and all($body | to_entries[]; (.value | type) == $s.properties[.key].type)' \
    "$dir/doc" >"$dir/ok" || { echo "$how: the document tells of another body" >&2; exit 1; }
  kill $app
  wait $app || true
  app=
done
