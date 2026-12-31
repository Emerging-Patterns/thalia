#!/usr/bin/env bash
# What /openapi.json answers, held against the OpenAPI 3.1 schema: the demo's,
# that of an API with every kind of input and shape, and that one as
# thalia-auth has it (tests/document.bend). Needs clang as CC, jq, and a
# python3 with openapi-spec-validator. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend tests/document.bend -o "$dir/document"
for which in demo rich auth; do
  "$dir/document" $which > "$dir/$which.json"
done
python3 -I tests/document.py "$dir/demo.json" "$dir/rich.json" "$dir/auth.json"
# that each is the one asked for: a document of no routes is valid too
jq -e '.paths | has("/divide")' "$dir/demo.json" > "$dir/found"
jq -e '.paths | has("/search/{id}")' "$dir/rich.json" > "$dir/found"
jq -e '.paths["/jar"].get.parameters | map([.in, .name, .required])
  == [["cookie", "__Host-session", true], ["cookie", "theme", false], ["cookie", "seen", false]]' \
  "$dir/rich.json" > "$dir/found"
jq -e '.components.securitySchemes.HTTPBearer' "$dir/auth.json" > "$dir/found"
# a route's declared refusals, beside thalia-auth's 401, and their one shape
jq -e '.paths["/told/{id}"].get.responses | keys == ["200", "401", "404", "409", "422"]
  and .["404"].content["application/json"].schema["$ref"] == "#/components/schemas/HTTPRefusal"' \
  "$dir/auth.json" > "$dir/found"
# thalia-auth's 401 has the schema thalia gives a refusal
jq -e '.paths["/told/{id}"].get.responses["401"].content["application/json"].schema
  == .components.schemas.HTTPRefusal' "$dir/auth.json" > "$dir/found"
# a route's own 422 or 401 is told of once: with the errors', and as its own
jq -e '.paths["/taken/{id}"].get.responses | keys == ["422"]
  and (.["422"].content["application/json"].schema.anyOf | length) == 2' \
  "$dir/rich.json" > "$dir/found"
jq -e '.paths["/denied"].get | has("security") and (.responses | keys == ["401"])
  and .responses["401"].description == "Successful Response"' \
  "$dir/auth.json" > "$dir/found"
