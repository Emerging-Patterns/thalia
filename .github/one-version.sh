#!/usr/bin/env bash
# Plugins and routes meet thalia in the types of ezhttp, ezjson and ezschema, so
# every package's newest release has to import the same one of each. For the
# commit given (HEAD): a package in the release being made is read from it, any
# other from the tag of its last release. Needs jq and the repository's tags.
set -euo pipefail
ref=$(git rev-parse --verify "${1:-HEAD}^{commit}")
manifest=$(git show "$ref:.github/release-please-manifest.json")
config=$(git show "$ref:.github/release-please-config.json")
[ -n "$(git tag)" ] || { echo "no tags here: fetch them first" >&2; exit 1; }

# what a package's main.bend reaches, one "dependency version" a line. ezschema
# is imported by the hash of its files
imports() { # COMMIT FOLDER
  local -a todo=("$2/main.bend")
  local -A seen=()
  local file text path
  while [ ${#todo[@]} -gt 0 ]; do
    file=$(realpath -ms --relative-to=. "${todo[0]}")
    todo=("${todo[@]:1}")
    [ -z "${seen[$file]:-}" ] || continue
    seen[$file]=1
    text=$(git show "$1:$file")
    while read -r path; do
      case $path in
        ezhttp@* | ezjson@*) echo "${path%%@*} $(cut -d/ -f1 <<<"${path#*@}")" ;;
        0x*) echo "ezschema ${path%%/*}" ;;
        *@*) ;;
        *.bend) todo+=("$(dirname "$file")/$path") ;;
      esac
    done < <(awk '$1 == "import" { print $2 }' <<<"$text")
  done | sort -u
}

# each package: its folder, its name, its version, the commit it is read from
packages=$(jq -r --argjson config "$config" 'to_entries[] | [.key,
  ($config.packages[.key].component // "thalia"), .value] | @tsv' <<<"$manifest")
releasing=()
rows=()
while IFS=$'\t' read -r folder name version; do
  tag=$([ "$folder" = . ] && echo "v$version" || echo "$name-v$version")
  at=$(git rev-parse -q --verify "refs/tags/$tag^{commit}" || true)
  if [ -z "$at" ] || [ "$at" = "$ref" ]; then
    releasing+=("$name $version")
    rows+=("$folder|$name $version, in this release|$ref")
  else
    rows+=("$folder|$name $version, released as $tag|$at")
  fi
done <<<"$packages"

# a pull request that releases nothing changes nothing a user can install
[ ${#releasing[@]} -gt 0 ] || { echo "one-version: nothing to release"; exit 0; }

wanted=$(imports "$ref" .)
bad=0
for row in "${rows[@]}"; do
  IFS='|' read -r folder what at <<<"$row"
  got=$(imports "$at" "$folder")
  while read -r dep version; do
    [ -n "$dep" ] || continue
    want=$(awk -v dep="$dep" '$1 == dep { print $2 }' <<<"$wanted")
    [ -z "$want" ] || [ "$version" = "$want" ] || {
      echo "$what: imports $dep $version, thalia here imports $want" >&2
      bad=1
    }
  done <<<"$got"
done

if [ "$bad" = 1 ]; then
  cat >&2 <<'END'

These releases together don't build: a plugin of one is no plugin of the other.
Each package listed needs a release of its own on the new version: a fix: or
feat: commit that changes a file of its folder (libs/<name>; for thalia, any
file outside libs/ and .github/). When the bump is merged already, as build: or
chore:, add to the body of that merged pull request
  BEGIN_COMMIT_OVERRIDE
  fix: on the new version
  END_COMMIT_OVERRIDE
and run release-please again.
END
  exit 1
fi
echo "one-version: every package's newest release imports the same"
