#!/usr/bin/env bash
# examples/forwarded behind Caddy and Authelia, as they are configured there:
# who gets in, and that a client can't name itself. Needs clang as CC, caddy,
# authelia and curl, and the ports 18000, 18080, 18443 and 19091. Not evidence
# for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
example=$PWD/examples/forwarded
dir=$(mktemp -d)
bend "$example/main.bend" -o "$dir/notes"
cp tests/forwarded/Caddyfile tests/forwarded/authelia.yml "$dir/"
cd "$dir"
export HOME=$dir XDG_DATA_HOME=$dir/data XDG_CONFIG_HOME=$dir/config
random() { head -c 32 /dev/urandom | od -An -tx1 | tr -d ' \n'; }
export AUTHELIA_SESSION_SECRET=$(random)
export AUTHELIA_STORAGE_ENCRYPTION_KEY=$(random)
export AUTHELIA_IDENTITY_VALIDATION_RESET_PASSWORD_JWT_SECRET=$(random)
password=$(random)
hash=$(authelia crypto hash generate argon2 --password "$password" \
  --memory 8192 --iterations 1 | sed 's/^Digest: //')
# ada is an admin, bob is in no group, eve is in one whose name has "admins" in it
{
  echo 'users:'
  for user in ada:'[admins, writers]' bob:'[]' eve:'[not-admins]'; do
    name=${user%%:*}
    printf '  %s:\n    displayname: "%s"\n    password: "%s"\n    email: "%s@example.localhost"\n    groups: %s\n' \
      "$name" "$name" "$hash" "$name" "${user#*:}"
  done
} > users.yml
authelia --config authelia.yml > authelia.log 2>&1 &
pids=$!
caddy run --config Caddyfile --adapter caddyfile > caddy.log 2>&1 &
pids="$pids $!"
./notes 18000 > notes.log 2>&1 &
pids="$pids $!"
trap 'kill $pids' EXIT
ca=$XDG_DATA_HOME/caddy/pki/authorities/local/root.crt
auth=https://auth.example.localhost:18443
notes=https://notes.example.localhost:18443
web() {
  curl -s -m 60 --cacert "$ca" \
    --resolve auth.example.localhost:18443:127.0.0.1 \
    --resolve notes.example.localhost:18443:127.0.0.1 \
    -H 'Accept: application/json' "$@"
}
# until all three answer, for two minutes at most; one that stopped ends the wait
alive() { for pid in $pids; do kill -0 $pid 2>/dev/null || return 1; done; }
up() {
  web -m 5 -o /dev/null -f $auth/api/health 2>/dev/null &&
    curl -s -m 5 -o /dev/null http://127.0.0.1:18000/me
}
end=$((SECONDS + 120))
until up && alive; do
  if ! alive || [ $SECONDS -ge $end ]; then
    tail -n 5 authelia.log caddy.log notes.log >&2
    echo "not up" >&2; exit 1
  fi
  sleep 0.2
done
# the status and the body of a request
asked() {
  want=$1; shift
  got=$(web -w ' %{http_code}' "$@")
  [ "$got" = "$want" ] || { echo "$*: $got, not $want" >&2; exit 1; }
}
login() {
  web -o /dev/null -f -c "$1.jar" -H 'Content-Type: application/json' \
    -d "{\"username\":\"$1\",\"password\":\"$password\"}" $auth/api/firstfactor
}
forged=(-H 'Remote-User: ada' -H 'Remote-Groups: admins')
# no login: Authelia's 401, and the app is not asked
asked ' 401' -o /dev/null $notes/me
asked ' 401' -o /dev/null "${forged[@]}" $notes/admin
for name in ada bob eve; do login $name; done
asked '"ada" 200' -b ada.jar $notes/me
asked '["a note of ada"] 200' -b ada.jar $notes/notes
asked '"ada" 200' -b ada.jar $notes/admin
asked '"bob" 200' -b bob.jar $notes/me
asked '{"detail":"Admins only."} 403' -b bob.jar $notes/admin
asked '{"detail":"Admins only."} 403' -b eve.jar $notes/admin
# a client's own headers don't get through the proxy, whoever it is: bob has no
# groups, so Authelia may name none to put in their place
asked '"bob" 200' -b bob.jar "${forged[@]}" $notes/me
asked '{"detail":"Admins only."} 403' -b bob.jar "${forged[@]}" $notes/admin
asked '{"detail":"Admins only."} 403' -b eve.jar -H 'remote-groups: admins' \
  $notes/admin
# straight at the app anyone is who they say: only the proxy may reach it
app=http://127.0.0.1:18000
asked '"ada" 200' "${forged[@]}" $app/admin
# a header twice, or an empty name, is nobody
asked '{"detail":"Not signed in."} 401' -H 'Remote-User: ada' \
  -H 'remote-user: bob' $app/me
asked '{"detail":"Not signed in."} 401' -H 'Remote-User: ada' \
  -H 'Remote-Groups: admins' -H 'Remote-Groups: admins' $app/admin
asked '{"detail":"Not signed in."} 401' -H 'Remote-User;' $app/me
asked '{"detail":"Not signed in."} 401' $app/me
echo ok
