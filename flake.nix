{
  description = "thalia: HTTP APIs in JSON for Bend 2, declared once";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # bendlang/bend's flake at the commit that packages 2.0.41 (the v2.0.41 tag
  # may still package 2.0.40)
  inputs.bend = {
    url = "github:bendlang/bend/24cb8940881f80e3123d868f57f18c60592c7a8b";
    inputs.nixpkgs.follows = "nixpkgs";
  };
  inputs.ez = {
    url = "github:Emerging-Patterns/ez";
    inputs.nixpkgs.follows = "nixpkgs";
    inputs.bend.follows = "bend";
  };

  outputs = { self, nixpkgs, ... }@inputs:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      forEach = nixpkgs.lib.genAttrs systems;
      outputsFor = system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          version = "0.0.0"; # x-release-please-version
          ez = inputs.ez.lib.${system};
          ezBin = inputs.ez.packages.${system}.default;
          bend = inputs.bend.packages.${system}.default;
          bolt = ez.toolPackage { name = "bolt"; src = self; inherit bend; wrapFlags = ez.rtsFlags bend [ "--gpu" "off" ]; };
          bend-cc = ez.bend-cc;
          llvm = pkgs.llvmPackages_19;
        in {
          packages = {
            inherit bend bend-cc;
            ez = ezBin;
            inherit bolt;
          };

          checks = {
            proofs = ez.mkProofs { ez = ezBin; src = self; };
            lint = ez.mkLint { src = self; };
            # What the compiler says of a record filled wrong and of a route
            # declared wrong: the reason has to be in it. The laws have the
            # rest (laws/RecordsFilledByName.bend,
            # laws/WrongRoutesDoNotCompile.bend).
            refused = pkgs.runCommand "thalia-refused" {
              nativeBuildInputs = [ bend ];
              BEND_LIB = ez.bendLib ./ez.lock.toml;
              BEND_NO_TELEMETRY = "1";
            } ''
              export HOME=$TMPDIR
              cp -r ${self} thalia
              says() {
                {
                  echo 'import Base'
                  echo 'import ./thalia/main.bend as T'
                  echo 'def seed() -> T.Shape():'
                  echo '  T.record([T.field("name", T.text()), T.field("from", T.text())])'
                  echo 'def go(+id: U32) -> IO(T.Reply<String>):'
                  echo '  IO.pure(T.Reply<String>, T.Ok{"x"})'
                  cat
                } > one.bend
                got=$(bend one.bend --check-only 2>&1 || true)
                grep -qF "$1" <<< "$got" || { echo "$got"; echo "not said: $1" >&2; exit 1; }
              }
              says 'ALL PROOFS CHECK' <<'EOF'
              def one() -> T.Of(seed()):
                T.make(seed())("name", "Bean", "from", "Peru")
              def two() -> T.Route():
                T.get("/seeds/{id}", "s", "", [T.path(T.field("id", T.whole()))], T.text(), go)
              EOF
              says 'TheNextFieldIs<"name", "from">' <<'EOF'
              def one() -> T.Of(seed()):
                T.make(seed())("from", "Peru", "name", "Bean")
              EOF
              says 'Next(String.eq(given, "from")' <<'EOF'
              def one() -> T.Of(seed()):
                T.make(seed())("name", "Bean")
              EOF
              says 'a {name} in the path has no path input' <<'EOF'
              def one() -> T.Route():
                T.get("/seeds/{no}", "s", "", [T.path(T.field("id", T.whole()))], T.text(), go)
              EOF
              says 'expected : @+value:String' <<'EOF'
              def one() -> T.Route():
                T.get("/seeds/{id}", "s", "", [T.path(T.field("id", T.text()))], T.text(), go)
              EOF
              touch $out
            '';
            # examples/rooms on the C lane, on loopback: that the library
            # compiles into a server and answers through ezhttp. Not evidence
            # for any guarantee.
            smoke = pkgs.runCommand "thalia-smoke" {
              nativeBuildInputs = [ bend llvm.clang pkgs.curl pkgs.jq ];
              BEND_LIB = ez.bendLib ./ez.lock.toml;
              BEND_NO_TELEMETRY = "1";
            } ''
              export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
              cp -r ${self} src && chmod -R u+w src && cd src/examples/rooms
              bend main.bend -o rooms
              ./rooms 18766 &
              rooms=$!
              at=http://127.0.0.1:18766
              for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/ && break; sleep 0.1; done
              # the status and the body of a request
              asked() {
                want=$1; shift
                got=$(curl -s -m 5 -w ' %{http_code}' "$@")
                [ "$got" = "$want" ] || { echo "$*: $got, not $want" >&2; exit 1; }
              }
              asked '{"id":3,"name":"Loft","kind":"attic","degrees":-3} 200' $at/rooms/3
              asked '{"detail":"no room 9"} 404' $at/rooms/9
              asked '[{"id":3,"name":"Loft","kind":"attic","degrees":-3}] 200' "$at/rooms?below=0&kind=attic"
              asked '{"id":4,"name":"Den","kind":"cellar","degrees":-5} 201' -d '{"name":"Den","kind":"cellar","degrees":-5}' $at/rooms
              asked '{"detail":[{"type":"extra_forbidden","loc":["body","nmae"],"msg":"Extra inputs are not permitted","input":1}]} 422' \
                -d '{"name":"Den","kind":"cellar","degrees":-5,"nmae":1}' $at/rooms
              asked '{"detail":"Method Not Allowed"} 405' -X DELETE $at/rooms/3
              asked '{"detail":"Not Found"} 404' $at/nothing
              curl -s -m 5 $at/openapi.json | jq -e '
                (.paths | keys) == ["/rooms", "/rooms/{id}"]
                and (.components.schemas.Room.required == ["id", "name", "kind", "degrees"])'
              kill $rooms
              touch $out
            '';
          };

          devShells.default = ez.mkShell {
            src = self;
            packages = [
              bend
              bend-cc
              ezBin
            ];
          };
        };
      perSystem = forEach outputsFor;
      each = name: forEach (system: perSystem.${system}.${name});
    in {
      packages = each "packages";
      checks = each "checks";
      devShells = each "devShells";
    };
}
