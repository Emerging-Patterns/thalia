{
  description = "thalia, ezschema and ezsqlite: JSON APIs, records and SQLite for Bend 2, declared once";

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
          sqlite = "${pkgs.sqlite.out}/lib/libsqlite3${pkgs.stdenv.hostPlatform.extensions.sharedLibrary}";
          # one of ezsqlite's test scripts, on a copy of the tree
          ezsqlite = script: pkgs.runCommand "ezsqlite-${script}" {
            nativeBuildInputs = [ bend llvm.clang pkgs.python3 ];
            BEND_LIB = ez.bendLib ./ez.lock.toml;
            BEND_LIBSQLITE = sqlite;
            BEND_NO_TELEMETRY = "1";
          } ''
            export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
            cp -r ${self} src && chmod -R u+w src
            bash src/libs/ezsqlite/tests/${script}.sh
            touch $out
          '';
        in {
          packages = {
            inherit bend bend-cc;
            ez = ezBin;
            inherit bolt;
          };

          checks = {
            # both for every package of the workspace
            proofs = ez.mkProofs { ez = ezBin; src = self; };
            lint = ez.mkLint { src = self; };
            # ez names a member of a workspace by its files without LICENSE and
            # README.md, and a package that `ez add` takes by its files with
            # them. ezschema is taken both ways and has to be one package, so
            # its two files have other names.
            ezschema-one-name = pkgs.runCommand "ezschema-one-name" { } ''
              for file in LICENSE README.md; do
                [ ! -e ${self}/libs/ezschema/$file ] || { echo "libs/ezschema/$file gives it a second name" >&2; exit 1; }
              done
              touch $out
            '';
            # What of a query must not compile, and the reason the compiler
            # gives for it (libs/ezsqlite/tests/uncompiled.sh).
            ezsqlite-refused = ezsqlite "uncompiled";
            # Its programs on real files, several at once and killed at any
            # moment (libs/ezsqlite/tests/files.sh). Not evidence for any guarantee.
            ezsqlite-files = ezsqlite "files";
            # What the compiler says of a record filled wrong and of a route
            # declared wrong: the reason has to be in it. The laws have the
            # rest (libs/ezschema/laws/RecordsFilledByName.bend,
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
                  echo 'def pair() -> T.Shape():'
                  echo '  T.record([T.field("a", T.text()), T.field("b", T.text())])'
                  echo 'def back(+text: String) -> IO(T.Reply<String>):'
                  echo '  IO.pure(T.Reply<String>, T.Ok{text})'
                  cat
                } > one.bend
                got=$(bend one.bend --check-only 2>&1 || true)
                grep -qF "$1" <<< "$got" || { echo "$got"; echo "not said: $1" >&2; exit 1; }
              }
              says 'ALL PROOFS CHECK' <<'EOF'
              def one() -> T.Of(pair()):
                T.make(pair())("a", "1", "b", "2")
              def two() -> T.Route():
                T.get("/echo/{text}", "echo", "", [T.path(T.field("text", T.text()))], T.text(), back)
              EOF
              says 'TheNextFieldIs<"a", "b">' <<'EOF'
              def one() -> T.Of(pair()):
                T.make(pair())("b", "2", "a", "1")
              EOF
              says 'Next(String.eq(given, "b")' <<'EOF'
              def one() -> T.Of(pair()):
                T.make(pair())("a", "1")
              EOF
              says 'a {name} in the path has no path input' <<'EOF'
              def one() -> T.Route():
                T.get("/echo/{words}", "echo", "", [T.path(T.field("text", T.text()))], T.text(), back)
              EOF
              says 'expected : @+value:U32' <<'EOF'
              def one() -> T.Route():
                T.get("/echo/{text}", "echo", "", [T.path(T.field("text", T.whole()))], T.text(), back)
              EOF
              touch $out
            '';
            # examples/demo on the C lane, on loopback: that the library
            # compiles into a server and answers through ezhttp. Not evidence
            # for any guarantee.
            smoke = pkgs.runCommand "thalia-smoke" {
              nativeBuildInputs = [ bend llvm.clang pkgs.curl pkgs.jq ];
              BEND_LIB = ez.bendLib ./ez.lock.toml;
              BEND_NO_TELEMETRY = "1";
            } ''
              export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
              cp -r ${self} src && chmod -R u+w src && cd src/examples/demo
              bend main.bend -o demo
              ./demo 18766 &
              demo=$!
              at=http://127.0.0.1:18766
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
              asked '{"times":3,"rest":1} 200' -d '{"a":7,"b":2}' $at/divide
              asked '{"detail":"b is 0"} 400' -d '{"a":7,"b":0}' $at/divide
              asked '{"detail":[{"type":"extra_forbidden","loc":["body","c"],"msg":"Extra inputs are not permitted","input":1}]} 422' \
                -d '{"a":7,"b":2,"c":1}' $at/divide
              asked '{"detail":"Method Not Allowed"} 405' -X DELETE $at/echo/hi
              asked '{"detail":"Not Found"} 404' $at/nothing
              curl -s -m 5 $at/openapi.json | jq -e '
                (.paths | keys) == ["/count", "/divide", "/echo/{text}", "/less"]
                and (.components.schemas.Echo.required == ["text", "length"])'
              kill $demo
              touch $out
            '';
          };

          devShells.default = ez.mkShell {
            src = self;
            packages = [
              bend
              bend-cc
              ezBin
              pkgs.python3
            ];
            extraHook = "export BEND_LIBSQLITE=${sqlite}";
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
