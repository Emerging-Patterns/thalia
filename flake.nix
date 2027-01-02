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
  # its bench/web: the web-frameworks benchmark, for a program and known servers
  inputs.ezhttp = {
    url = "github:Emerging-Patterns/ezhttp";
    inputs.nixpkgs.follows = "nixpkgs";
    inputs.bend.follows = "bend";
    inputs.ez.follows = "ez";
  };

  outputs = { self, nixpkgs, ... }@inputs:
    let
      inherit (nixpkgs) lib;
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      forEach = lib.genAttrs systems;
      outputsFor = system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          version = "0.37.0"; # x-release-please-version
          ez = inputs.ez.lib.${system};
          ezBin = inputs.ez.packages.${system}.default;
          bend = inputs.bend.packages.${system}.default;
          bolt = ez.toolPackage { name = "bolt"; src = self; inherit bend; wrapFlags = ez.rtsFlags bend [ "--gpu" "off" ]; };
          bend-cc = ez.bend-cc;
          inherit (pkgs.llvmPackages_19) clang;
          # each package and its folder; the root is one too
          folders = { thalia = "."; } // lib.mapAttrs (name: _: "libs/${name}") (builtins.readDir ./libs);
          # what those with a dev.nix say of themselves in it, given what they ask for
          asked = file: args: let its = import file; in its (builtins.intersectAttrs (builtins.functionArgs its) args);
          dev = lib.mapAttrs (name: folder: asked (./. + "/${folder}/dev.nix") {
            inherit pkgs;
            inherit (inputs.ezhttp.lib.${system}) web;
            # a program of the package
            built = file: pkgs.runCommand "${name}-${lib.removeSuffix ".bend" (baseNameOf file)}" {
              nativeBuildInputs = [ bend clang ];
              src = lib.fileset.toSource { root = ./.; fileset = lib.fileset.fileFilter (it: it.hasExt "bend") ./.; };
              BEND_LIB = ez.bendLib ./ez.lock.toml;
              BEND_NO_TELEMETRY = "1";
            } ''
              export HOME=$TMPDIR CC=${clang}/bin/clang
              cp -r $src src && chmod -R u+w src
              bend src/${folder}/${file} -o $out
            '';
            # a check: one of the package's test scripts, on a copy of the tree
            tested = script: { tools ? [ ], env ? { } }: pkgs.runCommand "${name}-${baseNameOf script}" (env // {
              nativeBuildInputs = [ bend clang ] ++ tools;
              BEND_LIB = ez.bendLib ./ez.lock.toml;
              BEND_NO_TELEMETRY = "1";
            }) ''
              export HOME=$TMPDIR CC=${clang}/bin/clang
              cp -r ${self} src && chmod -R u+w src
              bash src/${folder}/${script}
              touch $out
            '';
          }) (lib.filterAttrs (_: folder: lib.pathExists (./. + "/${folder}/dev.nix")) folders);
          every = lib.attrValues dev;
        in {
          packages = {
            inherit bend bend-cc;
            ez = ezBin;
            inherit bolt;
          };

          # the proofs and the lint of every package, and each one's own checks
          checks = {
            proofs = ez.mkProofs { ez = ezBin; src = self; };
            lint = ez.mkLint { src = self; };
            docs = ez.mkDocCheck { src = self; };
          } // lib.concatMapAttrs (name: its:
            lib.mapAttrs' (check: lib.nameValuePair "${name}-${check}") its.checks) dev;

          # what each has to run, by its name there
          apps = lib.concatMapAttrs (_: its: lib.mapAttrs
            (_: command: { type = "app"; program = lib.getExe command; }) (its.apps or { })) dev;

          devShells.default = (ez.mkShell {
            src = self;
            packages = [ bend bend-cc ezBin ] ++ lib.concatMap (its: its.tools or [ ]) every;
          }).overrideAttrs (lib.mergeAttrsList (map (its: its.env or { }) every));
        };
      perSystem = forEach outputsFor;
      each = name: forEach (system: perSystem.${system}.${name});
    in {
      packages = each "packages";
      checks = each "checks";
      apps = each "apps";
      devShells = each "devShells";
    };
}
