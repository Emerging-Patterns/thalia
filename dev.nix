# What thalia needs to be checked and worked on, beside what every package does.
{ pkgs, tested, built, web }:
let
  tools = [ pkgs.curl pkgs.jq ];
  program = built "bench/main.bend";
  # what thalia answers otherwise, by its laws: a member that no input is for
  # is refused, and "2" is a whole number
  without = [ "extra fields" ''ID \"2\"'' ];
in {
  inherit tools;
  checks = {
    # What must not compile, and the reason the compiler gives for it.
    refused = tested "tests/uncompiled.sh" { };
    # examples/demo as a server that is asked. Not evidence for any guarantee.
    smoke = tested "tests/smoke.sh" { inherit tools; };
    # bench/main.bend, asked what the web-frameworks benchmark specifies.
    web = web.check { inherit program without; };
  };
  # The table in README.md: measured, or as it was measured last.
  apps = {
    bench = web.bench {
      label = "thalia (Bend)";
      inherit program without;
      beside = [ "axum" "gin" "express" "fastapi" ];
    };
    bench-latest = web.latest "Emerging-Patterns/thalia";
  };
}
