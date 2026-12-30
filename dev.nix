# What thalia needs to be checked and worked on, beside what every package does.
{ pkgs, tested }:
let tools = [ pkgs.curl pkgs.jq ];
in {
  inherit tools;
  checks = {
    # What must not compile, and the reason the compiler gives for it.
    refused = tested "tests/uncompiled.sh" { };
    # examples/demo as a server that is asked. Not evidence for any guarantee.
    smoke = tested "tests/smoke.sh" { inherit tools; };
  };
}
