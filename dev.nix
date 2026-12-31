# What thalia needs to be checked and worked on, beside what every package does.
{ pkgs, tested, built, web }:
let
  tools = [ pkgs.curl pkgs.jq ];
  validating = pkgs.python3.withPackages (python: [ python.openapi-spec-validator ]);
  program = built "bench/main.bend";
  # what thalia answers otherwise, by its laws: a member that no input is for
  # is refused, and "2" is a whole number
  without = [ "extra fields" ''ID \"2\"'' ];
in {
  tools = tools ++ [ validating ];
  checks = {
    # What must not compile, and the reason the compiler gives for it.
    refused = tested "tests/uncompiled.sh" { };
    # A JavaScript build lives through large bodies on the stack it is given.
    stack = tested "tests/stack.sh" { tools = [ pkgs.bun pkgs.python3 ]; };
    # A list of 100 routes builds and is served.
    many = tested "tests/many.sh" { inherit tools; };
    # What a route behind a need refuses with. Not evidence either.
    needs = tested "tests/needs.sh" { inherit tools; };
    # examples/demo as a server that is asked. Not evidence for any guarantee.
    smoke = tested "tests/smoke.sh" { inherit tools; };
    # examples/mcp, asked as MCP tools and over HTTP. Not evidence either.
    mcp = tested "tests/mcp.sh" { inherit tools; };
    # /openapi.json against the OpenAPI 3.1 schema. Not evidence either.
    document = tested "tests/document.sh" { tools = [ pkgs.jq validating ]; };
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
