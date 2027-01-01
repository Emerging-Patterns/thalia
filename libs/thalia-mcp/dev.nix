# What thalia-mcp needs to be checked, beside what every package does.
{ pkgs, tested }:
let
  tools = [ pkgs.curl pkgs.jq ];
in {
  checks = {
    # examples/demo as a server, asked as MCP tools and over HTTP. Not evidence
    # for any guarantee.
    smoke = tested "tests/smoke.sh" { inherit tools; };
    # An API behind a token, with a route left out. Not evidence either.
    guarded = tested "tests/guarded.sh" { inherit tools; };
  };
}
