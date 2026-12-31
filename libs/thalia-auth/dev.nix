# What thalia-auth needs to be checked, beside what every package does.
{ pkgs, tested }:
{
  # examples/demo as a server that is asked. Not evidence for any guarantee.
  checks = {
    smoke = tested "tests/smoke.sh" { tools = [ pkgs.curl ]; };
    # tests/byroute: routes opened by their ids. Not evidence either.
    byroute = tested "tests/byroute.sh" {
      tools = [ pkgs.curl pkgs.jq pkgs.python3 ];
    };
    # the same of a JavaScript build
    byroute-js = tested "tests/byroute-js.sh" {
      tools = [ pkgs.curl pkgs.jq pkgs.python3 pkgs.bun ];
    };
    # tests/own-error: a 401 of the app's own body. Not evidence either.
    own-error = tested "tests/own-error.sh" { tools = [ pkgs.curl pkgs.jq ]; };
  } // pkgs.lib.optionalAttrs pkgs.stdenv.isLinux {
    # examples/forwarded behind Caddy and Authelia. Not evidence either.
    forwarded = tested "tests/forwarded.sh" {
      tools = [ pkgs.curl pkgs.caddy pkgs.authelia ];
    };
  };
}
