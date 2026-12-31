# What ezsqlite needs to be checked and worked on, beside what every package does.
{ pkgs, tested }:
let
  tools = [ pkgs.python3 ];
  env.BEND_LIBSQLITE = "${pkgs.sqlite.out}/lib/libsqlite3${pkgs.stdenv.hostPlatform.extensions.sharedLibrary}";
in {
  inherit tools env;
  checks = {
    # What must not compile, and the reason the compiler gives for it.
    refused = tested "tests/uncompiled.sh" { inherit env; };
    # Every shape, field and value of ezschema's is here under its name.
    names = tested "tests/names.sh" { };
    # Its programs on real files, several at once and killed at any moment. Not
    # evidence for any guarantee.
    files = tested "tests/files.sh" { inherit tools env; };
    # The binding's ids at the end of their range.
    wrap = tested "tests/wrap.sh" { inherit env; };
    # examples/api, thalia over a file, as a server that is asked. Not evidence
    # either.
    served = tested "tests/served.sh" { tools = [ pkgs.curl pkgs.python3 ]; inherit env; };
  };
}
