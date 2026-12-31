# What thalia-docs needs to be checked, beside what every package does.
{ pkgs, tested }:
{
  # examples/demo as a server that is asked. Not evidence for any guarantee.
  checks.smoke = tested "tests/smoke.sh" { tools = [ pkgs.curl pkgs.openssl ]; };
  # the document kept, beside thalia-auth and both pages. Nor is this
  checks.kept = tested "tests/kept.sh" { tools = [ pkgs.curl ]; };
}
