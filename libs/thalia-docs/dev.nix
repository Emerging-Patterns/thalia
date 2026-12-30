# What thalia-docs needs to be checked, beside what every package does.
{ pkgs, tested }:
{
  # src/page.bend is that of page/page.html, so its hashes are the page's
  checks.page = tested "tests/page.sh" { tools = [ pkgs.python3 ]; };
  # examples/demo as a server that is asked. Not evidence for any guarantee.
  checks.smoke = tested "tests/smoke.sh" { tools = [ pkgs.curl pkgs.openssl ]; };
}
