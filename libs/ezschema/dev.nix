# What ezschema needs to be checked, beside what every package does.
{ tested, ... }: {
  # ez names a member of a workspace by its files without LICENSE and README.md,
  # and a package that `ez add` takes by its files with them. This one is taken
  # both ways and has to be one package, so its two files have other names.
  checks.one-name = tested "tests/one_name.sh" { };
}
