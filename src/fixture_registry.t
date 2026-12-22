Only listing mode reads the expected rejections and required verdicts.

  $ ./CheckProgramFlags.exe --list FixtureRegistry.ml ../bench/programs.tsv > /dev/null

The listing gives one search per fixture, so -auto never reaches it.

  $ ./CheckProgramFlags.exe --list FixtureRegistry.ml ../bench/programs.tsv | grep -e -auto
  [1]

An empty issue would look like a fixture with no expected rejection.

  $ OCAMLRUNPARAM=b=0 ./CheckProgramFlags.exe --list /dev/stdin /dev/null <<'EOF'
  > let fixtures = [fixture "sample"]
  > let expected_rejections = ["sample", ""]
  > let must_decide = []
  > EOF
  Fatal error: exception Failure("empty expected_rejections issue for sample")
  [2]
