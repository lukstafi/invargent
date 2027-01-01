`dune test` runs every test, the rules with an alias, and what these depend on.
Only the rules that somebody has to ask for, as with `dune build @paper`, need
no sandbox.

  $ cat > dune <<'EOF'
  > ; (test (name in_a_comment))
  > (library (name lib))
  > (rule (alias runtest) (deps (sandbox always preserve_file_kind) a.py)
  >  (action (run python3 a.py)))
  > (rule (alias runtest) (deps b.py) (action (run python3 b.py)))
  > (rule (alias runtest-t) (deps (sandbox always) c.py)
  >  (action (run python3 c.py)))
  > (rule (alias paper) (action (run python3 "(sandbox")))
  > (alias (name runtest) (deps (alias ../doc/pdf)))
  > (rule (alias pdf) (action (run python3 d.py)))
  > (test (name t) (deps (sandbox always preserve_file_kind)))
  > (test (name u))
  > (cram (deps lib.exe))
  > (cram (deps (sandbox none)))
  > EOF
  $ ./CheckTestSandboxes.exe dune -- dune | cut -d' ' -f1-4
  dune:5: this has no
  dune:6: this has no
  dune:12: this has no
  dune:14: this has no
  dune:10: this has no

The list of files to check has to match the tree.

  $ echo '(test (name t) (deps (sandbox always preserve_file_kind)))' > dune
  $ ./CheckTestSandboxes.exe dune -- dune
  $ ./CheckTestSandboxes.exe dune gone/dune -- dune new/dune
  gone/dune: missing from the tree
  new/dune: not checked. Add it to the rule of CheckTestSandboxes in src/dune
  [1]

What could hide a test is refused.

  $ refuse () { printf '%s\n' "$1" > dune; ./CheckTestSandboxes.exe dune -- dune; }
  $ refuse '(subdir more (test (name t)))'
  dune:1: unknown stanza subdir: say in src/CheckTestSandboxes.ml whether it can run a test
  [1]
  $ refuse '(library (name l) (inline_tests))'
  dune:1: inline_tests are not supported
  [1]
  $ refuse '(test (name t) (deps (include deps.sexp)))'
  dune:1: the deps of a test may not come from another file
  [1]
  $ refuse '(rule (alias %{env:X=runtest}) (action (progn)))'
  dune:1: cannot tell which alias %{env:X=runtest} is
  [1]
  $ refuse '(alias (name runtest) (deps (alias doc/paper/.)))'
  dune:1: cannot tell which alias doc/paper/. is
  [1]
  $ refuse '(alias (name runtest) (deps (alias "doc/\112aper")))'
  dune:1: unsupported escape in a string
  [1]
  $ refuse '(library (name l))'
  no test found
  [1]
