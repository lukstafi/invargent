Every variable that the sources of a test name needs a declaration. The check
reads this file too, so the prefix stands apart from the names here.

  $ P=INVARGENT
  $ check () { ./CheckTestVariables.exe "$@" > found; status=$?; sed "s/$P/P/g" found; return $status; }
  $ mkdir lib more
  $ cat > lib/dune <<END
  > (library (name below))
  > END
  $ echo "let a = Sys.getenv_opt \"${P}_LIBRARY\"" > lib/deep.ml
  $ cat > dune <<END
  > (library (name near) (modules near) (libraries unix below))
  > (executable (name run) (modules run) (libraries near))
  > (test (name t) (modules t helper)
  >  (deps (env_var ${P}_DECLARED) run.exe data.tsv))
  > (rule (alias runtest) (deps (:script s.py) (glob_files more/*.{py,txt}))
  >  (action (setenv ${P}_SET 1 (run python3 %{script}))))
  > (rule (alias paper) (action (run python3 by_hand.py)))
  > END
  $ echo 'let b = 1' > near.ml
  $ echo 'let c = 1' > run.ml
  $ cat > t.ml <<END
  > let d = Sys.getenv "${P}_DECLARED", Sys.getenv_opt "OTHER"
  > END
  $ cat > helper.ml <<END
  > let limit () = Sys.getenv_opt "${P}_LIMIT"
  > END
  $ cat > s.py <<END
  > import os
  > copy = dict(os.environ, A="1")
  > os.environ["${P}_SET"], os.environ.get('FIRST'), ("SECOND" not in os.environ)
  > END
  $ echo "# ${P}_COMMENT" > more/m.py
  $ check dune lib/dune -- t.ml helper.ml run.ml near.ml lib/deep.ml s.py more/m.py
  dune:3: this has no (env_var P_LIBRARY) in its deps, but lib/deep.ml:1 names the variable
  dune:3: this has no (env_var P_LIMIT) in its deps, but helper.ml:1 names the variable
  dune:3: this has no (env_var OTHER) in its deps, but t.ml:1 names the variable
  dune:5: this has no (env_var FIRST) in its deps, but s.py:3 names the variable
  dune:5: this has no (env_var P_COMMENT) in its deps, but more/m.py:1 names the variable
  dune:5: this has no (env_var SECOND) in its deps, but s.py:3 names the variable
  [1]

A cram test counts with or without a stanza, and so does a command in the dune
file.

  $ echo "${P}_CRAM" > one.t
  $ echo "${P}_CRAM" > two.t
  $ cat > dune <<END
  > (cram (applies_to one))
  > (rule (alias runtest) (action (system "echo ${P}_SHELL")))
  > END
  $ check dune -- one.t two.t
  dune:1: this has no (env_var P_CRAM) in its deps, but one.t:1 names the variable
  dune:2: this has no (env_var P_SHELL) in its deps, but dune:2 names the variable
  two.t:1: this has no (env_var P_CRAM) in its deps, but two.t:1 names the variable
  [1]

The programs of a command count wherever their names stand, and a path in an
action starts from the directory that the action enters.

  $ echo "os.environ['${P}_SCRIPT']" > lib/s.py
  $ echo "let e = Sys.getenv \"${P}_PROGRAM\"" > run.ml
  $ cat > dune <<END
  > (executable (name run) (public_name tool) (modules run))
  > (rule (alias runtest) (action (system "python3 %{dep:lib/s.py}")))
  > (rule (alias runtest) (action (chdir lib (run python3 s.py))))
  > (rule (alias runtest) (action (run %{bin:tool})))
  > (rule (alias runtest) (action (run %{ocaml} %{dep:run.ml})))
  > (rule (alias runtest) (deps run.ml) (action (run %{ocaml} %{deps})))
  > END
  $ check dune -- lib/s.py run.ml
  dune:2: this has no (env_var P_SCRIPT) in its deps, but lib/s.py:1 names the variable
  dune:3: this has no (env_var P_SCRIPT) in its deps, but lib/s.py:1 names the variable
  dune:4: this has no (env_var P_PROGRAM) in its deps, but run.ml:1 names the variable
  dune:5: this has no (env_var P_PROGRAM) in its deps, but run.ml:1 names the variable
  dune:6: this has no (env_var P_PROGRAM) in its deps, but run.ml:1 names the variable
  [1]

Only the rule that counts the lines of the checker may name its modules as data.

  $ mkdir -p src doc/icfp27
  $ echo 'let path = Sys.getenv "PATH"' > src/Smt.ml
  $ echo 'pass' > doc/icfp27/test_gen_numbers.py
  $ echo '(rule (alias runtest) (deps test_gen_numbers.py ../../src/Smt.ml))' > doc/icfp27/dune
  $ echo '(rule (alias runtest) (deps src/Smt.ml))' > dune
  $ check dune doc/icfp27/dune -- src/Smt.ml doc/icfp27/test_gen_numbers.py
  dune:1: this has no (env_var PATH) in its deps, but src/Smt.ml:1 names the variable
  [1]

A form that could hide a variable is refused.

  $ echo '(rule (alias runtest) (action (run python3 %{dep:s.py})))' > dune
  $ refuse () { echo "$1" > s.py; check dune -- s.py; }
  $ refuse "name = '${P}_' + suffix"
  s.py:1: cannot tell which variable this names: P_
  [1]
  $ refuse 'from os import environ'
  s.py:1: cannot tell which variable this names: environ
  [1]
  $ refuse 'os.environ.get(name)'
  s.py:1: cannot tell which variable this names: environ
  [1]
  $ refuse 'os.getenv(name)'
  s.py:1: cannot tell which variable this names: getenv
  [1]
  $ refuse "os.getenv('${P}_A' + suffix)"
  s.py:1: cannot tell which variable this names: getenv
  dune:1: this has no (env_var P_A) in its deps, but s.py:1 names the variable
  [1]
  $ refuse "os.environ.get('${P}_A' '_B')"
  s.py:1: cannot tell which variable this names: environ
  dune:1: this has no (env_var P_A) in its deps, but s.py:1 names the variable
  [1]
  $ refuse "os.environ['${P}_A' if x else name]"
  s.py:1: cannot tell which variable this names: environ
  dune:1: this has no (env_var P_A) in its deps, but s.py:1 names the variable
  [1]
  $ refuse 'if "A" in os.environ.get(name, ""): pass'
  s.py:1: cannot tell which variable this names: if "A" in os.environ.
  [1]
  $ refuse 'x = "A" "B" in os.environ'
  s.py:1: cannot tell which variable this names: environ
  [1]
  $ refuse 'dict(os.environ.get(name))'
  s.py:1: cannot tell which variable this names: environ
  [1]
  $ refuse 'let x = Sys.getenv_opt (sweep ^ "_DIR")'
  s.py:1: cannot tell which variable this names: getenv_opt
  [1]
  $ refuse 'let x = Sys.getenv_opt some_variable'
  s.py:1: cannot tell which variable this names: getenv_opt
  [1]

So is a source that the check cannot find or cannot tell from data.

  $ stanza () { echo "$1" > dune; check dune -- t.ml lib/s.py; }
  $ stanza '(test (name t) (modules t gone))'
  dune:1: gone.ml is not among the sources. Add it to the rule of CheckTestVariables in src/dune
  [1]
  $ echo '(test (name probe))' > lib/dune
  $ check lib/dune -- t.ml
  lib/dune:1: the stanza lists no modules, and no OCaml file of its directory is among the sources
  [1]
  $ stanza '(test (name t) (modules :standard))'
  dune:1: cannot tell which modules :standard are
  [1]
  $ stanza '(rule (alias runtest) (action (run gone.exe)))'
  dune:1: no stanza builds gone.exe
  [1]
  $ stanza '(rule (alias runtest) (deps script.sh))'
  dune:1: cannot tell whether script.sh is a program: say in src/CheckTestVariables.ml
  [1]
  $ stanza '(rule (alias runtest) (deps (package p)))'
  dune:1: unknown kind of dependency
  [1]
  $ stanza '(cram (deps a.tsv))'
  dune:1: a cram stanza has to apply to one test
  [1]
