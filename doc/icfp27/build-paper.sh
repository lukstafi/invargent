#!/bin/sh
# Dune runs this script in a private directory with absent TeX outputs.
# A manual build may overwrite regular files. No other destination kinds
# are supported or checked (redirection follows links and opens FIFOs,
# devices and descriptor paths). Only @paper copies sandbox outputs back.
set -eu

if ! command -v latexmk >/dev/null 2>&1; then
  echo "build-paper.sh: latexmk is missing. Install it with: tlmgr install latexmk" >&2
  echo "README.md lists the other TeX packages the paper needs." >&2
  exit 1
fi

python3 gen_numbers.py --root "$1" --out .
# A failed count must leave the previous macro intact in a manual build.
checker_lines=$(ocaml count_checker.ml "$1")
printf '%s\n' "$checker_lines" > checker-lines.tex
# -outdir and -auxdir override any .latexmkrc, so paper.log and paper.pdf
# land here, where the font check and the @paper copy look for them.
if latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=. -auxdir=. \
  paper.tex; then
  # Without libertine, zi4 (inconsolata) or newtxmath, acmart falls back to
  # Computer Modern and only warns. Its warning names what pdflatex missed.
  status=0
  grep "Class acmart Warning: You do not have" paper.log >&2 || status=$?
  case $status in
    0)
      echo "build-paper.sh: acmart fell back to Computer Modern fonts." >&2
      echo "Install the packages named above (README.md lists them all)." >&2
      exit 1 ;;
    1) exit 0 ;;
    *)
      echo "build-paper.sh: cannot read paper.log to check acmart's fonts." >&2
      exit 1 ;;
  esac
fi

# The build failed, and pdflatex stops at the first missing file. Name every
# required package whose file kpsewhich cannot find, so that one install
# covers them all. Each pair names a TeX Live package and one file it
# installs. README.md lists the same packages, with the tlmgr and apt-get
# commands that install them. A path that only .latexmkrc adds is invisible
# here, so this list is advice and the build's own error is the verdict.
missing=
for pair in acmart:acmart.cls acmart:ACM-Reference-Format.bst \
  booktabs:booktabs.sty caption:caption.sty cmap:cmap.sty \
  comment:comment.sty environ:environ.sty everyshi:everyshi.sty \
  fancyvrb:fancyvrb.sty float:float.sty fontaxes:fontaxes.sty \
  hyperxmp:hyperxmp.sty ifmtarg:ifmtarg.sty inconsolata:zi4.sty \
  kastrup:binhex.tex libertine:libertine.sty mathpartir:mathpartir.sty \
  microtype:microtype.sty ncctools:manyfoot.sty newtx:newtxmath.sty \
  newunicodechar:newunicodechar.sty pgf:tikz.sty tcolorbox:tcolorbox.sty \
  totpages:totpages.sty trimspaces:trimspaces.sty upquote:upquote.sty \
  xcolor:xcolor.sty xkeyval:xkeyval.sty xstring:xstring.sty; do
  pkg=${pair%%:*}
  case " $missing " in *" $pkg "*) continue ;; esac
  # Search the paths that pdflatex and bibtex search, TEXINPUTS_pdflatex included.
  case $pair in *.bst) prog=bibtex ;; *) prog=pdflatex ;; esac
  kpsewhich --progname=$prog "${pair#*:}" >/dev/null 2>&1 || missing="$missing $pkg"
done
if [ -n "$missing" ]; then
  echo "build-paper.sh: kpsewhich cannot find these TeX packages:$missing" >&2
  echo "Install them with: tlmgr install$missing" >&2
  echo "README.md gives the Debian and Ubuntu packages." >&2
fi
exit 1
