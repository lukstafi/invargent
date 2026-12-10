#!/bin/sh
set -eu

# Check the TeX installation before building. Each pair names a TeX Live
# package and one file it installs. Without one of these files the build
# stops; without libertine, zi4 (inconsolata) or newtxmath, acmart would
# instead fall back to Computer Modern with only a warning. README.md lists
# the same packages, with the tlmgr and apt-get commands that install them.
missing=
command -v latexmk >/dev/null 2>&1 || missing=" latexmk"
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
  echo "build-paper.sh: missing TeX packages:$missing" >&2
  echo "Install them with: tlmgr install$missing" >&2
  echo "README.md gives the Debian and Ubuntu packages." >&2
  exit 1
fi

python3 gen_numbers.py --root "$1" --out .
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
