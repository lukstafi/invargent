#!/bin/sh
set -eu
python3 gen_numbers.py --root "$1" --out .
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
