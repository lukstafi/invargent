#!/usr/bin/env bash
set -euo pipefail

repo_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"

# The pages borrow the template, navigation bar and link-preview script of
# the website they are served beside (lukstafi/lukstafi.github.io). Point
# SITE_DIR at a checkout of it; the default is a sibling of this checkout.
# A worktree has no such sibling when it lives elsewhere, as under
# ~/invargent-worktrees/, so set SITE_DIR=~/lukstafi.github.io there.
site_dir="${SITE_DIR:-$repo_dir/../lukstafi.github.io}"
if [[ ! -f "$site_dir/assets/tufte.html5" ]]; then
  echo "error: no website checkout at $site_dir; set SITE_DIR" >&2
  exit 1
fi
if [[ ! -f "$site_dir/scripts/og_meta.py" ]]; then
  echo "error: missing $site_dir/scripts/og_meta.py (set SITE_DIR to the website checkout; default: $repo_dir/../lukstafi.github.io)" >&2
  exit 1
fi

input_md="${1:-$repo_dir/jca/Herbrand_JCA.md}"
output_html="${2:-$repo_dir/jca/Herbrand_JCA.html}"

if ! command -v pandoc >/dev/null 2>&1; then
  echo "error: pandoc not found on PATH" >&2
  exit 1
fi

if [[ ! -f "$input_md" ]]; then
  echo "error: input file not found: $input_md" >&2
  exit 1
fi

mkdir -p "$(dirname -- "$output_html")"

title="Herbrand Constraint Abduction under Quantifier Prefixes"

# Link-preview meta tags (Open Graph, Twitter card) from the index entry,
# keyed by the page's path relative to the site root, where this
# repository is served under /invargent/.
output_abs="$(cd -- "$(dirname -- "$output_html")" && pwd)/$(basename -- "$output_html")"
og_meta="$(python3 "$site_dir/scripts/og_meta.py" "invargent/${output_abs#"$repo_dir/"}" "$title")"

# Note: use both tex_math_dollars and tex_math_single_backslash so that
# `$...$` and `\(...\)`/`\[...\]` render via MathJax.
pandoc \
  --from=markdown+tex_math_dollars+tex_math_single_backslash \
  --to=html5 \
  --standalone \
  --section-divs \
  --template="$site_dir/assets/tufte.html5" \
  --css="/assets/tufte.css" \
  --css="/assets/pandoc-tufte.css" \
  --css="/assets/site.css" \
  --include-before-body="$site_dir/assets/nav.html" \
  --toc \
  --toc-depth=3 \
  --mathjax="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js" \
  --metadata=pagetitle:"$title" \
  --variable=og-meta:"$og_meta" \
  "$input_md" \
  -o "$output_html"

echo "wrote: $output_html"
