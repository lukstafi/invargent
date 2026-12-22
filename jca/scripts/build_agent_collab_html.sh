#!/usr/bin/env bash
set -euo pipefail

# Usage: build_agent_collab_html.sh [input.md ...]
# Select by exact Markdown basename or path. Paths can be absolute or
# relative to the current directory or agent-collab. Selection is limited
# to the entries below and reviews/*.md. With no arguments, build them all.

repo_dir="$(CDPATH= cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"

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
collab_dir="$repo_dir/jca/agent-collab"

if ! command -v pandoc >/dev/null 2>&1; then
  echo "error: pandoc not found on PATH" >&2
  exit 1
fi

# Build function for a single markdown file
build_html() {
  local input_md="$1"
  local output_html="$2"
  local title="$3"

  if [[ ! -f "$input_md" ]]; then
    echo "warning: input file not found: $input_md" >&2
    return 1
  fi

  mkdir -p "$(dirname -- "$output_html")"

  # Link-preview meta tags (Open Graph, Twitter card) from the index entry.
  local og_meta
  og_meta="$(python3 "$site_dir/scripts/og_meta.py" "invargent/${output_html#"$repo_dir/"}" "$title")"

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
}

# Each registration keeps the input, output and title together.
pages=()
register_page() {
  pages+=("$@")
}

# Build main collaboration papers
register_page \
  "$collab_dir/collab-paper-claude.md" \
  "$collab_dir/collab-paper-claude.html" \
  "JCAQP Undecidability Analysis - Claude"

register_page \
  "$collab_dir/collab-paper-codex.md" \
  "$collab_dir/collab-paper-codex.html" \
  "JCAQP Undecidability Analysis - Codex"

register_page \
  "$collab_dir/round-8-reassessment.md" \
  "$collab_dir/round-8-reassessment.html" \
  "JCA Existence over T(F), Round 8: Reassessment"

register_page \
  "$collab_dir/round-9-subsumption-bottleneck.md" \
  "$collab_dir/round-9-subsumption-bottleneck.html" \
  "JCA Existence over T(F), Round 9: The Subsumption Bottleneck"

register_page \
  "$collab_dir/round-10-witness-generalization.md" \
  "$collab_dir/round-10-witness-generalization.html" \
  "JCA Existence over T(F), Round 10: Witness Generalization"

register_page \
  "$collab_dir/round-11-witness-bounds.md" \
  "$collab_dir/round-11-witness-bounds.html" \
  "JCA Existence over T(F), Round 11: Witness Bounds and a Constant-Test Fragment"

register_page \
  "$collab_dir/round-12-same-shape.md" \
  "$collab_dir/round-12-same-shape.html" \
  "JCA Round 12: How Much Tree Shape Do Two Branches Need?"

register_page \
  "$collab_dir/round-13-forced-copies.md" \
  "$collab_dir/round-13-forced-copies.html" \
  "JCA Round 13: What Forces the Next Copy?"

register_page \
  "$collab_dir/round-14-undecidability.md" \
  "$collab_dir/round-14-undecidability.html" \
  "JCA Round 14: Ordinary Finite-Term Joint Constraint Abduction Is Undecidable"

register_page \
  "$collab_dir/round-14-four-branches.md" \
  "$collab_dir/round-14-four-branches.html" \
  "JCA Round 14: Four Branches over One Binary Constructor"

register_page \
  "$collab_dir/round-15-constructor-free.md" \
  "$collab_dir/round-15-constructor-free.html" \
  "JCA Round 15: Constructor-Free Input Is Undecidable"

register_page \
  "$collab_dir/round-16-fixed-flat.md" \
  "$collab_dir/round-16-fixed-flat.html" \
  "JCA Round 16: A Fixed Number of Constructor-Free Branches"

register_page \
  "$collab_dir/round-17-three-branches.md" \
  "$collab_dir/round-17-three-branches.html" \
  "JCA Round 17: Three Branches over One Binary Constructor and One Constant"

register_page \
  "$collab_dir/round-18-signature-boundary.md" \
  "$collab_dir/round-18-signature-boundary.html" \
  "JCA Round 18: The Constructor Arity Boundary"

register_page \
  "$collab_dir/round-19-designated-parameters.md" \
  "$collab_dir/round-19-designated-parameters.html" \
  "JCA Round 19: Designated Parameters and Two-Branch Prefix Hardness"

register_page \
  "$collab_dir/round-20-one-branch.md" \
  "$collab_dir/round-20-one-branch.html" \
  "JCA Round 20: One Implication under an Alternating Prefix"

register_page \
  "$collab_dir/round-21-one-input.md" \
  "$collab_dir/round-21-one-input.html" \
  "JCA Round 21: When the Premise Can Test the Output"

register_page \
  "$collab_dir/round-22-ground-tests.md" \
  "$collab_dir/round-22-ground-tests.html" \
  "JCA Round 22: Testing an Output against a Ground Tree"

register_page \
  "$collab_dir/round-23-two-rigid.md" \
  "$collab_dir/round-23-two-rigid.html" \
  "JCA Round 23: Two Rigid Equations Fit in Two Ordinary Branches"

register_page \
  "$collab_dir/round-24-two-branches.md" \
  "$collab_dir/round-24-two-branches.html" \
  "JCA Round 24: Two Ordinary Branches Are Undecidable"

register_page \
  "$collab_dir/round-25-binary.md" \
  "$collab_dir/round-25-binary.html" \
  "JCA Round 25: The Exact Branch Threshold over One Binary Constructor and One Constant"

register_page \
  "$collab_dir/round-26-fixed-template.md" \
  "$collab_dir/round-26-fixed-template.html" \
  "JCA Round 26: A Fixed Pair of Implications Can Recognize a Machine Language"

register_page \
  "$collab_dir/round-27-joint-pins.md" \
  "$collab_dir/round-27-joint-pins.html" \
  "JCA Round 27: A Conclusion Can Bound the Search for an Output Strategy"

register_page \
  "$collab_dir/round-27-colouring.md" \
  "$collab_dir/round-27-colouring.html" \
  "JCA Round 27 Companion: Running the y = z Graph-Colouring Reduction"

register_page \
  "$collab_dir/round-28-compression.md" \
  "$collab_dir/round-28-compression.html" \
  "JCA Round 28: Every Successful One-Branch Strategy Has a Bounded Witness"

register_page \
  "$collab_dir/round-29-small-dags.md" \
  "$collab_dir/round-29-small-dags.html" \
  "JCA Round 29: One Quantified Branch Has Polynomial-Size Certificates"

register_page \
  "$collab_dir/round-30-monadic.md" \
  "$collab_dir/round-30-monadic.html" \
  "JCA Round 30: One Quantified Implication Is NP-Complete on Every Nontrivial Signature"

register_page \
  "$collab_dir/round-31-leading.md" \
  "$collab_dir/round-31-leading.html" \
  "JCA Round 31: One Branch with Designated Variables and Leading Fresh Parameters"

register_page \
  "$collab_dir/round-32-carriers.md" \
  "$collab_dir/round-32-carriers.html" \
  "JCA Round 32: What a Designated Witness Can Read Through Another Move"

register_page \
  "$collab_dir/round-33-carrier-reduction.md" \
  "$collab_dir/round-33-carrier-reduction.html" \
  "JCA Round 33: One Branch and One Restricted Carrier Can Test a Proof Twice"

register_page \
  "$collab_dir/round-34-one-read.md" \
  "$collab_dir/round-34-one-read.html" \
  "JCA Round 34: Removing One Permitted Read Makes One Branch Undecidable"

register_page \
  "$collab_dir/round-35-required-example.md" \
  "$collab_dir/round-35-required-example.html" \
  "JCA Round 35: One Required Example, Partial or Fully Specified"

register_page \
  "$collab_dir/round-36-linear-examples.md" \
  "$collab_dir/round-36-linear-examples.html" \
  "JCA Round 36: Independent Blanks versus One Repeated Blank"

register_page \
  "$collab_dir/round-37-comparable.md" \
  "$collab_dir/round-37-comparable.html" \
  "JCA Round 37: Polynomial Certificates for Arbitrary Weak Presentations"

register_page \
  "$collab_dir/round-38-weak-solved.md" \
  "$collab_dir/round-38-weak-solved.html" \
  "JCA Round 38: A Single Forbidden Read with Only the Weak Escape Test"

register_page \
  "$collab_dir/round-39-weak-conjunctions.md" \
  "$collab_dir/round-39-weak-conjunctions.html" \
  "JCA Round 39: One Forbidden Read for Arbitrary Weak Conjunctions"

register_page \
  "$collab_dir/round-40-reflexive.md" \
  "$collab_dir/round-40-reflexive.html" \
  "JCA Round 40: The Reflexive Escape Order with Prior Substituted Parameters"

register_page \
  "$collab_dir/round-41-monadic-reads.md" \
  "$collab_dir/round-41-monadic-reads.html" \
  "JCA Round 41: Checking a Monadic Answer with a Bounded Number of Exceptional Reads"

register_page \
  "$collab_dir/round-42-maximal.md" \
  "$collab_dir/round-42-maximal.html" \
  "JCA Round 42: Deciding and Maximizing Answers Above a Supplied Example"

register_page \
  "$collab_dir/round-43-infinite-maxima.md" \
  "$collab_dir/round-43-infinite-maxima.html" \
  "JCA Round 43: The Maximal Answers in Thesis Example 4.3"

register_page \
  "$collab_dir/round-44-common-witness.md" \
  "$collab_dir/round-44-common-witness.html" \
  "JCA Round 44: A Single Consistency Witness for All Branches"

register_page \
  "$collab_dir/round-45-tiling.md" \
  "$collab_dir/round-45-tiling.html" \
  "JCA Round 45: Tiling an Exponential Square Inside a Common Ground Row"

register_page \
  "$collab_dir/round-46-two-observations.md" \
  "$collab_dir/round-46-two-observations.html" \
  "JCA Round 46: Two Compatible Input-Only Implications are NEXP-complete"

register_page \
  "$collab_dir/round-47-nested.md" \
  "$collab_dir/round-47-nested.html" \
  "JCA Round 47: A Chain of Input Premises Admits a Polynomial Algorithm"

register_page \
  "$collab_dir/round-48-programs.md" \
  "$collab_dir/round-48-programs.html" \
  "JCA Round 48: Two Implications Are the Typing Constraint of a Two-Case Match"

register_page \
  "$collab_dir/round-49-ground-edges.md" \
  "$collab_dir/round-49-ground-edges.html" \
  "JCA Round 49: Ground Hypotheses Need No Wrapper"

register_page \
  "$collab_dir/round-50-sources-audit.md" \
  "$collab_dir/round-50-sources-audit.html" \
  "JCA Round 50: Source audit, signature assumptions, two rigid equations, and the thesis numeric sort"

# Build all review files
register_page \
  "$collab_dir/thesis-review-1.md" \
  "$collab_dir/thesis-review-1.html" \
  "What a branch witnesses: revisiting the InvarGenT thesis"

register_page \
  "$collab_dir/thesis-review-2.md" \
  "$collab_dir/thesis-review-2.html" \
  "A complete combination theorem and the convergence of predicate inference"

register_page \
  "$collab_dir/thesis-review-2-correspondence.md" \
  "$collab_dir/thesis-review-2-correspondence.html" \
  "Theorem 4.5R against JCA/Thesis: line-by-line correspondence and compatibility proofs"

register_page \
  "$collab_dir/thesis-review-3.md" \
  "$collab_dir/thesis-review-3.html" \
  "When the induction jump drops an inductive postcondition"

register_page \
  "$collab_dir/thesis-review-4.md" \
  "$collab_dir/thesis-review-4.html" \
  "What it takes to prove a min or max postcondition"

register_page \
  "$collab_dir/thesis-review-5.md" \
  "$collab_dir/thesis-review-5.html" \
  "The parameter an induction jump has to remember"

register_page \
  "$collab_dir/thesis-review-6.md" \
  "$collab_dir/thesis-review-6.html" \
  "How far can a recursive call move the cap?"

register_page \
  "$collab_dir/thesis-review-7.md" \
  "$collab_dir/thesis-review-7.html" \
  "Recovering a cap from two constructors"

register_page \
  "$collab_dir/thesis-review-8.md" \
  "$collab_dir/thesis-review-8.html" \
  "When both ends of a recursive result interval move"

register_page \
  "$collab_dir/thesis-review-9.md" \
  "$collab_dir/thesis-review-9.html" \
  "Extracting an input bound from a recursive caller"

register_page \
  "$collab_dir/thesis-review-10.md" \
  "$collab_dir/thesis-review-10.html" \
  "When can the induction jump reuse a failed guess?"

register_page \
  "$collab_dir/thesis-review-11.md" \
  "$collab_dir/thesis-review-11.html" \
  "Which calls can one convex recursive invariant cover?"

register_page \
  "$collab_dir/thesis-review-12.md" \
  "$collab_dir/thesis-review-12.html" \
  "When a recursive result stops being a pair of equal indices"

register_page \
  "$collab_dir/thesis-review-13.md" \
  "$collab_dir/thesis-review-13.html" \
  "Feeding a supplier’s result bounds back to the recursive input"

register_page \
  "$collab_dir/thesis-review-14.md" \
  "$collab_dir/thesis-review-14.html" \
  "What the induction jump loses when two supplier caps cross"

register_page \
  "$collab_dir/thesis-review-15.md" \
  "$collab_dir/thesis-review-15.html" \
  "Which rates must a recursive postcondition remember?"

register_page \
  "$collab_dir/thesis-review-16.md" \
  "$collab_dir/thesis-review-16.html" \
  "A recursive package that fails before the induction jump"

register_page \
  "$collab_dir/thesis-review-17.md" \
  "$collab_dir/thesis-review-17.html" \
  "Checking a caller after inferring the package it opens"

register_page \
  "$collab_dir/thesis-review-18.md" \
  "$collab_dir/thesis-review-18.html" \
  "Which caller observations can guide the induction jump?"

register_page \
  "$collab_dir/thesis-review-19.md" \
  "$collab_dir/thesis-review-19.html" \
  "Which result index should the induction jump keep?"

register_page \
  "$collab_dir/thesis-review-20.md" \
  "$collab_dir/thesis-review-20.html" \
  "When must a guarded call constrain an input type?"

register_page \
  "$collab_dir/thesis-review-21.md" \
  "$collab_dir/thesis-review-21.html" \
  "What happens to a recursive call behind an impossible guard?"

register_page \
  "$collab_dir/thesis-review-22.md" \
  "$collab_dir/thesis-review-22.html" \
  "When the guard needs a second recursive postcondition"

register_page \
  "$collab_dir/thesis-review-23.md" \
  "$collab_dir/thesis-review-23.html" \
  "When does a recursive package have a least postcondition?"

register_page \
  "$collab_dir/thesis-review-24.md" \
  "$collab_dir/thesis-review-24.html" \
  "Where the induction jump loses the state index"

register_page \
  "$collab_dir/thesis-review-25.md" \
  "$collab_dir/thesis-review-25.html" \
  "Two calls at the same state can need different package parameters"

register_page \
  "$collab_dir/thesis-review-26.md" \
  "$collab_dir/thesis-review-26.html" \
  "Which calls make a fixed postcondition usable?"

register_page \
  "$collab_dir/thesis-review-27.md" \
  "$collab_dir/thesis-review-27.html" \
  "Choosing one package parameter for every use of an opening"

register_page \
  "$collab_dir/thesis-review-28.md" \
  "$collab_dir/thesis-review-28.html" \
  "Which observations can a recursive call use to choose its interval?"

register_page \
  "$collab_dir/thesis-review-29.md" \
  "$collab_dir/thesis-review-29.html" \
  "Choosing a recursive interval from the input state"

register_page \
  "$collab_dir/thesis-review-30.md" \
  "$collab_dir/thesis-review-30.html" \
  "Which recursive interval witnesses can InvarGenT infer?"

register_page \
  "$collab_dir/thesis-review-31.md" \
  "$collab_dir/thesis-review-31.html" \
  "Choosing a recursive witness from an input bound"

register_page \
  "$collab_dir/thesis-review-32.md" \
  "$collab_dir/thesis-review-32.html" \
  "Choosing a recursive key when the interval and its guard move"

register_page \
  "$collab_dir/thesis-review-33.md" \
  "$collab_dir/thesis-review-33.html" \
  "When can two typings determine one recursive result?"

register_page \
  "$collab_dir/thesis-review-34.md" \
  "$collab_dir/thesis-review-34.html" \
  "When can a recursive result select its own typing?"

register_page \
  "$collab_dir/thesis-review-35.md" \
  "$collab_dir/thesis-review-35.html" \
  "Which recursive typings can license one another?"

register_page \
  "$collab_dir/thesis-review-36.md" \
  "$collab_dir/thesis-review-36.html" \
  "Which recursive typings suffice on a union of intervals?"

register_page \
  "$collab_dir/thesis-review-37.md" \
  "$collab_dir/thesis-review-37.html" \
  "Which recursive typings can rule out this guard?"

register_page \
  "$collab_dir/thesis-review-38.md" \
  "$collab_dir/thesis-review-38.html" \
  "Which witnesses may change at a recursive call?"

register_page \
  "$collab_dir/thesis-review-39.md" \
  "$collab_dir/thesis-review-39.html" \
  "What can every typing of one recursive call tell its consumer?"

register_page \
  "$collab_dir/thesis-review-40.md" \
  "$collab_dir/thesis-review-40.html" \
  "What can one client tell the joint abduction problem?"

register_page \
  "$collab_dir/thesis-review-41.md" \
  "$collab_dir/thesis-review-41.html" \
  "When does a recursive guard have a finite certificate?"

register_page \
  "$collab_dir/thesis-review-41-denominator.md" \
  "$collab_dir/thesis-review-41-denominator.html" \
  "Detecting missing denominator clearing in review 41's native-payload check"

register_page \
  "$collab_dir/thesis-review-42.md" \
  "$collab_dir/thesis-review-42.html" \
  "Which inputs must survive an induction jump?"

register_page \
  "$collab_dir/thesis-review-43.md" \
  "$collab_dir/thesis-review-43.html" \
  "What happens at the limit of recursive package openings?"

register_page \
  "$collab_dir/thesis-review-43-guarded.md" \
  "$collab_dir/thesis-review-43-guarded.html" \
  "Isolating review 43's guarded non-inductive package and its inductive controls"

register_page \
  "$collab_dir/thesis-review-44.md" \
  "$collab_dir/thesis-review-44.html" \
  "When can the supplier clauses determine an induction jump?"

register_page \
  "$collab_dir/thesis-review-45.md" \
  "$collab_dir/thesis-review-45.html" \
  "Which changes of admission must an induction jump survive?"

register_page \
  "$collab_dir/thesis-review-46.md" \
  "$collab_dir/thesis-review-46.html" \
  "Can the admission and package predicates express the same induction hypothesis?"

register_page \
  "$collab_dir/thesis-review-47.md" \
  "$collab_dir/thesis-review-47.html" \
  "What can a failed caller proof teach the next induction jump?"

register_page \
  "$collab_dir/thesis-review-48.md" \
  "$collab_dir/thesis-review-48.html" \
  "Can a failed caller tell us how to construct the next predicate?"

register_page \
  "$collab_dir/thesis-review-49.md" \
  "$collab_dir/thesis-review-49.html" \
  "How can a negative branch determine an oblique guard?"

register_page \
  "$collab_dir/thesis-review-50.md" \
  "$collab_dir/thesis-review-50.html" \
  "What shape does the combined iteration infer for free terms?"

register_page \
  "$collab_dir/thesis-review-51.md" \
  "$collab_dir/thesis-review-51.html" \
  "Which input types must an existential result remember?"

register_page \
  "$collab_dir/thesis-review-52.md" \
  "$collab_dir/thesis-review-52.html" \
  "Can finitely many term schemes cover all safe calls?"

register_page \
  "$collab_dir/thesis-review-53.md" \
  "$collab_dir/thesis-review-53.html" \
  "Which recursive caller domains can finite term guards express?"

register_page \
  "$collab_dir/thesis-review-54.md" \
  "$collab_dir/thesis-review-54.html" \
  "What can arithmetic abduction gain by combining premises?"

register_page \
  "$collab_dir/thesis-review-55.md" \
  "$collab_dir/thesis-review-55.html" \
  "Which callers can a stronger inference procedure recover?"

register_page \
  "$collab_dir/thesis-review-56.md" \
  "$collab_dir/thesis-review-56.html" \
  "What may the compiler learn from a cyclic constructor value?"

register_page \
  "$collab_dir/thesis-review-57.md" \
  "$collab_dir/thesis-review-57.html" \
  "Can a computable size bound suffice for cyclic constructor typings?"

register_page \
  "$collab_dir/thesis-review-58.md" \
  "$collab_dir/thesis-review-58.html" \
  "Can a safe cyclic value at a fixed ground type lack a polyhedral proof?"

register_page \
  "$collab_dir/thesis-review-59.md" \
  "$collab_dir/thesis-review-59.html" \
  "How many private indices does a small recursive typing need?"

register_page \
  "$collab_dir/thesis-review-60.md" \
  "$collab_dir/thesis-review-60.html" \
  "When do all recursive field guards stabilize?"

register_page \
  "$collab_dir/thesis-review-61.md" \
  "$collab_dir/thesis-review-61.html" \
  "Can InvarGenT infer a small typing without unfolding its public facets?"

register_page \
  "$collab_dir/thesis-review-62.md" \
  "$collab_dir/thesis-review-62.html" \
  "Which whole caller families have a polyhedral recursive typing?"

register_page \
  "$collab_dir/thesis-review-61-62-controls.md" \
  "$collab_dir/thesis-review-61-62-controls.html" \
  "Reviews 61 and 62: separating coefficient limits, undecided checks, and refutations"

register_page \
  "$collab_dir/thesis-review-63.md" \
  "$collab_dir/thesis-review-63.html" \
  "What if a recursive field preserves, contracts, or reverses slack?"

register_page \
  "$collab_dir/thesis-review-64.md" \
  "$collab_dir/thesis-review-64.html" \
  "When does one recursive typing cover every typable caller?"

register_page \
  "$collab_dir/thesis-review-63-64-completion.md" \
  "$collab_dir/thesis-review-63-64-completion.html" \
  "Completing Reviews 63–64: Gain Classification, Neutral Saturation, and Certified Greatest-Type Tests"

register_page \
  "$collab_dir/thesis-review-65.md" \
  "$collab_dir/thesis-review-65.html" \
  "Can one affine recursive field type a whole caller family?"

register_page \
  "$collab_dir/thesis-review-65-polyhedron.md" \
  "$collab_dir/thesis-review-65-polyhedron.html" \
  "Constructing and independently checking Review 65 polyhedra"

register_page \
  "$collab_dir/thesis-review-66.md" \
  "$collab_dir/thesis-review-66.html" \
  "How large a type does one quadratic guard orbit need?"

register_page \
  "$collab_dir/refined-datatypes/README.md" \
  "$collab_dir/refined-datatypes/index.html" \
  "Synthesizing datatypes for the successful inputs of an algorithm"

reviews_dir="$collab_dir/reviews"
if [[ -d "$reviews_dir" ]]; then
  for md_file in "$reviews_dir"/*.md; do
    if [[ -f "$md_file" ]]; then
      base_name="$(basename "$md_file" .md)"
      html_file="$reviews_dir/$base_name.html"
      title="Agent Collaboration Review: $base_name"
      register_page "$md_file" "$html_file" "$title"
    fi
  done
fi

absolute_input_path() {
  local path="$1" directory
  directory="$(CDPATH= cd -P -- "${path%/*}/" 2>/dev/null && pwd)" || return 1
  printf '%s/%s\n' "${directory%/}" "${path##*/}"
}

# Validate every selector before writing any pages.
selected=()
for selector in "$@"; do
  case "$selector" in
    */*)
      absolute_path="$(absolute_input_path "$selector")" || absolute_path=""
      collab_path=""
      if [[ "$selector" != /* ]]; then
        collab_path="$(absolute_input_path "$collab_dir/$selector")" || collab_path=""
      fi
      ;;
  esac

  match=""
  for ((page = 0; page < ${#pages[@]}; page += 3)); do
    input="${pages[page]}"
    case "$selector" in
      */*) [[ "$absolute_path" == "$input" || "$collab_path" == "$input" ]] || continue ;;
      *) [[ "$selector" == "${input##*/}" ]] || continue ;;
    esac
    if [[ -n "$match" ]]; then
      echo "error: ambiguous Markdown selector '$selector'; specify a path" >&2
      exit 1
    fi
    match="$page"
  done
  if [[ -z "$match" ]]; then
    echo "error: no registered Markdown input matches '$selector'" >&2
    exit 1
  fi
  selected[match]=1
done

for ((page = 0; page < ${#pages[@]}; page += 3)); do
  if [[ "$#" -eq 0 || "${selected[page]:-}" == 1 ]]; then
    build_html "${pages[page]}" "${pages[page + 1]}" "${pages[page + 2]}"
  fi
done

if [[ "$#" -eq 0 ]]; then
  echo "All agent-collab HTML files built successfully."
fi
