#!/usr/bin/env bash
# The extended abstract of the paper "An Axiomatisation of Propositional
# Stabilisation Theory"
# (PSTAbstract/): HTML + PDF into docs/ (both gitignored).
#
#   scripts/pst-abstract.sh                build docs/pst-abstract/{html-single,html-multi,tex} and docs/pst-abstract.pdf
#   scripts/pst-abstract.sh --open         ...then open the PDF and the one-page HTML (macOS `open`)
#
# The reader's flow in their own checkout, after `git merge --ff-only` and
# `lake build` (which does not build PSTAbstract: it is outside defaultTargets):
#     scripts/pst-abstract.sh --open
# Runs from any directory (it cds to the repo root); incremental after the
# first run.  The paper imports library modules only.  The shared machinery
# (notation, blocks) is PaperKit/, shared with the F0 and semantics papers.
set -euo pipefail
cd "$(dirname "$0")/.."
# the source links of the Lean statements and tables (PaperKit/Blocks.lean)
# are made when the output is written, from these two variables
F0_SRC_SHA=$(git rev-parse HEAD)
F0_SRC_REPO=$(git remote get-url origin)
F0_SRC_REPO=${F0_SRC_REPO%.git}
F0_SRC_REPO=${F0_SRC_REPO/git@github.com:/https://github.com/}
export F0_SRC_SHA F0_SRC_REPO
# as the paper (scripts/pst-paper.sh), and for a short document: the title
# block at the head of the first page, no table of contents, no front matter,
# arabic page numbers throughout
VERSO_TEX_EXTRA='\usepackage{graphicx}\usepackage{longtable}\raggedbottom\renewenvironment{titlingpage}{}{}\renewcommand{\tableofcontents}{}\renewcommand{\frontmatter}{}\renewcommand{\mainmatter}{}\renewcommand{\cleardoublepage}{}' \
  scripts/verso-paper.sh PSTAbstract PSTAbstractMain.lean docs/pst-abstract docs/pst-abstract.pdf
if [ "${1:-}" = "--open" ]; then
  echo "  pdf:       $PWD/docs/pst-abstract.pdf"
  echo "  one page:  $PWD/docs/pst-abstract/html-single/index.html"
  open docs/pst-abstract.pdf
  open docs/pst-abstract/html-single/index.html
fi
