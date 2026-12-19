#!/usr/bin/env bash
# The paper "An Axiomatisation of Propositional Stabilisation Theory"
# (PSTPaper/): HTML + PDF into docs/ (both gitignored).
#
#   scripts/pst-paper.sh                build docs/pst-paper/{html-single,html-multi,tex} and docs/pst-paper.pdf
#   scripts/pst-paper.sh --open         ...then open the PDF and the one-page HTML (macOS `open`)
#
# The reader's flow in their own checkout, after `git merge --ff-only` and
# `lake build` (which does not build PSTPaper: it is outside defaultTargets):
#     scripts/pst-paper.sh --open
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
# no blank recto pages in print (the rest of the layout is CLPPaper/Layout.lean);
# longtable for the tables (PaperKit/Blocks.lean); ragged bottoms
VERSO_TEX_EXTRA='\let\cleardoublepage\clearpage\usepackage{graphicx}\usepackage{longtable}\raggedbottom' \
  scripts/verso-paper.sh PSTPaper PSTPaperMain.lean docs/pst-paper docs/pst-paper.pdf
if [ "${1:-}" = "--open" ]; then
  echo "  pdf:       $PWD/docs/pst-paper.pdf"
  echo "  one page:  $PWD/docs/pst-paper/html-single/index.html"
  open docs/pst-paper.pdf
  open docs/pst-paper/html-single/index.html
fi
