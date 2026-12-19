# Brief: PST, stage 5, task 7: the paper, version 0.4

Header time from `date`: 2026-12-19 04:15 GMT.  The rules of the project are
in `LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last
six).  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  Another agent works at the same time in
`LaxLogic/PLL/PST/Bounds/` and on `campaign/bounds-notes.md`: do not touch
those.  You edit only `PSTPaper/` (and `docs/references.bib` if a work
must be added; check `docs/references-private.bib` is not touched).

## The paper

"An Axiomatisation of Propositional Stabilisation Theory", by Matthew
Fairtlough and Michael Mendler, at version 0.3 (`PSTPaper/VERSION`), in
the style of Fairtlough and Mendler, Propositional Lax Logic, I&C 1997.
Built with Verso: `scripts/pst-paper.sh`, which writes
`docs/pst-paper.pdf` (read the skill `verso-paper` for the roles
`{stmt}`, `{docstring}`, `{pinsOf}` and the checks).

## What to add (the results are in `campaign/statements.md`, sections
"Stage 5" to "Stage 5, task 5", each checked by the operator)

1. **A cut-free calculus.**  The `◯`-free calculus (C1 to C5,
   `LaxLogic/PLL/PST/CutFree/`) and the calculus `H` for St with `◯`
   (D1 to D5, `LaxLogic/PLL/PST/CutFreeO/`, the completeness proof
   `Results2.lean`): rules displayed as in the I&C paper, soundness,
   completeness, admissibility of cut, analyticity, decidability.  A new
   section, after the completeness section, is the natural place.
2. **Complexity.**  X1 (small countermodels) and X2 (the negative
   translation and its size): PROVED; on paper, coNP-completeness of
   validity of `∨`-free formulas (membership from X1, hardness from X2);
   the class itself OPEN in the register (Lean has no complexity classes).
3. **Circuit-PLL.**  The `◯`-free fragment in the word semantics of F&M's
   Proposition 7.3 (E1 to E6, `LaxLogic/PLL/CircuitPLL/`): IPC sound,
   F&M's schemes valid, *split* fails, not closed under substitution,
   incomparable with St, decidable.  Say that the reduction from timing
   diagrams to words is F&M's and is not mechanised.  A complete
   axiomatisation stays OPEN.
4. **The table "At a glance"** in `Sections/Introduction.lean`: the rows
   for the calculus, the complexity and Circuit-PLL updated, new rows for
   what is new; every PROVED row with its `{pinsOf}`.
5. **Medvedev's logic.**  Beside the row on decidability of schematic
   validity, and in the related-work section: two preprints of September
   2026 (arXiv 2609.11576, Pawlowski; 2609.13359, Almeida and Knudstorp)
   *claim* that Medvedev's logic is undecidable; neither is peer
   reviewed; the row stays OPEN, with that sentence.  The entries are in
   `campaign/open-items-literature.md`, Q5.
6. **Inquisitive logic.**  Beside Theorem 7.7, cite Ferguson and
   Punčochář (WoLLIC 2023) for the placing of St's `◯`-free fragment
   between InqIL and InqB (`open-items-literature.md`, the first entries);
   add the work to `docs/references.bib` if it is not there, from the
   copy on disk named there.
7. `PSTPaper/VERSION` to 0.4.

Every statement in the text is printed from a compiled declaration; no
statement typed by hand.  State results as displayed formulas.  Public
text: no mention of uniform interpolation work or of any private
repository.  Writing: no "honest"/"honestly"; avoid the spaced em dash.

## Checks

Before the build, look at the machine (`brief-2-1.md` has the line).
Build with `gtimeout 3600 scripts/pst-paper.sh`, output to a log in
`_out/`.  Expect `tex errors: 0`, `missing glyphs: 0`,
`unresolved: 0 empty, 0 find/`; look at two pages of the PDF
(`pdftoppm -r 70 -png -f N -l N`): a page of the new calculus section and
the table "At a glance".  Commit nothing; report the page count, the
checks' output and what changed, section by section.
