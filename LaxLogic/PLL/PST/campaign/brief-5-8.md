# Brief: PST, stage 5, task 8: the paper, version 0.5 (bounds)

Header time from `date`: 2026-12-19 04:57 GMT (first written as 04:59, not read from the clock; corrected).  As `brief-5-7.md` in every
rule (files you may edit: `PSTPaper/` only; commit nothing; build with
`gtimeout 3600 scripts/pst-paper.sh`, the same checks, two pages looked
at), with this content.  No other agent is running.

## What to add

The results of task 6, recorded in `campaign/statements.md`, section
"Stage 5, task 6: bounds (Mendler's conjecture)", each checked by the
operator; Lean in `LaxLogic/PLL/PST/Bounds/`; notes in
`campaign/bounds-notes.md`.

1. **A new section** after the Circuit-PLL section and before Related
   work: "Bounds", in the style of the paper.  Mendler's bounds and his
   order (B0, with his Proposition 2.1); extraction from PLL derivations
   and its soundness (B1); the cell `◯p ∧ ◯q ↠ ◯(p ∧ q)`: least bound
   `max`, PLL extracts `s + t`, and no PLL derivation does better (B2);
   Mendler's `◯◯a` example; realisers for St's schemas and extraction for
   St's derivations, with *split* (informative antecedent) refuted in its
   continuous form and *delay* OPEN (B3); the calculus `BND`, its
   soundness, completeness for the Horn fragment, and the refutation on
   the elementary formulas by the cell `◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)` with
   least bound `s ↦ s ∸ 1` (B4).  Say precisely what is settled of
   Mendler's conjecture and what is OPEN (the last paragraph of that
   section of `statements.md`); the general remark about homogeneous
   calculi and the remark about computable realisers are arguments on
   paper, and the text says so.
2. **The table "At a glance"**: rows for these results; the existing row
   or sentence that says "Nothing here decides that conjecture" (in
   `Sections/Related.lean`) rewritten.
3. **The abstract and the introduction's list of results**: one item.
4. `PSTPaper/VERSION` to 0.5.

Every statement printed from a compiled declaration; renumbering as
needed, with references to cited papers' own numbers protected (as in
0.4).
