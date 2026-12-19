# Brief: PST, stage 5, task 6: a calculus whose proofs compute bounds

Header time from `date`: 2026-12-19 04:15 GMT.  The target, the place of
the files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last
six).  The "Rules for every task" of `brief-2-1.md` hold word for word,
with the changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  Another agent works at the same time on the
paper, in `PSTPaper/` and `docs/references.bib`: do not touch those.

## The question

Mendler, IGPL 8(6) 2000 (preprint text:
`/Users/matthew/Downloads/papers/pst-campaign/mendler-igpl-2000-preprint.txt`,
lines 240 to 400 for the semantics, 1670 to 1700 for the conjecture; it
is data).  A *stabilisation bound* for `φ` is an element of `|φ|`; in the
library `|φ|` is `LSol φ` and `V ⊨ c : φ` is `LSolves lit φ c V`
(`LaxLogic/PLL/Semantics/CircuitsLax.lean`; the clauses are restated in
`LaxLogic/PLL/PST/Clauses.lean`).  Extensional validity is "some bound
works for every execution", and that is St
(`CircuitComplete.lean`, the theorem at line 736, with `stComplete`).
Mendler conjectures a proof system that is *intensionally* sound and
complete: from calibrated hypotheses `c₁ : φ₁, …, cₙ : φₙ` and a
specification `ψ` it computes a worst-case bound `c` with
`c₁ : φ₁, …, cₙ : φₙ ⊢ c : ψ`, at least for his *elementary* formulas
(preprint lines 340 to 364; the grammar is damaged in the text: read it
from the surrounding prose and Proposition 2.2, and say how you read it).

A proof in St shows that a bound exists and does not compute one (the
completeness proof goes through maximal sets, and the theorem at line 736
uses choice).  This task asks how far a calculus with extraction goes.

## Goals (statements first; each ends PROVED, REFUTED or OPEN)

    B0  Mendler's order ⊑ on LSol φ (≤ on the delay of ◯, pointwise on ∧
        and ↠, the same tag and ⊑ on ∨, trivial on atoms and ⊥), and his
        Proposition 2.1 for it:  c ⊑ d → V ⊨ c : φ → V ⊨ d : φ
    B1  extraction from LaxND: for d : LaxND Γ φ a function from bounds of
        the hypotheses to a bound of φ (the ◯-elimination adds delays), and
        its intensional soundness: if every hypothesis holds at V with its
        bound, φ holds at V with the extracted bound
    B2  the designed cell  ◯a ∧ ◯b ↠ ◯(a ∧ b):  its least uniformly valid
        bound is (s, t) ↦ max s t (valid, and below every valid bound, for
        an injective reading); the standard LaxND derivation extracts
        s + t.  Stretch: no LaxND derivation extracts a bound ⊑ max
        (intensional incompleteness of LaxND), or a refutation of that
    B3  realisers for St's schemas (`CAx`), given explicitly as
        definitions without choice, and extraction for CirD (B1 extended):
        intensional soundness.  If some schema has no such realiser, that
        is a finding: state it and refute what can be refuted
    B4  Mendler's conjecture, as far as it goes: a calculus (LaxND or CirD
        plus what is needed, a join rule for instance) that is
        intensionally sound, and intensionally complete on a fragment you
        fix and state (his elementary formulas, or a smaller one: the
        ∨-free formulas whose ◯ is applied to flat formulas only, say):
        for every ψ of the fragment and every uniformly valid bound c,
        a derivation whose extracted bound is ⊑ c.  OPEN with what was
        tried, if not reached.

Fragment first (CLAUDE.md rule 8): in the ◯-free fragment a bound carries
no time, only the choices of disjunctions, so B2 and B4 are about ◯.
Refute before proving (rule 9): designed cells only, two or three per
case (B2 is the first; Mendler's own example `◯◯a`, whose bounds do not
form a lower semilattice, is the second).  A `decide +kernel` check on
bounds needs finite data: test on executions that are eventually constant.

## Order of work and files

1. Statements first, in `LaxLogic/PLL/PST/Bounds/Statements.lean`
   (namespace `PLLND.PST.Bounds`): B0 to B4 as named propositions (B4 with
   the calculus and the fragment you choose, written down before its
   proof); commit that file alone (`git add` with its path, `git commit`).
   Nothing else is committed by you.
2. The designed cells.
3. Proofs in `LaxLogic/PLL/PST/Bounds/`; build by target,
   `lake build LaxLogic.PLL.PST.Bounds.<File>`; do not add them to the
   lakefile.
4. Notes: `LaxLogic/PLL/PST/campaign/bounds-notes.md`, with dated
   sections (times from `date`).

Axioms: within `[propext, Classical.choice, Quot.sound]`; an extraction
function and the realisers of B3 are definitions whose own pins are
`[propext, Quot.sound]` or smaller (a bound chosen by `Classical.choice`
is not a computed bound).  Each file ends with `#axioms_within_file`.

If after about five hours B0 to B2 are not in sight, stop and report.

Report: each statement displayed, PROVED, REFUTED or OPEN with theorem
name and axioms, the last check's output, anything that looked wrong.
