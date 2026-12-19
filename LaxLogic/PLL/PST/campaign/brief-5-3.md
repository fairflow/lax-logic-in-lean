# Brief: PST, stage 5, task 3: completeness of the cut-free calculus, second attempt

Written 2026-12-19, committed 03:31 GMT (the time first written here, 03:40, was not read from the clock; corrected at 03:46).  The target, the place of the
files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last
four).  The "Rules for every task" of `brief-2-1.md` hold word for word,
with the changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.

## Where this starts

Task 2 (`brief-5-2.md`) fixed the calculus `H` of
`LaxLogic/PLL/PST/CutFreeO/Statements.lean` and proved it sound (D1),
analytic (D4) and decidable (D5); completeness (D2) and cut (D3) are proved
only for goals with no strictly positive `◯`, and in general from the OPEN
statement `ClaimW2` (`CutFreeO/Reduce.lean`).  Read first
`campaign/cutfreeo-notes.md`, all of it, above all the sections of 02:20 and
03:07: the route, the reduction, the refuted `ClaimW`, and the account of
the block.  The register is `campaign/statements.md`, "Stage 5, task 2".

## The task

D2 and D3 for a calculus of St with `◯`, in new files
`LaxLogic/PLL/PST/CutFreeO/` (new names; edit none of the files of task 2,
import them).  D1, D4 and D5 are to hold for the calculus you fix (reuse
task 2's proofs by import or by a generalisation proved in new files).

## The operator's design change (another is welcome; what counts is the theorem)

The block, in the agent's words, is that the *Delay* comparisons order only
the flat formulas at the waiting points, while the waiting chain of a frame
orders every formula.  So: **generalise *Delay* to pairs `α`, `β` of
`∨`-free formulas that need not be flat**, drawn from a comparison set `K₂`
computed from the end sequent (say the `∨`-free members of `cl₀ Γ C` and of
`compSet Γ C`, closed as the completeness proof needs).  *Lin* stays on
flat pairs: on non-flat pairs it is not valid (control below).

**Soundness of the generalised schema** (D1 for the new rule).  The
operator's proof on frames, to be mechanised: at a point `w`, let `T` be the
top running point (every point sees it).

* `α` false at `T`: then `◯α` is false at every point above `w` (at a
  running point `◯α` is `α` at `T`; at a waiting point it implies `α` there,
  and `α` persists to `T`), so `◯α ↠ ◯β` holds at `w`.
* `α` true and `β` false at `T`: `◯α ↠ ◯β` fails at every point above `w`
  (each sees a running point, where `◯α` holds and `◯β` does not), so
  `(◯α ↠ ◯β) ↠ ◯α` holds at `w` vacuously.
* both true at `T`: `◯α`, `◯β` hold at every running point; on the waiting
  points above `w` they hold on up-sets of one chain, which are
  comparable.  If the set for `α` is contained in that for `β`,
  `◯α ↠ ◯β` holds at `w`; otherwise the set for `β` is a proper part of
  that for `α`, and at a waiting point `v` where `◯α` fails, every point
  of the set for `α` lies above `v`, so `◯α ↠ ◯β` fails at `v`: hence
  `(◯α ↠ ◯β) ↠ ◯α` holds at `w`.

Then the schema is derivable in St by frame completeness for `∨`-free
formulas (`cirD_of_frames`, `CircuitFrames.lean`), so the rule is sound.
Untrusted evidence (`_out/op5/DelayGen.lean`, `Run.validB`): `true` on eight
instances with non-flat bodies, among them
`α = p ↠ ◯q, β = r` and `α = ◯p ↠ q, β = q ↠ ◯r`, with goals `r`, `◯r`,
`◯p`; `false` on the control, *Lin* on `◯p`, `q` with goal `◯r` (frame
`𝒞 = {∅, {q,r}, {p,q,r}}`, `ℰ = {∅, {q,r}}`, the root the waiting point `∅`).

**What the change is for** (a sketch; check it, do not trust it).  At a
decided leaf `F ⇒ ◯D` (all *Lin* pairs of `K` and all *Delay* pairs of
`K₂` decided by `Θ`, `L = ¬◯⊥, Θ, Φ, F`):

* running levels: as in task 2 (flat formulas of `K`, ordered by *Lin*);
* waiting levels: `χ ∈ K₂` (and the root), ordered by the *Delay*
  decisions; the candidate truth lemma at a waiting level is
  `(false, χ) ⊨ φ  iff  L ⊢ ◯χ ↠ ◯φ`;
* the flat theory `{α ∈ K : L ⊢ ◯χ ↠ ◯α}` of a waiting level is an up-set
  of the *Lin* order, so it is the theory of a running level (its least
  member), which gives `ℰ ⊆ 𝒞`;
* on frames, the waiting truth of an implication is
  `w(A ↠ B)(χ) = run(A ↠ B)(χ) ∧ ∀ waiting χ' ≥ χ, w(A)(χ') → w(B)(χ')`,
  and the running part is the flat formula `nn(A ↠ B)` at the matching
  running level; for the witness level take `A` itself, now in `K₂`,
  above or at `χ` by the decision of the pair `(χ, A)`.
* the formula `(◯A ↠ ◯B) ∧ ◯ nn(A ↠ B) ↠ ◯(A ↠ B)` is valid in St and is
  what the truth lemma uses; it is not derivable in PLL (for `B` not of the
  form `◯B'`), and so `L ⊢` (derivability in PLL) may be the wrong relation
  for the lemma.  `H` derives instances of it by `◯L`, `◯R`, `↠R`, `↠L` and
  *Bounded* at the flat subgoals; a route that keeps *Bounded* inside (an
  H-based canonical construction, or a leaf statement with more than PLL)
  may be needed.  Decide the route from the designed cells below before
  proving.

## Refute before building (CLAUDE.md rule 9)

Designed cells only, two or three per question, through an untrusted
bounded search for the new calculus under `_out/cutfreeo3/` and validity by
`Run.validB` with `decide +kernel` (three atoms at most):

1. O6 and O8 of `cutfreeo-notes.md` (*Delay* on `c = p ↠ ◯q` against `r`):
   derivable now?
2. a cell for the formula above with `A = ◯p`, `B = q ↠ ◯r` or similar, as a
   leaf `F ⇒ ◯D` with `F` holding `◯(A ↠ B) ↠ ◯s`, `◯A ↠ ◯B`,
   `◯ nn(A ↠ B)`: derivable in the new calculus?  Does the leaf statement you
   choose (a corrected `ClaimW2`) hold on it?
3. the witness of `claimW_refuted` and formula (4) of Fairtlough and Mendler
   2003 (`Examples.fm4`).

A valid sequent the design cannot derive refutes it: change the design, and
say why in the notes.

## Order of work and files

1. New statements first, in a new file (for instance
   `CutFreeO/Statements2.lean`): the calculus as you fix it, its sets, its
   closure, and D1 to D5 for it as named propositions, with the same names
   suffixed (`D1₂` or similar), and the leaf statement you will prove.
   Commit that file alone (`git add` with its path, `git commit`).
   Nothing else is committed by you.  If the refutation stage changes the
   design, change this file and commit the change, saying why.
2. The refutation stage.
3. Proofs, in new files; build by target,
   `lake build LaxLogic.PLL.PST.CutFreeO.<File>`; do not add them to the
   lakefile; edit no file of task 1 or task 2.
4. Notes: append dated sections to `campaign/cutfreeo-notes.md` (the design
   as fixed, refuted variants with witnesses, the canonical frame, where you
   are).

Axioms: D1, D2, D3, D4 within `[propext, Classical.choice, Quot.sound]`; D5
`[propext, Quot.sound]`.  Each file ends with `#axioms_within_file`.

If after about five hours D2 is not in sight, stop, bring the notes up to
date, and report where it stands and what blocks it.

Report: the calculus as fixed (rules displayed), each goal PROVED or not
with theorem name and axioms, the last check's output, refuted variants,
anything that looked wrong.
