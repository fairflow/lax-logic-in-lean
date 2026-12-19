# Brief: PST, stage 5, task 4: ingredients for the complexity of validity

Written 2026-12-19, committed 03:31 GMT (the time first written here, 03:40, was not read from the clock; corrected at 03:46).  The target, the place of the
files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last
four).  The "Rules for every task" of `brief-2-1.md` hold word for word,
with the changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  Another agent works at the same time in
`LaxLogic/PLL/PST/CutFreeO/`: do not touch that folder or
`campaign/cutfreeo-notes.md`.

## The aim

On paper: **validity of `∨`-free formulas of St (with `◯`) is
coNP-complete.**  Lean has no complexity classes, so the class stays OPEN
in the register; what is proved in Lean are the two ingredients, each a
plain theorem:

**X1, small countermodels.**  An `∨`-free formula that is not valid is
refuted on a frame over its own atoms whose chain has at most
`n + 1` members, `n` the number of atoms:

    OrFree φ → ¬ UnboundedValid φ →
      ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ (∀ X ∈ 𝒞, X ⊆ atoms φ) ∧
        𝒞.card ≤ (atoms φ).card + 1 ∧ ¬ TrueIn 𝒞 ℰ φ

(adjust the types to the library's: `atoms` may be a list; the frames are
in `LaxLogic/PLL/Semantics/CircuitFrames.lean`, completeness for `∨`-free
formulas is `cirD_of_frames`, and `cirD_iff`, `stComplete` connect
derivability and `UnboundedValid`).  The bound is that a chain of subsets
of an `n`-set has at most `n + 1` members (distinct members of a chain have
distinct sizes).  With X1, a refutation is a certificate of size
polynomial in `φ`, checked by evaluating `Tr` (polynomial time, on paper).

**X2, the reduction of classical validity.**  For `φ` with no `∨` and no
`◯`, and `φᴺ` the result of replacing each atom `p` by `¬¬p`:

    St ⊢ φᴺ  ↔  φ is a classical tautology

(classical: true under every `Bool` valuation of its atoms; state
derivability as `StD ∅ φᴺ` or `UnboundedValid φᴺ`, whichever the library
makes direct).  Proof on frames: every point of a frame sees the one top
running point `T`; at every point, `¬¬p` holds iff `p` holds at `T`; by
induction on `φ` (no `∨`, no `◯`), `φᴺ` holds at a point iff `φ` is
classically true under the valuation `T`.  So `φᴺ` is true in all frames
iff `φ` is a tautology; completeness and soundness for frames finish it.
The reverse direction can also go through the one-point frame.  Plus the
size: `|φᴺ|` at most a constant times `|φ|` (state with the library's size
function, or define one).

This is textbook in substance (Glivenko; Gödel and Gentzen's negative
translation); the work is to have it for St, in Lean.  Do the `◯`-free
instance first where a theorem has one (CLAUDE.md rule 8): X2 is
`◯`-free already; for X1, state and prove it for `◯`-free formulas first
only if that is a real saving.

## Refute before building

A designed cell or two per statement: for X1 a formula with three atoms that
is not valid and whose refutation needs a chain of length three (check the
bound is not off by one), for X2 one tautology and one non-tautology with
an implication nested on the left, each through `Run.validB` with
`decide +kernel`.

## Order of work and files

1. Statements first, in `LaxLogic/PLL/PST/Complexity/Statements.lean`:
   X1, X2 (and the size bound) as named propositions; commit that file alone
   (`git add` with its path, `git commit`).  Nothing else is committed by
   you.
2. The designed cells.
3. Proofs in `LaxLogic/PLL/PST/Complexity/` (for instance `Small.lean`,
   `Glivenko.lean`); build by target,
   `lake build LaxLogic.PLL.PST.Complexity.<File>`; do not add them to the
   lakefile.
4. Notes: `campaign/complexity-notes.md`.

Axioms: within `[propext, Classical.choice, Quot.sound]`; say in the notes
where choice enters.  Each file ends with `#axioms_within_file`.

If after about three hours a statement is not in sight, stop and report.

Report: each statement displayed, PROVED or not with theorem name and
axioms, the last check's output, anything that looked wrong.
