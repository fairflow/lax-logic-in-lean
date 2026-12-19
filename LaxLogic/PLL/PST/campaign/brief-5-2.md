# Brief: PST, stage 5, task 2: the cut-free calculus for St with ◯

Written 2026-12-19, 00:44 GMT (the clock).  The target, the place of the
files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last
three).  The "Rules for every task" of `brief-2-1.md` hold word for word,
with the changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.

## Where this starts

Task 1 (`brief-5-1.md`) is done: the calculus `G` of
`LaxLogic/PLL/PST/CutFree/Statements.lean` (G3ip, *Split* by the normal
form `dnf`, *Lin* with the comparison set of the end sequent) is sound and
complete for the ◯-free fragment, cut is admissible and every derivation
stays in the closure `cl` (C1 to C4 PROVED, `CutFree/Sound.lean`,
`Complete.lean`, `Results.lean`); C5, a choice-free decision, is OPEN.
Read `campaign/cutfree-notes.md` first: it has the design, the route of
the completeness proof (left stage, right stage, flat stage with a
canonical chain at each leaf), and what each proof rests on.  Read
`campaign/open-items-literature.md`, Q2, for the literature.

## The task

The same for all of St (`StD`, `PST/StatementsSix.lean`; six schemas
`noFail`, `orDist`, `split`, `linear`, `delay`, `bounded`; their side
conditions in `CAx`, `LaxLogic/PLL/Semantics/CircuitLogic.lean`), in a
new namespace `PLLND.PST.CutFreeO`, files `LaxLogic/PLL/PST/CutFreeO/`:

    D1  sound:     H Γ C → StD {x | x ∈ Γ} C
    D2  complete:  StD {x | x ∈ Γ} C → H Γ C
    D3  cut:       H Γ A → H (A :: Γ) C → H Γ C
    D4  analytic:  every formula of a derivation of Γ ⇒ C is in a closure
                   clO Γ C computed from the end sequent
    D5  (optional) a Boolean decision of H, with a choice-free proof

and, if time allows, C5 of task 1 by the same method.  D1 to D4 come
first.

## The operator's design (another is welcome; what counts is the theorem)

`H` extends `G`: the rules of `G`, with *Split* now on any context
formula with a `∨` (`dnf` already sends `◯(A ∨ B)` to `◯A`, `◯B`, which is
*orDist*; check that `dnf` is sound for St on formulas with `◯`), and *Lin*
with an `OrFree` conclusion (the side condition of `linear` in `CAx` is
`OrFree D`, `α`, `β` flat).  Further rules:

    ◯R       Γ ⇒ A                                        ⟹ Γ ⇒ ◯A
    ◯L       ◯A ∈ Γ,  A, Γ ⇒ ◯C                           ⟹ Γ ⇒ ◯C
             (the rules of F&M's SC, LaxLogic/PLL/Sequent/Sequent.lean)
    NoFail   ◯⊥ ∈ Γ                                        ⟹ Γ ⇒ C
    Delay    α, β ∈ K flat, C OrFree,
             (◯α ↠ ◯β), Γ ⇒ C  and  ((◯α ↠ ◯β) ↠ ◯α), Γ ⇒ C ⟹ Γ ⇒ C
    Bounded  C' ∈ K' OrFree, α flat,  std C', Γ ⇒ α        ⟹ Γ ⇒ α
             (std C' is ¬¬C' ↠ ◯C')

with comparison sets `K`, `K'` computed from the end sequent, as in task
1.  *wait* needs no rule: it is derivable from *bounded*.

**What the semantics suggests for D2** (from `CircuitFrames.lean`): a
frame is a chain `𝒞` of sets with waiting states `ℰ ⊆ 𝒞`; a world is
running `(true, X)` or waiting `(false, X)`.  At a running world `◯φ` holds
iff `φ` holds at the top running world, i.e. iff `¬¬φ` holds there; at a
waiting world `◯φ` holds iff `φ` holds at that waiting world.  ◯-free
formulas take the same value at `(false, X)` and `(true, X)`.  So:
* a flat goal needs only running worlds, where every `std C'` holds; this
  is *Bounded*, and after it `◯C'` and `¬¬C'` are interderivable in the
  context (`◯C' ↠ ¬¬C'` is derivable with *noFail*), so the flat stage
  of task 1 may apply after replacing `◯C'` by `¬¬C'`;
* a goal with `◯` needs the waiting worlds; *Delay* orders the `◯`
  formulas, as *Lin* orders the flat ones, and a leaf gives a canonical
  frame whose waiting states come from the `◯` formulas the leaf leaves
  unforced.
Design the canonical frame and its truth lemma before proving; write them
in the notes.

**Refute before building** (CLAUDE.md rule 9): two or three designed valid
sequents per new rule, chosen to need it, through an untrusted bounded
search for `H` under `_out/cutfreeo/`; validity by `Run.validB` and
`decide +kernel` (three atoms at most).  Among them: *delay* and *bounded*
instances, *wait* (`◯A ↠ [A | ¬¬C ↠ ◯C] D`, needs no rule of its own:
check it), formula (4) of Fairtlough and Mendler 2003 (`Examples.fm4`,
`PST/Results.lean` or the paper), and some valid formulas of the
corpus `PST/Run/Corpus.lean` with `◯`.  A valid sequent the design cannot
derive refutes it: change the design, and say why in the notes.

**For D5 and C5**: the choice in task 1's completeness proof enters by the
classical decidability of IPC derivability and by the frame lemmas of
`CircuitComplete.lean`.  The repository has a choice-free decision of
PLL derivability: `decideLaxND` (`FRJ/Gbu/W/LaxND.lean`, see
`docs/calculus-map.md`, "FRJW").  A decision of `H` that does not go
through the frame lemmas (for instance, the canonical construction run as
a computation over the closure) is another route.

## Order of work and files

1. `CutFreeO/Statements.lean` first: the calculus `H` (an inductive
   family into `Type`), `clO`, D1 to D5 as named propositions.  Check it,
   commit that one file alone (`git add` with its path, `git commit`).
   Nothing else is committed by you.  If the refutation stage changes the
   design, change this file and commit the change, saying why.
2. The refutation stage.
3. Proofs: `CutFreeO/Sound.lean`, `Complete.lean`, `Results.lean`, more if
   needed; reuse task 1's files by import, do not edit them.  Build across
   your files by target, `lake build LaxLogic.PLL.PST.CutFreeO.<File>`; do
   not add them to the lakefile.
4. Notes: `campaign/cutfreeo-notes.md`, grown as you go (the design as
   fixed, refuted variants with witnesses, the canonical frame, where you
   are).

Axioms: D1 to D4 within `[propext, Classical.choice, Quot.sound]`; D5 and
C5 `[propext, Quot.sound]`.  Each file ends with `#axioms_within_file`.

If after about five hours D2 is not in sight, stop, bring the notes up to
date, and report where it stands and what blocks it.

Report: the calculus as fixed (rules displayed), each goal PROVED or not
with theorem name and axioms, the last check's output, refuted variants,
anything that looked wrong.
