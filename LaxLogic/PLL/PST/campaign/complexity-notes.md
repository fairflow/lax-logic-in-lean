# PST, stage 5, task 4: notes on the complexity ingredients

Brief: `brief-5-4.md`.  Files: `LaxLogic/PLL/PST/Complexity/Statements.lean`
(committed alone, `aa7c81a`), `Cells.lean`, `Small.lean`, `Glivenko.lean`.
Every time below is from `date` (or from the commit's time stamp).  Written
2026-12-19 03:43 GMT.  The work: statements committed 03:37:55 GMT
(`aa7c81a`); the cells, X1 and X2 checked clean by 03:42 GMT (`date` run
just after the check of `Glivenko.lean`); the last cells (`◯`, `p ∨ ¬p`)
checked clean at 03:43 GMT.

## The statements (03:37 GMT)

Namespace `PLLND.PST.Complexity`.  Definitions: `size` (node count),
`nnAtoms` (`φᴺ`: each atom `p` replaced by `¬¬p`), `cval v φ` (classical
value under `v : String → Bool`; `◯` read as the identity), `Tautology φ`
(`∀ v, cval v φ = true`).  Statements:

    SmallCountermodels :
      ∀ φ, OrFree φ → ¬ UnboundedValid φ →
        ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ (∀ X ∈ 𝒞, X ⊆ (atoms φ).toFinset) ∧
          𝒞.card ≤ (atoms φ).toFinset.card + 1 ∧ ¬ TrueIn 𝒞 ℰ φ

    CountermodelSound :
      ∀ φ 𝒞 ℰ, OrFree φ → IsFrame 𝒞 ℰ → ¬ TrueIn 𝒞 ℰ φ → ¬ UnboundedValid φ

    NegTranslation :      ∀ φ, Flat φ → (StD ∅ (nnAtoms φ) ↔ Tautology φ)

    NegTranslationSize :  ∀ φ, size (nnAtoms φ) ≤ 5 * size φ

`atoms` is a list with repetitions, so `n` is `(atoms φ).toFinset.card`, the
number of distinct atoms.  `CountermodelSound` is not in the brief; it is
the other half of the certificate argument (a refuting frame shows non-
validity) and costs one line.

## The designed cells (`Cells.lean`)

By `decide +kernel` on `Run.validB`, `Run.trueInB`, `Run.chains` (the
classical values by cases); all pass.  The file is within
`[propext, Classical.choice, Quot.sound]` (`#axioms_within_file`);
`#print axioms` gave `[propext]` for `deep3_three`, `deep3_not_valid`,
`notTaut_nn_not_valid`.

* X1.  On a chain of `k` running worlds, a formula holds from some index on
  (`k` if nowhere).  For `F(A, x) = ((x ↠ A) ↠ x) ↠ x`: `F(A, x)` fails at
  the root iff `x` first holds at `i` with `0 < i < j`, `j` the first index
  of `A`.  So `deep3 = F(F(F(⊥, p), q), r)` fails at the root iff
  `0 < i_r < i_q < i_p < k`: it needs four distinct states.  Cells:
  `deep3` is not valid (`validB = false`); it is false in the frame with
  states `∅ ⊂ {r} ⊂ {r,q} ⊂ {r,q,p}` and no waiting state; it is true in
  every frame on `p, q, r` (every chain of at most three states, every set
  of waiting states).  With three atoms the bound `n + 1 = 4` is attained:
  not off by one.  The brief's "a chain of length three" is read in the
  sense of order theory (length = members − 1), so four members.
* X2.  Peirce's law `((p ↠ q) ↠ p) ↠ p`: tautology (by cases), image valid.
  `((p ↠ q) ↠ q) ↠ p`: false at `p = 0, q = 1`, image not valid.
* With `◯`: `◯p ↠ p` (a tautology with `◯` read as the identity) has a
  valid image; `◯p` (no tautology) has an image that is not valid.
* The hypothesis "no `∨`" of X2 is needed: `p ∨ ¬p` is a tautology, its
  image `¬¬p ∨ ¬¬¬p` is true in every frame on `p`, and it is not valid.
  Frames are complete only for `∨`-free formulas.

## X1 PROVED (`Small.lean`)

* `card_le_of_chain`: `𝒞 ⊆ 𝒱.powerset`, `𝒞` a chain `→ 𝒞.card ≤ 𝒱.card + 1`
  (`Finset.card` is injective on a chain; image in `range (𝒱.card + 1)`).
* `smallCountermodels : SmallCountermodels`: `cirD_iff` turns non-validity
  into non-derivability; the contrapositive of `cirD_of_frames` at
  `𝒱 = (atoms φ).toFinset` gives `𝒞, ℰ ⊆ 𝒱.powerset`, a frame, with `φ`
  not true in it; `card_le_of_chain` bounds `𝒞`.
* `countermodelSound : CountermodelSound`: `trueIn_of_force` at the world
  `wd pos univ 0`, from `unboundedValid_iff`.

Axioms of both: `[propext, Classical.choice, Quot.sound]`.  Choice enters
through the library: `cirD_of_frames` (Zorn's lemma on theories,
`exists_avoids`, and classical case splits in the canonical frame),
`cirD_iff`, `trueIn_of_force`; and through the two `by_contra` of
`smallCountermodels`.  No `◯`-free version was stated first: the proof is
one step from the library and would save nothing.

## X2 PROVED (`Glivenko.lean`)

* `tr_nnAtoms`: let `T ∈ 𝒞` with every member of `𝒞` and of `ℰ` below `T`.
  For every formula `φ` (no hypothesis on `φ`), every `m` and every
  `X ⊆ T`:

      Tr 𝒞 ℰ φᴺ m X  ↔  cval (· ∈ T) φ = true

  By induction: `¬p` holds below `T` iff `p ∉ T`, because `(true, T)` is a
  world above every world below `T`; so `¬¬p` holds iff `p ∈ T`; `∧`, `∨`
  pointwise; for `↠` and `◯` both sides are constant on the worlds below
  `T`, and `(true, T)` is the witness.  Within `[propext, Quot.sound]`.
* `exists_top`: a frame with a state has a largest one (the state of
  largest size; the states form a chain).  `trueIn_nnAtoms`: if `φ` is true
  under the valuation of every set of atoms, `φᴺ` is true in every frame.
* `negTranslation_orFree`: for every `∨`-free `φ` (`◯` allowed):
  `StD ∅ φᴺ ↔ Tautology φ`.  Left to right: `stComplete`, `trueIn_of_force`,
  then the frame with one state `{p ∈ atoms φ | v p}` and no waiting state,
  and `cval_congr`.  Right to left: `trueIn_nnAtoms`, `cirD_of_frames`,
  `cirD_iff`, `stComplete`.
* `negTranslation : NegTranslation`: the case `Flat φ`.
* `size_nnAtoms`: `size φᴺ = size φ + 4 · |atoms φ|` (occurrences);
  `atoms_length_le`: `|atoms φ| ≤ size φ`; so `negTranslationSize :
  NegTranslationSize`, within `[propext, Quot.sound]`.

Axioms of `negTranslation`, `negTranslation_orFree`:
`[propext, Classical.choice, Quot.sound]`; choice enters only through the
library theorems `stComplete`, `cirD_iff`, `cirD_of_frames`,
`trueIn_of_force`.

## What stays on paper, and what looked wrong

* The class.  Membership in coNP: by X1 and `CountermodelSound`, an
  `∨`-free `φ` is not valid iff some frame with at most `n + 1` states, each
  a set of atoms of `φ`, makes it false; such a frame has `O(n²)` bits, and
  `Tr` is evaluated over at most `2(n + 1)` worlds for each subformula, in
  time polynomial in `|φ|`.  Hardness: classical validity of `∨`-free
  formulas (`∧`, `↠`, `⊥`) is coNP-complete, since `A ∨ B` is classically
  `(A ↠ ⊥) ↠ B`, a linear rewriting; X2 maps it to validity in St with a
  linear bound.  Neither the polynomial bound on evaluating `Tr` nor the
  rewriting of `∨` is in Lean.  The class stays OPEN in the register.
* X2 holds beyond the brief: for every `∨`-free formula, with `◯` read
  classically as the identity (`negTranslation_orFree`).  The restriction
  to `◯`-free formulas in `NegTranslation` is not needed; the restriction
  to `∨`-free formulas is (cell `exclMid_*`).
* The brief's header gives 03:40 GMT for its writing; the clock read 03:37
  when this task started.  Nothing depends on it.
* Nothing in the modules read looked wrong.
