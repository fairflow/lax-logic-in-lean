import LaxLogic.PLL.PST.StatementsSix
import LaxLogic.PLL.Semantics.CircuitFrames
import ProofTools.Audit.FileBound

/-!
# PST, stage 5, task 4: ingredients for the complexity of validity (statements)

2026-12-19 03:37 GMT.  Stage 5, task 4 of the campaign
`LaxLogic/PLL/PST/campaign/` (brief `brief-5-4.md`).  Statements only; the
proofs are in `LaxLogic/PLL/PST/Complexity/` (`Small.lean`,
`Glivenko.lean`), the designed cells in `Complexity/Cells.lean`, the notes
in `campaign/complexity-notes.md`.

On paper: validity of `∨`-free formulas of St (with `◯`) is coNP-complete.
Lean has no complexity classes, so the class is OPEN in the register; the
two ingredients are stated here as plain propositions.

* **X1, small countermodels** (`SmallCountermodels`).  An `∨`-free formula
  that is not valid is false in a frame over its own atoms whose chain has
  at most `n + 1` states, `n` the number of distinct atoms.  With
  `CountermodelSound` (a frame in which an `∨`-free formula is false shows
  that it is not valid), a refutation is a certificate of size polynomial
  in the formula, checked by evaluating `Tr`.
* **X2, the reduction of classical validity** (`NegTranslation`).  For `φ`
  with no `∨` and no `◯`, and `φᴺ = nnAtoms φ` the result of replacing
  each atom `p` by `¬¬p`:

      St ⊢ φᴺ  ↔  φ is a classical tautology

  and `NegTranslationSize`: the size of `φᴺ` is at most five times the
  size of `φ` (`size` counts the nodes of a formula).

Notation of the comments: `↠` implication, `¬A` is `A ↠ ⊥`.
-/

open PLLFormula

namespace PLLND.PST.Complexity
open PLLND.Circuits

/-! ## 1. Definitions -/

/-- The number of nodes of a formula. -/
def size : PLLFormula → Nat
  | .prop _ => 1
  | .falsePLL => 1
  | .and φ ψ => size φ + size ψ + 1
  | .or φ ψ => size φ + size ψ + 1
  | .ifThen φ ψ => size φ + size ψ + 1
  | .somehow φ => size φ + 1

/-- `φᴺ`: every atom `p` replaced by `¬¬p`. -/
def nnAtoms : PLLFormula → PLLFormula
  | .prop p => notPLL (notPLL (.prop p))
  | .falsePLL => .falsePLL
  | .and φ ψ => .and (nnAtoms φ) (nnAtoms ψ)
  | .or φ ψ => .or (nnAtoms φ) (nnAtoms ψ)
  | .ifThen φ ψ => .ifThen (nnAtoms φ) (nnAtoms ψ)
  | .somehow φ => .somehow (nnAtoms φ)

/-- The classical value of a formula under a valuation `v` of the atoms.
`◯` is read as the identity (only `◯`-free formulas enter `NegTranslation`). -/
def cval (v : String → Bool) : PLLFormula → Bool
  | .prop p => v p
  | .falsePLL => false
  | .and φ ψ => cval v φ && cval v ψ
  | .or φ ψ => cval v φ || cval v ψ
  | .ifThen φ ψ => !cval v φ || cval v ψ
  | .somehow φ => cval v φ

/-- A classical tautology: true under every valuation of the atoms. -/
def Tautology (φ : PLLFormula) : Prop := ∀ v : String → Bool, cval v φ = true

/-! ## 2. X1: small countermodels -/

/-- **X1.**  An `∨`-free formula that is not valid is false in a frame whose
states are sets of its own atoms, with at most `n + 1` states, `n` the number
of distinct atoms of the formula. -/
def SmallCountermodels : Prop :=
  ∀ φ : PLLFormula, OrFree φ → ¬ UnboundedValid φ →
    ∃ 𝒞 ℰ : Finset (Finset String), IsFrame 𝒞 ℰ ∧ (∀ X ∈ 𝒞, X ⊆ (atoms φ).toFinset) ∧
      𝒞.card ≤ (atoms φ).toFinset.card + 1 ∧ ¬ TrueIn 𝒞 ℰ φ

/-- **X1, the check.**  A frame in which an `∨`-free formula is false shows
that the formula is not valid. -/
def CountermodelSound : Prop :=
  ∀ (φ : PLLFormula) (𝒞 ℰ : Finset (Finset String)), OrFree φ → IsFrame 𝒞 ℰ →
    ¬ TrueIn 𝒞 ℰ φ → ¬ UnboundedValid φ

/-! ## 3. X2: the reduction of classical validity -/

/-- **X2.**  For `φ` with no `∨` and no `◯`: St derives `φᴺ` iff `φ` is a
classical tautology. -/
def NegTranslation : Prop :=
  ∀ φ : PLLFormula, Flat φ → (StD ∅ (nnAtoms φ) ↔ Tautology φ)

/-- **X2, the size.**  `φᴺ` has at most five times as many nodes as `φ`. -/
def NegTranslationSize : Prop :=
  ∀ φ : PLLFormula, size (nnAtoms φ) ≤ 5 * size φ

end PLLND.PST.Complexity

#axioms_within_file [propext, Classical.choice, Quot.sound]
