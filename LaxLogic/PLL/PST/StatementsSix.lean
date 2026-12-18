import LaxLogic.PLL.PST.Statements

/-!
# PST: six schemas suffice (statements)

2026-12-18, stage 2 of the campaign `LaxLogic/PLL/PST/campaign/`.  Statements
only; the proofs are in `LaxLogic/PLL/PST/Results/`.

Two agents of the campaign, the one that proved the independence of *split*
and *linear* and the cold reader of the statements, reported independently
that the schema *wait*,

    ◯A ↠ [A | std C] D          A, C, D ∨-free,

is derivable in PLL from instances of *bounded*, `(std C ↠ α) ↠ α` with `α`
an atom or `⊥`.  So the goal `Independent .wait` of `Statements.lean` is
false, and the calculus has six schemas, not seven.  The family `CAx` of
`CircuitLogic.lean`, for which soundness and completeness are proved, keeps
*wait* as a seventh constructor; the statements below say that nothing is
lost without it.

* `WaitDerivable`: every instance of *wait* is derivable in PLL from a list
  of instances of *bounded*.
* `Ax`, `StD`: the six schemas, and derivability in PLL from hypotheses and
  their instances: **the calculus St**.
* `SixSchemas`: `StD` and `CirD` are the same relation.
* `StComplete`: `StD ∅ φ ↔ UnboundedValid φ`.
* `IndependenceClassified`: a schema is independent of the other six iff it
  is not *wait*.  With `WaitDerivable` this says that each of the six schemas
  of St has an instance that the other five do not derive, even with *wait*
  added.

Notation: `¬A` is `A ↠ ⊥`, `std C` is `¬¬C ↠ ◯C`, `[X | Y] D` is
`(X ↠ D) ↠ ((Y ↠ D) ↠ D)`.
-/

open PLLFormula

namespace PLLND.PST
open PLLND.Circuits

/-- Every instance of *wait* is derivable in PLL from instances of
*bounded*. -/
def WaitDerivable : Prop :=
  ∀ χ : PLLFormula, InstOf .wait χ →
    ∃ Δ : List PLLFormula, (∀ χ' ∈ Δ, InstOf .bounded χ') ∧ Nonempty (LaxND Δ χ)

/-- The axioms of St: the instances of the six schemas *noFail*, *orDist*,
*split*, *linear*, *delay*, *bounded*. -/
def Ax (χ : PLLFormula) : Prop := ∃ s : Schema, s ≠ .wait ∧ InstOf s χ

/-- **The calculus St**: `φ` is derivable in PLL from members of `Γ` and
instances of the six schemas. -/
def StD (Γ : Set PLLFormula) (φ : PLLFormula) : Prop :=
  ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, χ ∈ Γ ∨ Ax χ) ∧ Nonempty (LaxND Δ φ)

/-- The six schemas derive what the seven derive, from any hypotheses. -/
def SixSchemas : Prop :=
  ∀ (Γ : Set PLLFormula) (φ : PLLFormula), StD Γ φ ↔ CirD Γ φ

/-- St is sound and complete for validity in all circuits. -/
def StComplete : Prop := ∀ φ : PLLFormula, StD ∅ φ ↔ UnboundedValid φ

/-- A schema is independent of the other six iff it is not *wait*. -/
def IndependenceClassified : Prop := ∀ s : Schema, Independent s ↔ s ≠ .wait

end PLLND.PST
