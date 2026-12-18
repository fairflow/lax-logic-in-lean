import LaxLogic.PLL.Semantics.CircuitComplete
import LaxLogic.PLL.PST.Statements

/-!
# PST: small formulas, decided in the kernel

2026-12-18.  Validity in all circuits is decidable (`decUnboundedValid`, in
`CircuitComplete.lean`): a formula is valid iff one of the `∨`-free formulas
of its normal form is true in all frames on its atoms.  For a formula with up
to two atoms the kernel runs that procedure in seconds, so `decide` proves
or refutes its validity.  The examples below are the ones the paper
`PSTPaper/` cites.  No `native_decide`: the pins at the end of the file are
those of the decision procedure's correctness proof.

Notation: `¬A` is `A ↠ ⊥`, `std C` is `¬¬C ↠ ◯C`.
-/

open PLLFormula

namespace PLLND.PST.Examples
open PLLND.Circuits

set_option maxRecDepth 100000

/-! ## One atom -/

/-- `◯p ↠ p` is not valid: a bounded delay is not no delay. -/
theorem notValidSomehowElim :
    ¬ UnboundedValid (.ifThen (.somehow (.prop "p")) (.prop "p")) := by decide

/-- `¬¬p ↠ ◯p` is not valid: stabilisation need not be bounded. -/
theorem notValidStd : ¬ UnboundedValid (std (.prop "p")) := by decide

/-- `¬¬(¬¬p ↠ ◯p)` is valid. -/
theorem validNotNotStd : UnboundedValid (notPLL (notPLL (std (.prop "p")))) := by decide

/-- `◯p ↠ ¬¬p` is valid. -/
theorem validSomehowNotNot :
    UnboundedValid (.ifThen (.somehow (.prop "p")) (notPLL (notPLL (.prop "p")))) := by decide

/-- `p ∨ ¬p` is not valid. -/
theorem notValidEM : ¬ UnboundedValid (.or (.prop "p") (notPLL (.prop "p"))) := by decide

/-- `¬¬p ↠ p` is not valid. -/
theorem notValidDNE :
    ¬ UnboundedValid (.ifThen (notPLL (notPLL (.prop "p"))) (.prop "p")) := by decide

/-- `¬p ∨ ¬¬p` is not valid. -/
theorem notValidWEM :
    ¬ UnboundedValid (.or (notPLL (.prop "p")) (notPLL (notPLL (.prop "p")))) := by decide

/-! ## Two atoms -/

/-- `(p ↠ q) ∨ (q ↠ p)` is not valid: the schema *linear* needs its `∨`-free
conclusion. -/
theorem notValidLinear :
    ¬ UnboundedValid (.or (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p"))) := by
  decide

/-- `(◯p ↠ ◯q) ↠ ◯(p ↠ q)` is not valid. -/
theorem notValidSomehowImp :
    ¬ UnboundedValid (.ifThen (.ifThen (.somehow (.prop "p")) (.somehow (.prop "q")))
      (.somehow (.ifThen (.prop "p") (.prop "q")))) := by decide +kernel

/-- `◯(p ∨ q) ↠ ◯p ∨ ◯q` is valid (an instance of *orDist*). -/
theorem validOrDist :
    UnboundedValid (.ifThen (.somehow (.or (.prop "p") (.prop "q")))
      (.or (.somehow (.prop "p")) (.somehow (.prop "q")))) := by decide +kernel

/-! ## Three atoms: Mendler's second scheme

Three atoms cost the kernel several gigabytes through the decision procedure
(measured 2026-12-18: 15 s and 3.4 GB above the imports for the formula
below), so this one is refuted by a frame given outright: an `∨`-free formula
that is valid is true in every frame (`trueIn_of_force`). -/

/-- Mendler's second scheme, `((φ ↠ ψ) ↠ γ) ∧ ((ψ ↠ φ) ↠ γ) ↠ γ`. -/
def lin (γ φ ψ : PLLFormula) : PLLFormula :=
  .ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ

/-- With `◯` in `γ` and in `φ` the scheme is not valid:
`((◯p ↠ q) ↠ ◯r) ∧ ((q ↠ ◯p) ↠ ◯r) ↠ ◯r` is false at the waiting world `∅`
of the frame `𝒞 = {∅, {q, r}, {p, q, r}}`, `ℰ = {∅, {q, r}}`. -/
theorem notValidLinModal :
    ¬ UnboundedValid (lin (.somehow (.prop "r")) (.somehow (.prop "p")) (.prop "q")) := fun h =>
  absurd
    (trueIn_of_force (A := lin (.somehow (.prop "r")) (.somehow (.prop "p")) (.prop "q"))
      ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩
      ((unboundedValid_iff _).1 h _ pos Set.univ _)
      (𝒞 := {∅, {"q", "r"}, {"p", "q", "r"}}) (ℰ := {∅, {"q", "r"}}) (by decide))
    (by decide)

end PLLND.PST.Examples

#axioms_within PLLND.PST.Examples.notValidSomehowElim [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.notValidStd [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.validNotNotStd [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.validSomehowNotNot [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.notValidEM [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.notValidDNE [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.notValidWEM [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.notValidLinear [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.notValidSomehowImp [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.validOrDist [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.notValidLinModal [propext, Classical.choice, Quot.sound]
