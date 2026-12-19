import LaxLogic.PLL.PST.Closure.Proofs

/-!
# PST, stage 5, task 9: the closure and the core under substitution (results)

The theorems of `Closure/Proofs.lean` restated with their types written out,
for the paper (§8, "Closure and core"), which prints a statement from its
type.  Each is followed by an `example` against the named statement of
`Closure/Statements.lean`.
-/

open PLLFormula

namespace PLLND.PST.SubstClosure
open PLLND.Circuits PLLND.PST

/-- **The closure of St under substitution is LC with `◯` read as `¬¬`.** -/
theorem closure_iff_lc (φ : PLLFormula) : Closure φ ↔ LC (nn φ) := closureIffLC φ

example : ClosureIffLC := closure_iff_lc

/-- On `◯`-free formulas the closure is LC. -/
theorem closure_iff_lc_frag (φ : PLLFormula) (hφ : isIPL φ) : Closure φ ↔ LC φ :=
  closureIffLCFrag φ hφ

example : ClosureIffLCFrag := closure_iff_lc_frag

/-- St with the rule of substitution derives exactly the closure. -/
theorem derives_cax_iff_closure (φ : PLLFormula) : Derives {A | CAx A} φ ↔ Closure φ :=
  closureOfAxioms φ

example : ClosureOfAxioms := derives_cax_iff_closure

/-- In the closure `◯φ` and `¬¬φ` are equivalent. -/
theorem closure_somehow_nn (φ : PLLFormula) :
    Closure (.ifThen (.somehow φ) (notPLL (notPLL φ))) ∧
    Closure (.ifThen (notPLL (notPLL φ)) (.somehow φ)) := closureSomehow φ

example : ClosureSomehow := closure_somehow_nn

/-- ML is inside the `◯`-free valid formulas. -/
theorem finiteProblem_valid (φ : PLLFormula) (hφ : isIPL φ) (h : FiniteProblemValid φ) :
    UnboundedValid φ := coreSubValid φ hφ h

example : CoreSubValid := finiteProblem_valid

/-- `((p ↠ q) ↠ r) ↠ ((q ↠ p) ↠ r) ↠ r`, an instance of *linear*, is valid and
not in ML. -/
theorem linear_valid_not_ML :
    UnboundedValid (.ifThen (.ifThen (.ifThen (.prop "p") (.prop "q")) (.prop "r"))
      (.ifThen (.ifThen (.ifThen (.prop "q") (.prop "p")) (.prop "r")) (.prop "r"))) ∧
    ¬ FiniteProblemValid (.ifThen (.ifThen (.ifThen (.prop "p") (.prop "q")) (.prop "r"))
      (.ifThen (.ifThen (.ifThen (.prop "q") (.prop "p")) (.prop "r")) (.prop "r"))) :=
  coreWitness

example : CoreWitness := linear_valid_not_ML

/-- Dummett's formula `(p ↠ q) ∨ (q ↠ p)` is in the closure and is not valid. -/
theorem dummett_closure_not_valid :
    Closure (.or (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p"))) ∧
    ¬ UnboundedValid (.or (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p"))) :=
  closureWitness

example : ClosureWitness := dummett_closure_not_valid

end PLLND.PST.SubstClosure

#axioms_within PLLND.PST.SubstClosure.closure_iff_lc [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.closure_iff_lc_frag [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.derives_cax_iff_closure [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.closure_somehow_nn [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.finiteProblem_valid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.linear_valid_not_ML [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.dummett_closure_not_valid [propext, Classical.choice, Quot.sound]
