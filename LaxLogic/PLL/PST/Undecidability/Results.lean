import LaxLogic.PLL.PST.Undecidability.Criterion

/-!
# PST, stage 5, task 10: the canonical-formula criterion for ML (results)

The theorem of `Undecidability/Criterion.lean` restated with its type written
out, for the papers, which print a statement from its type; followed by an
`example` against the named statement of `Undecidability/Statements.lean`.
-/

namespace PLLND.PST.Undec
open PLLND.Circuits

/-- **The canonical-formula criterion for ML** (Almeida and Knudstorp,
Theorem 2.16, for `KripkeValid`).  For a finite partial order with least
element `r` and a closed domain relating upsets only, the canonical formula
is outside ML iff the poset has a Medvedev cover. -/
theorem canon_criterion (P : Type) [PartialOrder P] [Finite P] (r : P) (hr : ∀ q, r ≤ q)
    (D : Set P → Set P → Prop) (hD : ∀ U W, D U W → IsUpperSet U ∧ IsUpperSet W) :
    ¬ KripkeValid (canon P r D) ↔ Cover P D :=
  canonCriterion P r hr D hD

example : CanonCriterion := canon_criterion

end PLLND.PST.Undec

#axioms_within PLLND.PST.Undec.canon_criterion [propext, Classical.choice, Quot.sound]
