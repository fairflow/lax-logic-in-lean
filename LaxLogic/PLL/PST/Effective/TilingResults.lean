import LaxLogic.PLL.PST.Effective.TilingFormula
import LaxLogic.PLL.PST.Effective.TilingGrid

/-!
# PST, stage 5, task 12: the reduction (T6)

Almeida and Knudstorp's Theorem 10.1, as a program: given their Propositions 8.5
and 9.4 for our objects (`Prop85`, `Prop94`), a tile set `W` tiles a torus iff the
formula `Φ(W)` is outside ML.  The join of T3, T4 and T5.
-/

namespace PLLND.PST.Eff.Tiling
open PLLND.Circuits

/-- **T6**. -/
theorem reduction : Reduction := by
  intro h85 h94 W hW
  have hpo : ∀ V, (PW V).IsPO := fun V => (pwRooted V).1
  rw [phiCriterion W]
  constructor
  · intro ht
    obtain ⟨s, hs, hsurj⟩ := (surjRange W).1 ht
    exact ⟨s, hs, (rhoCriterion _ (hpo _)).2 (h94 _ (hpo _) (subTiles_nodup hW) hsurj)⟩
  · rintro ⟨s, -, hn⟩
    exact tiles_mono (fun t ht => subTiles_sub ht) (h85 _ (hpo _) ((rhoCriterion _ (hpo _)).1 hn))

example : Reduction := reduction

end PLLND.PST.Eff.Tiling

#axioms_within PLLND.PST.Eff.Tiling.reduction [propext, Classical.choice, Quot.sound]
