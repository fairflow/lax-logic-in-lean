import LaxLogic.PLL.PST.Effective.Check
import LaxLogic.PLL.PST.Effective.TilingResults

/-!
# PST, stage 5, tasks 11 and 12: effective versions and the tiling reduction (results)

The theorems of `Effective/Check.lean`, `Effective/TilingFormula.lean`,
`Effective/TilingGrid.lean` and `Effective/TilingResults.lean` restated with
their types written out, for the papers, which print a statement from its type
(as `Undecidability/Results.lean` does for task 10); each followed by an
`example` against the named statement of `Effective/Statements.lean` or
`Effective/Tiling.lean`.
-/

namespace PLLND.PST.Eff
open PLLND.Circuits

/-- **M2**: a certificate that passes the check refutes validity in the mask
frames.  The check is a program, and this proof does not use choice. -/
theorem check_sound (φ : PLLFormula) (c : Counter) :
    checkCounter φ c = true → ¬ MaskValid φ :=
  Mask.checkSound φ c

/-- **M3**: the Medvedev frames on bit masks give ML. -/
theorem mask_bridge (φ : PLLFormula) : KripkeValid φ ↔ MaskValid φ :=
  Mask.maskBridge φ

/-- **M4**: every formula outside ML has a certificate that passes the check. -/
theorem check_complete (φ : PLLFormula) :
    ¬ KripkeValid φ → ∃ c, checkCounter φ c = true :=
  Mask.checkComplete φ

/-- **M5**: ML is `Π⁰₁` with a decidable matrix: `mlCheckN n φ` decides validity
in the Medvedev frame on `n` points. -/
theorem ml_pi1 (φ : PLLFormula) : KripkeValid φ ↔ ∀ n, mlCheckN n φ = true :=
  Mask.mlPi1 φ

example : CheckSound := check_sound
example : MaskBridge := mask_bridge
example : CheckComplete := check_complete
example : MLPi1 := ml_pi1

namespace Tiling

/-- **T1**: `P_W` is a partial order with least element `0`. -/
theorem pw_rooted (W : List Tile) :
    (PW W).IsPO ∧ 0 < (PW W).n ∧ ∀ i < (PW W).n, (PW W).le 0 i = true :=
  pwRooted W

/-- **T3**: `ρ_W` is outside ML iff `P_W` has a cover with the closed domain `D_W`. -/
theorem rho_criterion (W : List Tile) (h : (PW W).IsPO) :
    ¬ KripkeValid (rhoW W) ↔ CoverW W h :=
  rhoCriterion W h

/-- **T4**: `Φ(W)` is outside ML iff `ρ_{W'}` is, for some nonempty sub-list `W'`. -/
theorem phi_criterion (W : List Tile) :
    ¬ KripkeValid (Phi W) ↔ ∃ s ∈ worlds W.length, ¬ KripkeValid (rhoW (subTiles W s)) :=
  phiCriterion W

/-- **T5** (Almeida and Knudstorp, Lemma 6.1): `W` tiles a torus iff some nonempty
sub-list tiles one using all its tiles. -/
theorem surj_range (W : List Tile) :
    Tiles W ↔ ∃ s ∈ worlds W.length, SurjTiles (subTiles W s) :=
  surjRange W

/-- **T6** (Almeida and Knudstorp, Theorem 10.1, as a program): given their
Propositions 8.5 and 9.4 for `P_W` and `D_W`, a tile set tiles a torus iff `Φ(W)`
is outside ML. -/
theorem tiling_reduction
    (h85 : ∀ (V : List Tile) (h : (PW V).IsPO), CoverW V h → Tiles V)
    (h94 : ∀ (V : List Tile) (h : (PW V).IsPO), V.Nodup → SurjTiles V → CoverW V h)
    (W : List Tile) (hW : W.Nodup) : Tiles W ↔ ¬ KripkeValid (Phi W) :=
  reduction h85 h94 W hW

/-- **T7**: the periodic tiling problem is `Σ⁰₁` with a decidable matrix: a tile
set tiles a torus iff some rectangle passes `checkGrid`. -/
theorem per_sigma1 (W : List Tile) : Tiles W ↔ ∃ m l g, checkGrid W m l g = true :=
  perSigma1 W

example : PWRooted := pw_rooted
example : RhoCriterion := rho_criterion
example : PhiCriterion := phi_criterion
example : SurjRange := surj_range
example : Reduction := tiling_reduction
example : PERSigma1 := per_sigma1

end Tiling
end PLLND.PST.Eff

#axioms_within PLLND.PST.Eff.check_sound [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.mask_bridge [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.check_complete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.ml_pi1 [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.pw_rooted [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.rho_criterion [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.phi_criterion [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.surj_range [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.tiling_reduction [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.per_sigma1 [propext, Quot.sound]
