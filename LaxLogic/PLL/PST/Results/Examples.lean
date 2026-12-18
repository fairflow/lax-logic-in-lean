import LaxLogic.PLL.Semantics.CircuitComplete
import LaxLogic.PLL.PST.Statements
import LaxLogic.PLL.PST.Results.IndepDelay

/-!
# PST: small formulas, decided in the kernel

2026-12-18.  Validity in all circuits is decidable (`decUnboundedValid`, in
`CircuitComplete.lean`): a formula is valid iff one of the `∨`-free formulas
of its normal form is true in all frames on its atoms.  For a formula with up
to two atoms the kernel runs that procedure in seconds, so `decide` proves
or refutes its validity.  The examples below are the ones the paper
`PSTPaper/` cites.  Two formulas with three atoms are settled otherwise: one
is refuted by a frame, one is derived in the calculus.  No `native_decide`: the pins at the end of the file are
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

/-! ## Formula (4) of Fairtlough and Mendler 2003

In "Intensional completeness in an extension of Gödel/Dummett logic" (Studia
Logica 73, 2003) the formula below is shown to have no uniform bound over
finite linear models in which a step may take infinitely long, and so not to
be a theorem of the calculus iLC-h of that paper.  Over executions every
delay is finite, and the formula is a theorem of St.  It is derived here, not
decided: three atoms.  The derivation uses one instance of *delay*, and no
derivation does without that schema (`fm4NeedsDelay`). -/

/-- Formula (4) of Fairtlough and Mendler 2003:
`(((p ↠ ◯q) ↠ ◯q) ↠ ◯r) ∧ ((p ↠ ◯q) ↠ ◯r) ↠ ◯r`. -/
def fm4 : PLLFormula :=
  .ifThen
    (.and
      (.ifThen (.ifThen (.ifThen (.prop "p") (.somehow (.prop "q"))) (.somehow (.prop "q")))
        (.somehow (.prop "r")))
      (.ifThen (.ifThen (.prop "p") (.somehow (.prop "q"))) (.somehow (.prop "r"))))
    (.somehow (.prop "r"))

/-- It is derivable: in PLL, from the instance of *delay* with `α := p`,
`β := q`, `D := ◯r`.  Write `Y` for `p ↠ ◯q` and `Z` for `◯p ↠ ◯q`; the two
are equivalent in PLL.  In the case `Z` the second conjunct gives `◯r`.  In
the case `Z ↠ ◯p`: from `Y` follow `Z`, then `◯p`, then `◯q`; so `Y ↠ ◯q`,
and the first conjunct gives `◯r`. -/
theorem fm4Derivable : CirD ∅ fm4 := by
  let P : PLLFormula := .prop "p"
  let Q : PLLFormula := .prop "q"
  let R : PLLFormula := .prop "r"
  let Y : PLLFormula := .ifThen P (.somehow Q)
  let Z : PLLFormula := .ifThen (.somehow P) (.somehow Q)
  let W : PLLFormula := .ifThen Z (.somehow P)
  let H₁ : PLLFormula := .ifThen (.ifThen Y (.somehow Q)) (.somehow R)
  let H₂ : PLLFormula := .ifThen Y (.somehow R)
  show CirD ∅ (.ifThen (.and H₁ H₂) (.somehow R))
  refine CirD.ded ?_
  have hH : CirD (insert (PLLFormula.and H₁ H₂) ∅) (.and H₁ H₂) := CirD.self
  have hdelay : CirD (insert (PLLFormula.and H₁ H₂) ∅) (byCases' Z W (.somehow R)) :=
    CirD.ax (CAx.delay (α := P) (β := Q) (D := .somehow R)
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial)
  refine (hdelay.mp ?_).mp ?_
  · -- the case `Z`
    refine CirD.ded ?_
    have h₂ : CirD (insert Z (insert (PLLFormula.and H₁ H₂) ∅)) H₂ := (CirD.and_right hH).wk
    refine h₂.mp (CirD.ded ?_)
    have hZ : CirD (insert P (insert Z (insert (PLLFormula.and H₁ H₂) ∅))) Z := CirD.self.wk
    exact hZ.mp (CirD.lax CirD.self)
  · -- the case `Z ↠ ◯p`
    refine CirD.ded ?_
    have h₁ : CirD (insert W (insert (PLLFormula.and H₁ H₂) ∅)) H₁ := (CirD.and_left hH).wk
    refine h₁.mp (CirD.ded ?_)
    have hZ : CirD (insert Y (insert W (insert (PLLFormula.and H₁ H₂) ∅))) Z := by
      refine CirD.ded ?_
      refine CirD.bind CirD.self ?_
      have hY : CirD (insert P (insert (.somehow P)
          (insert Y (insert W (insert (PLLFormula.and H₁ H₂) ∅))))) Y := CirD.self.wk.wk
      exact hY.mp CirD.self
    have hW : CirD (insert Y (insert W (insert (PLLFormula.and H₁ H₂) ∅))) W := CirD.self.wk
    exact hZ.mp (hW.mp hZ)

/-- So it is valid: one bound serves it in every execution. -/
theorem validFm4 : UnboundedValid fm4 := cirD_sound fm4Derivable

open IndepDelay in
/-- Formula (4) is not derivable in PLL from instances of the schemas other
than *delay*.  It is not forced at the team of all seven points of the model
`M12` of `Results/IndepDelay.lean`: with `Y := p ↠ ◯q`, the formula `Y` fails
at the team of the points above `w2` and `Y ↠ ◯q` at the team of the points
above `w1`, so both conjuncts hold at every team, and `◯r` fails at the team
of all points. -/
theorem fm4NeedsDelay : ¬ DerivableWithout .delay fm4 := by
  intro hd
  have h : M12.force (Team.above .w0) fm4 :=
    force_of_derivableWithout_delay hd (Team.above .w0)
  -- a team that contains `w0` is the team of all points
  have hall : ∀ Z : Team, P7.w0 ∈ Z.pts → ∀ V : Team, M12.Ri Z V :=
    fun Z hw _ k _ => Z.closed (P7.w0_le k) hw
  -- `Y` fails at the team above `w2`
  have hY : ¬ M12.force (Team.above .w2) (.ifThen (.prop "p") (.somehow (.prop "q"))) := by
    intro h'
    have hp : M12.force (Team.above .w2) (.prop "p") :=
      fun k hk => atomLvl_p.le.trans (P7.lvl_mono (k := .w2) hk)
    have hq := (force_somehow_iff _ (.prop "q")).1 (h' _ (M12.refl_i _) hp) .w2
      ⟨P7.le_refl _, Or.inr ⟨.w2, P7.le_refl _, rfl, P7.le_refl _⟩⟩
    exact absurd hq (by decide)
  -- `Y ↠ ◯q` fails at the team above `w1`
  have hYq : ¬ M12.force (Team.above .w1)
      (.ifThen (.ifThen (.prop "p") (.somehow (.prop "q"))) (.somehow (.prop "q"))) := by
    intro h'
    have hY' : M12.force (Team.above .w1) (.ifThen (.prop "p") (.somehow (.prop "q"))) := by
      intro (Z : Team) hZ hp
      refine (force_somehow_iff Z (.prop "q")).2 ?_
      rintro k ⟨_, rfl | ⟨l, hl, hw, _⟩⟩
      · decide
      · have e : l = .w1 := P7.eq_w1_of_wait hw (hZ hl)
        subst e
        exact absurd (hp .w1 hl) (by decide)
    have hq := (force_somehow_iff _ (.prop "q")).1 (h' _ (M12.refl_i _) hY') .w1
      ⟨P7.le_refl _, Or.inr ⟨.w1, P7.le_refl _, rfl, P7.le_refl _⟩⟩
    exact absurd hq (by decide)
  have h₁ : M12.force (Team.above .w0)
      (.ifThen (.ifThen (.ifThen (.prop "p") (.somehow (.prop "q"))) (.somehow (.prop "q")))
        (.somehow (.prop "r"))) := by
    intro (Z : Team) _ hZ
    by_cases hw : P7.w0 ∈ Z.pts
    · exact absurd (M12.force_hered (hall Z hw _) hZ) hYq
    · exact force_r hw
  have h₂ : M12.force (Team.above .w0)
      (.ifThen (.ifThen (.prop "p") (.somehow (.prop "q"))) (.somehow (.prop "r"))) := by
    intro (Z : Team) _ hZ
    by_cases hw : P7.w0 ∈ Z.pts
    · exact absurd (M12.force_hered (hall Z hw _) hZ) hY
    · exact force_r hw
  have hr := (force_somehow_iff _ (.prop "r")).1 (h _ (M12.refl_i _) ⟨h₁, h₂⟩) .w0
    ⟨P7.le_refl _, Or.inr ⟨.w0, P7.le_refl _, rfl, P7.le_refl _⟩⟩
  exact absurd hr (by decide)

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
#axioms_within PLLND.PST.Examples.fm4Derivable [propext]
#axioms_within PLLND.PST.Examples.validFm4 [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Examples.fm4NeedsDelay [propext, Classical.choice, Quot.sound]
