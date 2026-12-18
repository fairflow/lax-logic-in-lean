import LaxLogic.PLL.PST.Statements

/-!
# PST: the family of rules, and Mendler's Propositions 4.1(ii) and 4.2

Task A of the campaign's stage 2.  Each goal is a named proposition of
`LaxLogic/PLL/PST/Statements.lean`; the theorem here has that name in lower
camel case.

* `instOfIff : InstOfIff`: the instances of the seven schemas are the axioms
  `CAx`.
* `cirNDIff : CirNDIff`: the family `CirND` (the twelve rules of `LaxND` and
  the rule `ax`) derives what `CirD` derives.  Its two halves are
  `cirD_of_cirND` and `cirND_of_cirD`; the second rests on weakening for the
  family (`renameND`) and on `substND`: a `LaxND` derivation from formulas
  that the family derives.
* `somehowNotNot : SomehowNotNot`: `[] ⊢ ◯φ ↠ ¬¬φ`, by the one `LaxND` term
  `somehowNotNotND` from the axiom `¬◯⊥`.
* `classicalCollapse : ClassicalCollapse`: `¬¬φ ↠ φ ⊢ ◯φ ↠ φ`.
* `somehowAdmissible : SomehowAdmissible`: if `◯φ` is valid, so is `φ`.
* `mendlerLinSound : MendlerLinSound`: `((φ ↠ ψ) ↠ γ) ∧ ((ψ ↠ φ) ↠ γ) ↠ γ` is
  valid for flat `γ` and any `φ`, `ψ`.  The lemma in the model of all
  executions is `mendlerLin_force`.
-/

open PLLFormula

namespace PLLND.PST.Basic
open PLLND.Circuits

/-! ## 1. The instances of the schemas -/

/-- The instances of the schemas are the axioms `CAx`. -/
theorem instOfIff : InstOfIff := by
  intro χ
  constructor
  · intro h
    cases h with
    | noFail => exact ⟨.noFail, .noFail⟩
    | orDist φ ψ => exact ⟨.orDist, .orDist φ ψ⟩
    | split φ ψ hA => exact ⟨.split, .split φ ψ hA⟩
    | linear hα hβ hD => exact ⟨.linear, .linear hα hβ hD⟩
    | delay hα hβ hD => exact ⟨.delay, .delay hα hβ hD⟩
    | wait hA hC hD => exact ⟨.wait, .wait hA hC hD⟩
    | bounded hα hC => exact ⟨.bounded, .bounded hα hC⟩
  · rintro ⟨s, h⟩
    cases h with
    | noFail => exact .noFail
    | orDist φ ψ => exact .orDist φ ψ
    | split φ ψ hA => exact .split φ ψ hA
    | linear hα hβ hD => exact .linear hα hβ hD
    | delay hα hβ hD => exact .delay hα hβ hD
    | wait hA hC hD => exact .wait hA hC hD
    | bounded hα hC => exact .bounded hα hC

/-! ## 2. The family `CirND` and the calculus `CirD` -/

/-- An inclusion of lists, under one more formula on both sides. -/
theorem consMono {Γ Γ' : List PLLFormula} {χ : PLLFormula}
    (H : ∀ ψ, ψ ∈ Γ → ψ ∈ Γ') : ∀ ψ, ψ ∈ χ :: Γ → ψ ∈ χ :: Γ' := by
  intro ψ h
  rcases List.mem_cons.1 h with rfl | h
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (H _ h)

/-- Weakening, exchange and contraction for the family: a derivation from
`Γ` is one from any list that has the members of `Γ`. -/
def renameND {Γ Γ' : List PLLFormula} {φ : PLLFormula}
    (H : ∀ ψ, ψ ∈ Γ → ψ ∈ Γ') : CirND Γ φ → CirND Γ' φ
  | .iden h => .iden (H _ h)
  | .falsoElim φ p => .falsoElim φ (renameND H p)
  | .impIntro p => .impIntro (renameND (consMono H) p)
  | .impElim p₁ p₂ => .impElim (renameND H p₁) (renameND H p₂)
  | .andIntro p₁ p₂ => .andIntro (renameND H p₁) (renameND H p₂)
  | .andElim1 p => .andElim1 (renameND H p)
  | .andElim2 p => .andElim2 (renameND H p)
  | .orIntro1 p => .orIntro1 (renameND H p)
  | .orIntro2 p => .orIntro2 (renameND H p)
  | .orElim p₀ p₁ p₂ =>
      .orElim (renameND H p₀) (renameND (consMono H) p₁) (renameND (consMono H) p₂)
  | .laxIntro p => .laxIntro (renameND H p)
  | .laxElim p₁ p₂ => .laxElim (renameND H p₁) (renameND (consMono H) p₂)
  | .ax s h => .ax s h

/-- Weakening by one formula. -/
def weakenND {Γ : List PLLFormula} {φ : PLLFormula} (ψ : PLLFormula) :
    CirND Γ φ → CirND (ψ :: Γ) φ :=
  renameND fun _ h => List.mem_cons_of_mem _ h

/-- The members of `A :: Γ` are `A` and the members of `Γ`. -/
theorem cons_subset (A : PLLFormula) (Γ : List PLLFormula) :
    {χ | χ ∈ A :: Γ} ⊆ insert A {χ | χ ∈ Γ} := by
  intro χ hχ
  have hχ : χ ∈ A :: Γ := hχ
  rcases List.mem_cons.1 hχ with rfl | h
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ h

/-- What the family derives from a list, `CirD` derives from its members. -/
theorem cirD_of_cirND {Γ : List PLLFormula} {φ : PLLFormula} (p : CirND Γ φ) :
    CirD {χ | χ ∈ Γ} φ := by
  induction p with
  | iden h => exact CirD.hyp h
  | falsoElim φ _ ih => exact CirD.exfalso ih
  | impIntro _ ih => exact CirD.ded (CirD.mono (cons_subset _ _) ih)
  | impElim _ _ ih₁ ih₂ => exact CirD.mp ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact CirD.and_intro ih₁ ih₂
  | andElim1 _ ih => exact CirD.and_left ih
  | andElim2 _ ih => exact CirD.and_right ih
  | orIntro1 _ ih => exact CirD.or_left ih
  | orIntro2 _ ih => exact CirD.or_right ih
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      exact CirD.or_elim ih₀ (CirD.mono (cons_subset _ _) ih₁)
        (CirD.mono (cons_subset _ _) ih₂)
  | laxIntro _ ih => exact CirD.lax ih
  | laxElim _ _ ih₁ ih₂ => exact CirD.bind ih₁ (CirD.mono (cons_subset _ _) ih₂)
  | ax s h => exact CirD.ax ((instOfIff _).2 ⟨s, h⟩)

/-- Under one more hypothesis `A`, on both sides. -/
theorem consHyp {Δ Γ : List PLLFormula} {A : PLLFormula}
    (H : ∀ χ ∈ Δ, Nonempty (CirND Γ χ)) : ∀ χ ∈ A :: Δ, Nonempty (CirND (A :: Γ) χ) := by
  intro χ hχ
  rcases List.mem_cons.1 hχ with rfl | hχ
  · exact ⟨.iden (List.mem_cons_self ..)⟩
  · exact (H χ hχ).elim fun q => ⟨weakenND _ q⟩

/-- A `LaxND` derivation from formulas that the family derives from `Γ` gives a
derivation of the family from `Γ`. -/
theorem substND {Δ : List PLLFormula} {φ : PLLFormula} (p : LaxND Δ φ) :
    ∀ Γ : List PLLFormula, (∀ χ ∈ Δ, Nonempty (CirND Γ χ)) → Nonempty (CirND Γ φ) := by
  induction p with
  | iden h => exact fun Γ H => H _ h
  | falsoElim φ _ ih => exact fun Γ H => (ih Γ H).elim fun q => ⟨.falsoElim φ q⟩
  | impIntro _ ih => exact fun Γ H => (ih (_ :: Γ) (consHyp H)).elim fun q => ⟨.impIntro q⟩
  | impElim _ _ ih₁ ih₂ =>
      exact fun Γ H => (ih₁ Γ H).elim fun q₁ => (ih₂ Γ H).elim fun q₂ => ⟨.impElim q₁ q₂⟩
  | andIntro _ _ ih₁ ih₂ =>
      exact fun Γ H => (ih₁ Γ H).elim fun q₁ => (ih₂ Γ H).elim fun q₂ => ⟨.andIntro q₁ q₂⟩
  | andElim1 _ ih => exact fun Γ H => (ih Γ H).elim fun q => ⟨.andElim1 q⟩
  | andElim2 _ ih => exact fun Γ H => (ih Γ H).elim fun q => ⟨.andElim2 q⟩
  | orIntro1 _ ih => exact fun Γ H => (ih Γ H).elim fun q => ⟨.orIntro1 q⟩
  | orIntro2 _ ih => exact fun Γ H => (ih Γ H).elim fun q => ⟨.orIntro2 q⟩
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      exact fun Γ H => (ih₀ Γ H).elim fun q₀ => (ih₁ (_ :: Γ) (consHyp H)).elim fun q₁ =>
        (ih₂ (_ :: Γ) (consHyp H)).elim fun q₂ => ⟨.orElim q₀ q₁ q₂⟩
  | laxIntro _ ih => exact fun Γ H => (ih Γ H).elim fun q => ⟨.laxIntro q⟩
  | laxElim _ _ ih₁ ih₂ =>
      exact fun Γ H => (ih₁ Γ H).elim fun q₁ => (ih₂ (_ :: Γ) (consHyp H)).elim fun q₂ =>
        ⟨.laxElim q₁ q₂⟩

/-- What `CirD` derives from the members of a list, the family derives from
the list. -/
theorem cirND_of_cirD {Γ : List PLLFormula} {φ : PLLFormula} (h : CirD {χ | χ ∈ Γ} φ) :
    Nonempty (CirND Γ φ) := by
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := h
  refine substND p Γ fun χ hχ => ?_
  rcases hΔ χ hχ with h | h
  · exact ⟨.iden h⟩
  · obtain ⟨s, hs⟩ := (instOfIff χ).1 h
    exact ⟨.ax s hs⟩

/-- The family derives what `CirD` derives. -/
theorem cirNDIff : CirNDIff := fun _ _ => ⟨fun ⟨p⟩ => cirD_of_cirND p, cirND_of_cirD⟩

/-! ## 3. Mendler's Proposition 4.2 -/

/-- `¬◯⊥ ⊢ ◯φ ↠ ¬¬φ` in PLL: from `◯φ` and `¬φ`, `φ` gives `◯⊥`, so `◯⊥`. -/
def somehowNotNotND (φ : PLLFormula) :
    LaxND [notPLL (.somehow .falsePLL)] (.ifThen (.somehow φ) (notPLL (notPLL φ))) :=
  .impIntro <| .impIntro <|
    .impElim (φ := .somehow .falsePLL)
      (.iden (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (.laxElim (φ := φ)
        (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (.laxIntro (.impElim (φ := φ)
          (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (.iden (List.mem_cons_self ..)))))

/-- `◯φ ↠ ¬¬φ` is a theorem. -/
theorem somehowNotNot : SomehowNotNot := fun φ =>
  ⟨[notPLL (.somehow .falsePLL)],
    fun _ hχ => .inr (List.mem_singleton.1 hχ ▸ CAx.noFail), ⟨somehowNotNotND φ⟩⟩

/-- From `¬¬φ ↠ φ`, `◯φ ↠ φ`. -/
theorem classicalCollapse : ClassicalCollapse := fun φ =>
  CirD.ded (CirD.mp (A := notPLL (notPLL φ))
    (CirD.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (CirD.mp (A := .somehow φ) (CirD.mono (Set.empty_subset _) (somehowNotNot φ)) CirD.self))

/-! ## 4. Mendler's Proposition 4.1(ii) -/

/-- If `◯φ` is valid, so is `φ`: every execution is a shift of another. -/
theorem somehowAdmissible : SomehowAdmissible := by
  intro φ h S lit
  obtain ⟨⟨n, e⟩, he⟩ := h S lit
  refine ⟨e, fun V => ?_⟩
  have hV : shift (fun a t => V a (t - n)) n = V := by
    funext a t
    show V a (t + n - n) = V a t
    rw [Nat.add_sub_cancel]
  have h' : LSolves lit φ e (shift (fun a t => V a (t - n)) n) := he _
  rwa [hV] at h'

/-! ## 5. Mendler's second scheme -/

/-- In the model of all executions, `((φ ↠ ψ) ↠ γ) ∧ ((ψ ↠ φ) ↠ γ) ↠ γ` holds
at every world, for flat `γ`: on an orbit, `φ ↠ ψ` or `ψ ↠ φ` holds. -/
theorem mendlerLin_force {S : Type} {lit : Reading S} (γ φ ψ : PLLFormula) (hγ : Flat γ)
    (w : (UM lit).W) : (UM lit).force w
      (.ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ) := by
  intro v _ hv
  refine flat_of_orbits γ hγ v fun V t hV ht => ?_
  rcases orb_linear (lit := lit) V t φ ψ with h | h
  · exact hv.1 (orb lit V t) ⟨hV, ht⟩ h
  · exact hv.2 (orb lit V t) ⟨hV, ht⟩ h

/-- Mendler's second scheme is valid for all `φ` and `ψ`, when `γ` is flat. -/
theorem mendlerLinSound : MendlerLinSound := by
  intro γ φ ψ hγ S lit
  obtain ⟨d, hd⟩ := (circuitValid_iff (lit := lit) univ_invariant _).1
    fun w => mendlerLin_force γ φ ψ hγ w
  exact ⟨d, fun V => hd V trivial⟩

end PLLND.PST.Basic

#axioms_within PLLND.PST.Basic.instOfIff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Basic.cirNDIff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Basic.somehowNotNot [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Basic.classicalCollapse [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Basic.somehowAdmissible [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Basic.mendlerLinSound [propext, Classical.choice, Quot.sound]
