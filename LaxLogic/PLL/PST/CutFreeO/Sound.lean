import LaxLogic.PLL.PST.CutFreeO.Statements
import LaxLogic.PLL.PST.CutFree.Sound
import LaxLogic.PLL.PST.Results.Wait

/-!
# PST stage 5, task 2: soundness of the calculus `H` (D1)

`Der K K' Γ C` gives `CirD {x | x ∈ Γ} C`, for all sets `K`, `K'`, and so
`StD {x | x ∈ Γ} C` (`Wait.sixSchemas`).  The rules *Split* and `◯∨R` are
sound because a formula and the disjunction of its normal form `dnf` derive
each other in St (`dnf_equivO`, the analogue for `dnf` of `nf_equiv` of
`CircuitComplete.lean`); *Lin*, *Delay*, *Bounded*, *NoFail* are instances
of the schemas *linear*, *delay*, *bounded*, *noFail*.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (dnf orFreeB orFreeB_iff choicesC mem_choicesC_one mem_choicesC_cons
  dnf_orFree dnf_ne set_cons)

/-! ## 1. The normal form in St -/

/-- Choosing a disjunct for every `α`: the elimination rule for `choicesC`,
in St. -/
theorem choicesC_elimO {βs : List PLLFormula} (hne : βs ≠ []) {χ : PLLFormula} :
    ∀ (αs : List PLLFormula) {Γ : Set PLLFormula}, (∀ α ∈ αs, OrFree α) →
      (∀ α ∈ αs, CirD Γ (.ifThen α (bigOr βs))) →
      (∀ γ ∈ choicesC αs βs, CirD (insert γ Γ) χ) → CirD Γ χ
  | [], _, _, _, h => .cut (.ded .self) (h _ (List.mem_singleton.2 rfl))
  | [α], _, hα, hΓ, h =>
      CirD.split_bigOr (hα α (List.mem_singleton_self _)) hne
        (hΓ α (List.mem_singleton_self _))
        fun β hβ' => h _ (mem_choicesC_one.2 ⟨β, hβ', rfl⟩)
  | α :: α' :: αs, Γ, hα, hΓ, h => by
      refine CirD.split_bigOr (hα α (List.mem_cons_self ..)) hne (hΓ α (List.mem_cons_self ..))
        fun β hβ' => ?_
      refine choicesC_elimO hne (α' :: αs) (fun a h => hα a (List.mem_cons_of_mem _ h))
        (fun a h => (hΓ a (List.mem_cons_of_mem _ h)).wk) fun γ hγ => ?_
      refine .cut (A := .and (.ifThen α β) γ) (.and_intro CirD.self.wk .self) ?_
      exact (h _ (mem_choicesC_cons.2 ⟨β, hβ', γ, hγ, rfl⟩)).mono
        (Set.insert_subset_insert ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))

theorem choicesC_applyO {βs : List PLLFormula} :
    ∀ (αs : List PLLFormula), ∀ γ ∈ choicesC αs βs,
      ∀ α ∈ αs, ∃ β ∈ βs, ∀ Γ, CirD Γ γ → CirD Γ (.ifThen α β)
  | [], _, _, _, hα => (List.not_mem_nil hα).elim
  | [α'], γ, h, α, hα => by
      obtain ⟨β, hβ, rfl⟩ := mem_choicesC_one.1 h
      rw [List.mem_singleton.1 hα]
      exact ⟨β, hβ, fun _ h => h⟩
  | α' :: α'' :: αs, γ, h, α, hα => by
      obtain ⟨β, hβ, γ', hγ', rfl⟩ := mem_choicesC_cons.1 h
      rcases List.mem_cons.1 hα with rfl | hα
      · exact ⟨β, hβ, fun _ h => h.and_left⟩
      · obtain ⟨β', hβ', h'⟩ := choicesC_applyO (α'' :: αs) γ' hγ' α hα
        exact ⟨β', hβ', fun Γ h => h' Γ h.and_right⟩

theorem single_equivO (φ : PLLFormula) (Γ : Set PLLFormula) :
    (CirD Γ φ → CirD Γ (bigOr [φ])) ∧ ∀ α ∈ [φ], CirD Γ α → CirD Γ φ :=
  ⟨fun h => h.or_left, fun _ hα h => List.mem_singleton.1 hα ▸ h⟩

/-- `◯` distributes over a finite disjunction. -/
theorem lax_bigOr : ∀ (l : List PLLFormula) (Γ : Set PLLFormula),
    CirD Γ (.somehow (bigOr l)) → CirD Γ (bigOr (l.map .somehow))
  | [], _, h => h.noFail
  | α :: l, Γ, h => by
      show CirD Γ (.or (.somehow α) (bigOr (l.map .somehow)))
      exact ((CirD.ax (.orDist α (bigOr l))).mp h).or_elim (CirD.or_left .self)
        (CirD.or_right (lax_bigOr l _ .self))

/-- **The normal form `dnf` in St.**  A formula and the disjunction of its
normal form derive each other. -/
theorem dnf_equivO (φ : PLLFormula) : ∀ Γ : Set PLLFormula,
    (CirD Γ φ → CirD Γ (bigOr (dnf φ))) ∧ ∀ α ∈ dnf φ, CirD Γ α → CirD Γ φ := by
  induction φ with
  | prop p => exact fun Γ => single_equivO _ Γ
  | falsePLL => exact fun Γ => single_equivO _ Γ
  | and φ ψ ihφ ihψ =>
      intro Γ
      unfold dnf
      split
      · exact single_equivO _ Γ
      constructor
      · intro h
        refine ((ihφ Γ).1 h.and_left).bigOr_elim fun α hα => ?_
        refine ((ihψ _).1 h.and_right.wk).bigOr_elim fun β hβ => ?_
        exact .bigOr_intro (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)
          (.and_intro CirD.self.wk .self)
      · intro γ hγ h
        obtain ⟨α, hα, hγ⟩ := List.mem_flatMap.1 hγ
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
        exact .and_intro ((ihφ Γ).2 α hα h.and_left) ((ihψ Γ).2 β hβ h.and_right)
  | or φ ψ ihφ ihψ =>
      intro Γ
      constructor
      · intro h
        refine h.or_elim ?_ ?_
        · exact ((ihφ _).1 .self).bigOr_elim fun α hα =>
            .bigOr_intro (List.mem_append_left _ hα) .self
        · exact ((ihψ _).1 .self).bigOr_elim fun α hα =>
            .bigOr_intro (List.mem_append_right _ hα) .self
      · intro α hα h
        rcases List.mem_append.1 hα with hα | hα
        · exact ((ihφ Γ).2 α hα h).or_left
        · exact ((ihψ Γ).2 α hα h).or_right
  | ifThen φ ψ ihφ ihψ =>
      intro Γ
      unfold dnf
      split
      · exact single_equivO _ Γ
      constructor
      · intro h
        refine choicesC_elimO (dnf_ne ψ) (dnf φ) (dnf_orFree φ)
          (fun α hα => .ded ((ihψ _).1 (h.wk.mp ((ihφ _).2 α hα .self)))) fun γ hγ => ?_
        exact .bigOr_intro hγ .self
      · intro γ hγ h
        refine .ded (((ihφ _).1 .self).bigOr_elim fun α hα => ?_)
        obtain ⟨β, hβ, h'⟩ := choicesC_applyO _ γ hγ α hα
        exact (ihψ _).2 β hβ ((h' _ h.wk.wk).mp .self)
  | somehow φ ih =>
      intro Γ
      unfold dnf
      split
      · exact single_equivO _ Γ
      constructor
      · intro h
        exact lax_bigOr _ Γ (h.bind (.lax ((ih _).1 .self)))
      · intro γ hγ h
        obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hγ
        exact h.bind (.lax ((ih _).2 α hα .self))

/-! ## 2. Soundness -/

/-- **Soundness** in `CirD`, for all sets `K`, `K'`. -/
theorem soundC {K K' : List PLLFormula} :
    ∀ {Γ : List PLLFormula} {C : PLLFormula}, Der K K' Γ C → CirD {x | x ∈ Γ} C
  | _, _, .ax h => CirD.hyp h
  | _, _, .botL h => CirD.exfalso (CirD.hyp h)
  | _, _, .andL h d => by
      have d' := soundC d
      rw [set_cons, set_cons] at d'
      exact CirD.cut (CirD.and_right (CirD.hyp h)) (CirD.cut (CirD.and_left (CirD.hyp h)).wk d')
  | _, _, .andR d₁ d₂ => CirD.and_intro (soundC d₁) (soundC d₂)
  | _, _, .orL h d₁ d₂ => by
      have d₁' := soundC d₁
      have d₂' := soundC d₂
      rw [set_cons] at d₁' d₂'
      exact CirD.or_elim (CirD.hyp h) d₁' d₂'
  | _, _, .orR₁ d => CirD.or_left (soundC d)
  | _, _, .orR₂ d => CirD.or_right (soundC d)
  | _, _, .impR d => by
      have d' := soundC d
      rw [set_cons] at d'
      exact CirD.ded d'
  | _, _, .impL h d₁ d₂ => by
      have d₂' := soundC d₂
      rw [set_cons] at d₂'
      exact CirD.cut ((CirD.hyp h).mp (soundC d₁)) d₂'
  | _, _, .laxR d => CirD.lax (soundC d)
  | _, _, .laxL h d => by
      have d' := soundC d
      rw [set_cons] at d'
      exact CirD.bind (CirD.hyp h) d'
  | _, _, .laxDnf (D := D) _ hα d =>
      CirD.bind (soundC d) (CirD.lax ((dnf_equivO D _).2 _ hα CirD.self))
  | _, _, .split (γ := γ) h _ d => by
      refine ((dnf_equivO γ _).1 (CirD.hyp h)).bigOr_elim fun α hα => ?_
      have d' := soundC (d α hα)
      rw [set_cons] at d'
      exact d'
  | _, _, .lin _ _ hα' hβ' hC d₁ d₂ => by
      have d₁' := soundC d₁
      have d₂' := soundC d₂
      rw [set_cons] at d₁' d₂'
      exact ((CirD.ax (CAx.linear hα' hβ' hC)).mp (CirD.ded d₁')).mp (CirD.ded d₂')
  | _, _, .delay _ _ hα' hβ' hC d₁ d₂ => by
      have d₁' := soundC d₁
      have d₂' := soundC d₂
      rw [set_cons] at d₁' d₂'
      exact ((CirD.ax (CAx.delay hα' hβ' hC)).mp (CirD.ded d₁')).mp (CirD.ded d₂')
  | _, _, .bounded _ hC' hα d => by
      have d' := soundC d
      rw [set_cons] at d'
      exact (CirD.ax (CAx.bounded hα hC')).mp (CirD.ded d')
  | _, _, .noFail d => CirD.exfalso (CirD.noFail (soundC d))

/-- **D1.** -/
theorem d1 : D1 := fun _ _ ⟨d⟩ => (Wait.sixSchemas _ _).2 (soundC d)

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Classical.choice, Quot.sound]
