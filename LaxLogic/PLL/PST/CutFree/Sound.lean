import LaxLogic.PLL.PST.CutFree.Statements
import LaxLogic.PLL.PST.Results.Fragment

/-!
# PST stage 5, task 1: soundness of the cut-free calculus (C1)

`Der K Γ C` gives `IpcD IAx {x | x ∈ Γ} C`, for every comparison set `K`.
The rule *Split* is sound because a `◯`-free `γ` derives the disjunction of
its normal form `dnf γ` (`dnf_equiv`, the analogue for `dnf` of `nf_equivI`
of `Results/Fragment.lean`); *Lin* is an instance of the scheme *linear*.
-/

open PLLFormula

namespace PLLND.PST.CutFree
open PLLND.Circuits PLLND.PST.Fragment

/-! ## 1. The Boolean tests -/

theorem orFreeB_iff : ∀ φ : PLLFormula, orFreeB φ = true ↔ OrFree φ
  | .prop _ => by simp [orFreeB, OrFree]
  | .falsePLL => by simp [orFreeB, OrFree]
  | .and φ ψ => by simp [orFreeB, OrFree, orFreeB_iff φ, orFreeB_iff ψ]
  | .or _ _ => by simp [orFreeB, OrFree]
  | .ifThen φ ψ => by simp [orFreeB, OrFree, orFreeB_iff φ, orFreeB_iff ψ]
  | .somehow φ => by simp [orFreeB, OrFree, orFreeB_iff φ]

theorem flatB_iff : ∀ φ : PLLFormula, flatB φ = true ↔ Flat φ
  | .prop _ => by simp [flatB, Flat, OrFree, isIPL]
  | .falsePLL => by simp [flatB, Flat, OrFree, isIPL]
  | .and φ ψ => by
      simp only [flatB, Bool.and_eq_true, flatB_iff φ, flatB_iff ψ, Flat, OrFree, isIPL]
      tauto
  | .or _ _ => by simp [flatB, Flat, OrFree]
  | .ifThen φ ψ => by
      simp only [flatB, Bool.and_eq_true, flatB_iff φ, flatB_iff ψ, Flat, OrFree, isIPL]
      tauto
  | .somehow _ => by simp [flatB, Flat, isIPL]

theorem set_cons (A : PLLFormula) (Γ : List PLLFormula) :
    {x | x ∈ A :: Γ} = insert A {x | x ∈ Γ} := by
  ext x; simp

/-! ## 2. The normal form `dnf` -/

theorem mem_choicesC_one {α γ : PLLFormula} {βs : List PLLFormula} :
    γ ∈ choicesC [α] βs ↔ ∃ β ∈ βs, γ = .ifThen α β := by
  simp only [choicesC, List.mem_map]
  exact ⟨fun ⟨β, h, e⟩ => ⟨β, h, e.symm⟩, fun ⟨β, h, e⟩ => ⟨β, h, e.symm⟩⟩

theorem mem_choicesC_cons {α α' γ : PLLFormula} {αs βs : List PLLFormula} :
    γ ∈ choicesC (α :: α' :: αs) βs ↔
      ∃ β ∈ βs, ∃ γ' ∈ choicesC (α' :: αs) βs, γ = .and (.ifThen α β) γ' := by
  simp only [choicesC, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨β, hβ, γ', hγ', rfl⟩; exact ⟨β, hβ, γ', hγ', rfl⟩
  · rintro ⟨β, hβ, γ', hγ', rfl⟩; exact ⟨β, hβ, γ', hγ', rfl⟩

theorem choicesC_prop {P : PLLFormula → Prop}
    (hbot : P (.ifThen .falsePLL .falsePLL))
    (himp : ∀ α β, P α → P β → P (.ifThen α β))
    (hand : ∀ φ ψ, P φ → P ψ → P (.and φ ψ)) {βs : List PLLFormula}
    (hβ : ∀ β ∈ βs, P β) : ∀ αs : List PLLFormula, (∀ α ∈ αs, P α) →
      ∀ γ ∈ choicesC αs βs, P γ
  | [], _, γ, h => by rw [show γ = _ from List.mem_singleton.1 h]; exact hbot
  | [α], hα, γ, h => by
      obtain ⟨β, hβ', rfl⟩ := mem_choicesC_one.1 h
      exact himp _ _ (hα α (List.mem_singleton_self _)) (hβ β hβ')
  | α :: α' :: αs, hα, γ, h => by
      obtain ⟨β, hβ', γ', hγ', rfl⟩ := mem_choicesC_cons.1 h
      exact hand _ _ (himp _ _ (hα α (List.mem_cons_self ..)) (hβ β hβ'))
        (choicesC_prop hbot himp hand hβ (α' :: αs)
          (fun a h => hα a (List.mem_cons_of_mem _ h)) γ' hγ')

/-- The members of the normal form have no `∨`. -/
theorem dnf_orFree : ∀ φ : PLLFormula, ∀ α ∈ dnf φ, OrFree α
  | .prop _, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .falsePLL, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .or φ ψ, α, h => (List.mem_append.1 h).elim (dnf_orFree φ α) (dnf_orFree ψ α)
  | .and φ ψ, γ, h => by
      unfold dnf at h
      split at h
      · rename_i hb
        rw [List.mem_singleton.1 h]
        simp only [Bool.and_eq_true, orFreeB_iff] at hb
        exact hb
      · obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 h
        exact ⟨dnf_orFree φ α hα, dnf_orFree ψ β hβ⟩
  | .ifThen φ ψ, γ, h => by
      unfold dnf at h
      split at h
      · rename_i hb
        rw [List.mem_singleton.1 h]
        simp only [Bool.and_eq_true, orFreeB_iff] at hb
        exact hb
      · exact choicesC_prop (P := OrFree) ⟨trivial, trivial⟩ (fun _ _ a b => ⟨a, b⟩)
          (fun _ _ a b => ⟨a, b⟩) (dnf_orFree ψ) _ (dnf_orFree φ) γ h
  | .somehow φ, γ, h => by
      unfold dnf at h
      split at h
      · rename_i hb
        rw [List.mem_singleton.1 h]
        exact (orFreeB_iff φ).1 hb
      · obtain ⟨α, hα, rfl⟩ := List.mem_map.1 h
        exact dnf_orFree φ α hα

theorem dnf_isIPL : ∀ φ : PLLFormula, isIPL φ → ∀ α ∈ dnf φ, isIPL α
  | .prop _, _, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .falsePLL, _, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .or φ ψ, hi, α, h => (List.mem_append.1 h).elim (dnf_isIPL φ hi.1 α) (dnf_isIPL ψ hi.2 α)
  | .and φ ψ, hi, γ, h => by
      unfold dnf at h
      split at h
      · rw [List.mem_singleton.1 h]; exact hi
      · obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 h
        exact ⟨dnf_isIPL φ hi.1 α hα, dnf_isIPL ψ hi.2 β hβ⟩
  | .ifThen φ ψ, hi, γ, h => by
      unfold dnf at h
      split at h
      · rw [List.mem_singleton.1 h]; exact hi
      · exact choicesC_prop (P := isIPL) ⟨trivial, trivial⟩ (fun _ _ a b => ⟨a, b⟩)
          (fun _ _ a b => ⟨a, b⟩) (dnf_isIPL ψ hi.2) _ (dnf_isIPL φ hi.1) γ h
  | .somehow _, hi, _, _ => hi.elim

theorem dnf_flat {φ : PLLFormula} (hφ : isIPL φ) {α : PLLFormula} (hα : α ∈ dnf φ) : Flat α :=
  ⟨dnf_orFree φ α hα, dnf_isIPL φ hφ α hα⟩

theorem choicesC_ne {βs : List PLLFormula} (hβ : βs ≠ []) :
    ∀ αs : List PLLFormula, choicesC αs βs ≠ []
  | [] => List.cons_ne_nil _ _
  | [α] => by
      obtain ⟨β, hβ'⟩ := List.exists_mem_of_ne_nil _ hβ
      exact List.ne_nil_of_mem (mem_choicesC_one.2 ⟨β, hβ', rfl⟩)
  | α :: α' :: αs => by
      obtain ⟨β, hβ'⟩ := List.exists_mem_of_ne_nil _ hβ
      obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil _ (choicesC_ne hβ (α' :: αs))
      exact List.ne_nil_of_mem (mem_choicesC_cons.2 ⟨β, hβ', γ, hγ, rfl⟩)

theorem dnf_ne : ∀ φ : PLLFormula, dnf φ ≠ []
  | .prop _ => List.cons_ne_nil _ _
  | .falsePLL => List.cons_ne_nil _ _
  | .and φ ψ => by
      unfold dnf
      split
      · exact List.cons_ne_nil _ _
      · obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (dnf_ne φ)
        obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (dnf_ne ψ)
        exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)
  | .or φ ψ => by
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (dnf_ne φ)
      exact List.ne_nil_of_mem (List.mem_append_left _ hα)
  | .ifThen φ ψ => by
      unfold dnf
      split
      · exact List.cons_ne_nil _ _
      · exact choicesC_ne (dnf_ne ψ) (dnf φ)
  | .somehow φ => by
      unfold dnf
      split
      · exact List.cons_ne_nil _ _
      · obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (dnf_ne φ)
        exact List.ne_nil_of_mem (List.mem_map.2 ⟨α, hα, rfl⟩)

/-- Choosing a disjunct for every `α`: the elimination rule for `choicesC`. -/
theorem choicesC_elim {βs : List PLLFormula} (hβ : ∀ β ∈ βs, isIPL β) (hne : βs ≠ [])
    {χ : PLLFormula} :
    ∀ (αs : List PLLFormula) {Γ : Set PLLFormula}, (∀ α ∈ αs, Flat α) →
      (∀ α ∈ αs, ID IAx Γ (.ifThen α (bigOr βs))) →
      (∀ γ ∈ choicesC αs βs, ID IAx (insert γ Γ) χ) → ID IAx Γ χ
  | [], _, _, _, h => .cut (.ded .self) (h _ (List.mem_singleton.2 rfl))
  | [α], _, hα, hΓ, h =>
      ID.split_bigOr (hα α (List.mem_singleton_self _)) hβ hne
        (hΓ α (List.mem_singleton_self _))
        fun β hβ' => h _ (mem_choicesC_one.2 ⟨β, hβ', rfl⟩)
  | α :: α' :: αs, Γ, hα, hΓ, h => by
      refine ID.split_bigOr (hα α (List.mem_cons_self ..)) hβ hne (hΓ α (List.mem_cons_self ..))
        fun β hβ' => ?_
      refine choicesC_elim hβ hne (α' :: αs) (fun a h => hα a (List.mem_cons_of_mem _ h))
        (fun a h => (hΓ a (List.mem_cons_of_mem _ h)).wk) fun γ hγ => ?_
      refine .cut (A := .and (.ifThen α β) γ) (.and_intro ID.self.wk .self) ?_
      exact (h _ (mem_choicesC_cons.2 ⟨β, hβ', γ, hγ, rfl⟩)).mono
        (insert_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))

theorem choicesC_apply {βs : List PLLFormula} :
    ∀ (αs : List PLLFormula), ∀ γ ∈ choicesC αs βs,
      ∀ α ∈ αs, ∃ β ∈ βs, ∀ Γ, ID IAx Γ γ → ID IAx Γ (.ifThen α β)
  | [], _, _, _, hα => (List.not_mem_nil hα).elim
  | [α'], γ, h, α, hα => by
      obtain ⟨β, hβ, rfl⟩ := mem_choicesC_one.1 h
      rw [List.mem_singleton.1 hα]
      exact ⟨β, hβ, fun _ h => h⟩
  | α' :: α'' :: αs, γ, h, α, hα => by
      obtain ⟨β, hβ, γ', hγ', rfl⟩ := mem_choicesC_cons.1 h
      rcases List.mem_cons.1 hα with rfl | hα
      · exact ⟨β, hβ, fun _ h => h.and_left⟩
      · obtain ⟨β', hβ', h'⟩ := choicesC_apply (α'' :: αs) γ' hγ' α hα
        exact ⟨β', hβ', fun Γ h => h' Γ h.and_right⟩

/-- A formula and the disjunction of the one-member list of itself. -/
theorem single_equiv (φ : PLLFormula) (Γ : Set PLLFormula) :
    (ID IAx Γ φ → ID IAx Γ (bigOr [φ])) ∧ ∀ α ∈ [φ], ID IAx Γ α → ID IAx Γ φ :=
  ⟨fun h => h.or_left, fun _ hα h => List.mem_singleton.1 hα ▸ h⟩

/-- **The normal form `dnf` in the fragment.**  A `◯`-free `φ` and the
disjunction of `dnf φ` derive each other in IPC with `IAx`. -/
theorem dnf_equiv (φ : PLLFormula) : isIPL φ → ∀ Γ : Set PLLFormula,
    (ID IAx Γ φ → ID IAx Γ (bigOr (dnf φ))) ∧ ∀ α ∈ dnf φ, ID IAx Γ α → ID IAx Γ φ := by
  induction φ with
  | prop p => exact fun _ Γ => single_equiv _ Γ
  | falsePLL => exact fun _ Γ => single_equiv _ Γ
  | and φ ψ ihφ ihψ =>
      intro hi Γ
      unfold dnf
      split
      · exact single_equiv _ Γ
      have ihφ := ihφ hi.1
      have ihψ := ihψ hi.2
      constructor
      · intro h
        refine ((ihφ Γ).1 h.and_left).bigOr_elim fun α hα => ?_
        refine ((ihψ _).1 h.and_right.wk).bigOr_elim fun β hβ => ?_
        exact .bigOr_intro (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)
          (.and_intro ID.self.wk .self)
      · intro γ hγ h
        obtain ⟨α, hα, hγ⟩ := List.mem_flatMap.1 hγ
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
        exact .and_intro ((ihφ Γ).2 α hα h.and_left) ((ihψ Γ).2 β hβ h.and_right)
  | or φ ψ ihφ ihψ =>
      intro hi Γ
      have ihφ := ihφ hi.1
      have ihψ := ihψ hi.2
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
      intro hi Γ
      unfold dnf
      split
      · exact single_equiv _ Γ
      have ihφ := ihφ hi.1
      have ihψ := ihψ hi.2
      constructor
      · intro h
        refine choicesC_elim (dnf_isIPL ψ hi.2) (dnf_ne ψ) (dnf φ)
          (fun α hα => dnf_flat hi.1 hα)
          (fun α hα => .ded ((ihψ _).1 (h.wk.mp ((ihφ _).2 α hα .self)))) fun γ hγ => ?_
        exact .bigOr_intro hγ .self
      · intro γ hγ h
        refine .ded (((ihφ _).1 .self).bigOr_elim fun α hα => ?_)
        obtain ⟨β, hβ, h'⟩ := choicesC_apply _ γ hγ α hα
        exact (ihψ _).2 β hβ ((h' _ h.wk.wk).mp .self)
  | somehow φ _ => exact fun hi => hi.elim

/-! ## 3. Soundness -/

/-- **Soundness**, for every comparison set. -/
theorem sound {K : List PLLFormula} :
    ∀ {Γ : List PLLFormula} {C : PLLFormula}, Der K Γ C → ID IAx {x | x ∈ Γ} C
  | _, _, .ax h => ID.hyp h
  | _, _, .botL h => ID.exfalso (ID.hyp h)
  | _, _, .andL h d => by
      have d' := sound d
      rw [set_cons, set_cons] at d'
      exact ID.cut (ID.and_right (ID.hyp h)) (ID.cut (ID.and_left (ID.hyp h)).wk d')
  | _, _, .andR d₁ d₂ => ID.and_intro (sound d₁) (sound d₂)
  | _, _, .orL h d₁ d₂ => by
      have d₁' := sound d₁
      have d₂' := sound d₂
      rw [set_cons] at d₁' d₂'
      exact ID.or_elim (ID.hyp h) d₁' d₂'
  | _, _, .orR₁ d => ID.or_left (sound d)
  | _, _, .orR₂ d => ID.or_right (sound d)
  | _, _, .impR d => by
      have d' := sound d
      rw [set_cons] at d'
      exact ID.ded d'
  | _, _, .impL h d₁ d₂ => by
      have d₂' := sound d₂
      rw [set_cons] at d₂'
      exact ID.cut ((ID.hyp h).mp (sound d₁)) d₂'
  | _, _, .split (γ := γ) h _ hγ' d => by
      refine ((dnf_equiv γ hγ' _).1 (ID.hyp h)).bigOr_elim fun α hα => ?_
      have d' := sound (d α hα)
      rw [set_cons] at d'
      exact d'
  | _, _, .lin _ _ hα' hβ' hC d₁ d₂ => by
      have d₁' := sound d₁
      have d₂' := sound d₂
      rw [set_cons] at d₁' d₂'
      exact ((ID.ax (IAx.linear hα' hβ' hC)).mp (ID.ded d₁')).mp (ID.ded d₂')

/-- **C1.** -/
theorem c1 : C1 := fun _ _ ⟨d⟩ => sound d

end PLLND.PST.CutFree

#axioms_within_file [propext, Quot.sound]
