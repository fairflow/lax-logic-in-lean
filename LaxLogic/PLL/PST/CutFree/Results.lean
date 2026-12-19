import LaxLogic.PLL.PST.CutFree.Complete

/-!
# PST stage 5, task 1: cut admissibility (C3) and analyticity (C4)

`c1` (`Sound.lean`) and `c2` (`Complete.lean`) are imported here and used by
`c3`; `c4` does not use them.

* **C3** follows from soundness, the cut rule of `IpcD IAx`, and
  completeness: the comparison set of the conclusion is computed from the
  conclusion, so the two premises may use other comparison sets.
* **C4**: every sequent of a derivation of `Γ ⇒ C` with comparison set
  `linSet Γ C` lies in `cl Γ C`, since `cl` is closed under subformulas,
  under the normal form of its members with `∨`, and contains the comparisons
  `α ↠ β` of members of `linSet Γ C`.
-/

open PLLFormula

namespace PLLND.PST.CutFree
open PLLND.Circuits PLLND.PST.Fragment

/-! ## 1. Cut -/

/-- **C3.** -/
theorem c3 : C3 := by
  intro Γ A C hΓ _ hC ⟨d₁⟩ ⟨d₂⟩
  have h₂ := sound d₂
  rw [set_cons] at h₂
  exact c2 Γ C hΓ hC (ID.cut (sound d₁) h₂)

/-! ## 2. The closure -/

section Closure
variable {Γ₀ : List PLLFormula} {C₀ : PLLFormula} {φ ψ α β : PLLFormula}

theorem mem_cl_of_cl₀ (h : φ ∈ cl₀ Γ₀ C₀) : φ ∈ cl Γ₀ C₀ := List.mem_append_left _ h

theorem mem_cl_lin (hα : α ∈ linSet Γ₀ C₀) (hβ : β ∈ linSet Γ₀ C₀) :
    PLLFormula.ifThen α β ∈ cl Γ₀ C₀ :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)

theorem linSet_cl₀ (h : φ ∈ linSet Γ₀ C₀) : φ ∈ cl₀ Γ₀ C₀ := (List.mem_filter.1 h).1

theorem linSet_flat (h : φ ∈ linSet Γ₀ C₀) : Flat φ := (flatB_iff φ).1 (List.mem_filter.1 h).2

theorem mem_cl_cases (h : φ ∈ cl Γ₀ C₀) : φ ∈ cl₀ Γ₀ C₀ ∨
    ∃ a ∈ linSet Γ₀ C₀, ∃ b ∈ linSet Γ₀ C₀, φ = .ifThen a b := by
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact .inr ⟨a, ha, b, hb, rfl⟩

theorem mem_cl_sub (h : φ ∈ cl Γ₀ C₀) (h' : ψ ∈ sub φ) : ψ ∈ cl Γ₀ C₀ := by
  rcases mem_cl_cases h with h | ⟨a, ha, b, hb, rfl⟩
  · exact mem_cl_of_cl₀ (mem_cl₀_sub h h')
  · simp only [sub, List.mem_cons, List.mem_append] at h'
    rcases h' with rfl | h' | h'
    · exact mem_cl_lin ha hb
    · exact mem_cl_of_cl₀ (mem_cl₀_sub (linSet_cl₀ ha) h')
    · exact mem_cl_of_cl₀ (mem_cl₀_sub (linSet_cl₀ hb) h')

theorem mem_cl_dnf (h : φ ∈ cl Γ₀ C₀) (hφ : ¬ OrFree φ) (hα : α ∈ dnf φ) : α ∈ cl Γ₀ C₀ := by
  rcases mem_cl_cases h with h | ⟨a, ha, b, hb, rfl⟩
  · exact mem_cl_of_cl₀ (mem_cl₀_dnf h hφ hα)
  · exact (hφ ⟨(linSet_flat ha).1, (linSet_flat hb).1⟩).elim

theorem cons_cl {a : PLLFormula} {Γ : List PLLFormula} (ha : a ∈ cl Γ₀ C₀)
    (hΓ : ∀ x ∈ Γ, x ∈ cl Γ₀ C₀) : ∀ x ∈ a :: Γ, x ∈ cl Γ₀ C₀ := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ha
  · exact hΓ x hx

end Closure

/-! ## 3. Analyticity -/

/-- Every sequent of a derivation with comparison set `linSet Γ₀ C₀`, whose
end sequent lies in `cl Γ₀ C₀`, lies in `cl Γ₀ C₀`. -/
theorem within_cl {Γ₀ : List PLLFormula} {C₀ : PLLFormula} :
    ∀ {Γ : List PLLFormula} {C : PLLFormula} (d : Der (linSet Γ₀ C₀) Γ C),
      (∀ x ∈ Γ, x ∈ cl Γ₀ C₀) → C ∈ cl Γ₀ C₀ → d.Within (· ∈ cl Γ₀ C₀)
  | _, _, .ax _, hΓ, hC => ⟨hΓ, hC⟩
  | _, _, .botL _, hΓ, hC => by rw [Der.Within.eq_2]; exact ⟨hΓ, hC⟩
  | _, _, .andL (A := A) (B := B) h d, hΓ, hC => by
      have hab := hΓ _ h
      rw [Der.Within.eq_3]
      exact ⟨⟨hΓ, hC⟩, within_cl d (cons_cl (mem_cl_sub hab (mem_sub_left (a := A) (b := B)).2.2.1)
        (cons_cl (mem_cl_sub hab (mem_sub_left (a := A) (b := B)).2.2.2.1) hΓ)) hC⟩
  | _, _, .andR (A := A) (B := B) d₁ d₂, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_cl d₁ hΓ (mem_cl_sub hC (mem_sub_left (a := A) (b := B)).2.2.1),
        within_cl d₂ hΓ (mem_cl_sub hC (mem_sub_left (a := A) (b := B)).2.2.2.1)⟩
  | _, _, .orL (A := A) (B := B) h d₁ d₂, hΓ, hC => by
      have hab := hΓ _ h
      rw [Der.Within.eq_5]
      exact ⟨⟨hΓ, hC⟩,
        within_cl d₁ (cons_cl (mem_cl_sub hab (mem_sub_left (a := A) (b := B)).2.2.2.2.1) hΓ) hC,
        within_cl d₂ (cons_cl (mem_cl_sub hab (mem_sub_left (a := A) (b := B)).2.2.2.2.2) hΓ) hC⟩
  | _, _, .orR₁ (A := A) (B := B) d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_cl d hΓ (mem_cl_sub hC (mem_sub_left (a := A) (b := B)).2.2.2.2.1)⟩
  | _, _, .orR₂ (A := A) (B := B) d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_cl d hΓ (mem_cl_sub hC (mem_sub_left (a := A) (b := B)).2.2.2.2.2)⟩
  | _, _, .impR (A := A) (B := B) d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_cl d (cons_cl (mem_cl_sub hC (mem_sub_left (a := A) (b := B)).1) hΓ)
        (mem_cl_sub hC (mem_sub_left (a := A) (b := B)).2.1)⟩
  | _, _, .impL (A := A) (B := B) h d₁ d₂, hΓ, hC => by
      have hab := hΓ _ h
      rw [Der.Within.eq_9]
      exact ⟨⟨hΓ, hC⟩, within_cl d₁ hΓ (mem_cl_sub hab (mem_sub_left (a := A) (b := B)).1),
        within_cl d₂ (cons_cl (mem_cl_sub hab (mem_sub_left (a := A) (b := B)).2.1) hΓ) hC⟩
  | _, _, .split h hγ _ d, hΓ, hC => by
      rw [Der.Within.eq_10]
      exact ⟨⟨hΓ, hC⟩, fun α hα => within_cl (d α hα) (cons_cl (mem_cl_dnf (hΓ _ h) hγ hα) hΓ) hC⟩
  | _, _, .lin hα hβ _ _ _ d₁ d₂, hΓ, hC => by
      rw [Der.Within.eq_11]
      exact ⟨⟨hΓ, hC⟩, within_cl d₁ (cons_cl (mem_cl_lin hα hβ) hΓ) hC,
        within_cl d₂ (cons_cl (mem_cl_lin hβ hα) hΓ) hC⟩

/-- **C4.** -/
theorem c4 : C4 := fun _ _ d => within_cl d
  (fun _ hx => mem_cl_of_cl₀ (mem_cl₀_root (List.mem_cons_of_mem _ hx)))
  (mem_cl_of_cl₀ (mem_cl₀_root (List.mem_cons_self ..)))

end PLLND.PST.CutFree

#axioms_within_file [propext, Classical.choice, Quot.sound]
