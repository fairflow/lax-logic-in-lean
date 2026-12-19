import LaxLogic.PLL.PST.CutFreeO.Complete

/-!
# PST stage 5, task 2: cut (D3) and analyticity (D4)

* **D3** follows from soundness (`soundC`), the cut rule of St and
  completeness; with completeness proved only for the goals with no strictly
  positive `◯` (`d2_noPosO`), so is cut (`d3_noPosO`); from the obligation
  `OLeaf` it holds outright (`d3_of_oleaf`).
* **D4**: every sequent of a derivation of `Γ ⇒ C` with the sets
  `compSet Γ C`, `boundSet Γ C` lies in `clO Γ C` (`d4`), since `clO` is closed
  under subformulas (`mem_clO_sub`), under the normal form of its members with
  `∨` (`mem_clO_dnf`), and holds the formulas that *Lin*, *Delay*, *Bounded*
  and *NoFail* introduce.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits PLLND.PST.Fragment
open PLLND.PST.CutFree (dnf sub cl₀ orFreeB orFreeB_iff dnf_orFree set_cons
  mem_sub_self sub_trans sub_orFree sub_flat mem_cl₀_sub mem_cl₀_dnf mem_cl₀_root mem_sub_left)

/-! ## 1. Cut -/

/-- **D3 for the conclusions with no strictly positive `◯`.** -/
theorem d3_noPosO {Γ : List PLLFormula} {A C : PLLFormula} (hC : ¬ PosO C)
    (h₁ : H Γ A) (h₂ : H (A :: Γ) C) : H Γ C := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have e₂ := soundC d₂
  rw [set_cons] at e₂
  exact d2_noPosO hC ((Wait.sixSchemas _ _).2 (CirD.cut (soundC d₁) e₂))

/-- **D3 from the obligation `OLeaf`.** -/
theorem d3_of_oleaf (hO : OLeaf) : D3 := by
  intro Γ A C ⟨d₁⟩ ⟨d₂⟩
  have e₂ := soundC d₂
  rw [set_cons] at e₂
  exact d2_of_oleaf hO Γ C ((Wait.sixSchemas _ _).2 (CirD.cut (soundC d₁) e₂))

/-! ## 2. The closure -/

section Closure
variable {Γ₀ : List PLLFormula} {C₀ : PLLFormula} {φ ψ α β c : PLLFormula}

theorem clO_of_cl₀ (h : φ ∈ cl₀ Γ₀ C₀) : φ ∈ clO Γ₀ C₀ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

theorem clO_nf : PLLFormula.somehow .falsePLL ∈ clO Γ₀ C₀ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_self ..))))

theorem clO_bot : PLLFormula.falsePLL ∈ clO Γ₀ C₀ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))

theorem clO_of_comp (h : φ ∈ compSet Γ₀ C₀) : φ ∈ clO Γ₀ C₀ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem clO_pair (hα : α ∈ compSet Γ₀ C₀) (hβ : β ∈ compSet Γ₀ C₀) :
    PLLFormula.ifThen α β ∈ clO Γ₀ C₀ ∧ PLLFormula.somehow α ∈ clO Γ₀ C₀ ∧
      PLLFormula.ifThen (.somehow α) (.somehow β) ∈ clO Γ₀ C₀ ∧
      PLLFormula.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α) ∈ clO Γ₀ C₀ := by
  have h : ∀ x ∈ [PLLFormula.ifThen α β, .somehow α, .ifThen (.somehow α) (.somehow β),
      .ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)], x ∈ clO Γ₀ C₀ :=
    fun x hx => List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨α, hα, List.mem_flatMap.2 ⟨β, hβ, hx⟩⟩))
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

theorem clO_bound (hc : c ∈ boundSet Γ₀ C₀) :
    std c ∈ clO Γ₀ C₀ ∧ notPLL (notPLL c) ∈ clO Γ₀ C₀ ∧ notPLL c ∈ clO Γ₀ C₀ ∧
      PLLFormula.somehow c ∈ clO Γ₀ C₀ := by
  have h : ∀ x ∈ [std c, notPLL (notPLL c), notPLL c, .somehow c], x ∈ clO Γ₀ C₀ :=
    fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hx⟩)
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

/-- The members of `clO`, case by case. -/
theorem clO_ind {P : PLLFormula → Prop} (h₀ : ∀ φ ∈ cl₀ Γ₀ C₀, P φ)
    (h₁ : P (.somehow .falsePLL)) (h₂ : P .falsePLL) (h₃ : ∀ φ ∈ compSet Γ₀ C₀, P φ)
    (h₄ : ∀ α ∈ compSet Γ₀ C₀, ∀ β ∈ compSet Γ₀ C₀, P (.ifThen α β) ∧ P (.somehow α) ∧
      P (.ifThen (.somehow α) (.somehow β)) ∧
      P (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)))
    (h₅ : ∀ c ∈ boundSet Γ₀ C₀, P (std c) ∧ P (notPLL (notPLL c)) ∧ P (notPLL c) ∧
      P (.somehow c)) :
    ∀ φ ∈ clO Γ₀ C₀, P φ := by
  intro φ h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact h₀ φ h
        · rcases List.mem_cons.1 h with rfl | h
          · exact h₁
          · rw [List.mem_singleton.1 h]; exact h₂
      · exact h₃ φ h
    · obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
      obtain ⟨β, hβ, h⟩ := List.mem_flatMap.1 h
      have := h₄ α hα β hβ
      rcases List.mem_cons.1 h with rfl | h
      · exact this.1
      rcases List.mem_cons.1 h with rfl | h
      · exact this.2.1
      rcases List.mem_cons.1 h with rfl | h
      · exact this.2.2.1
      rw [List.mem_singleton.1 h]; exact this.2.2.2
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
    have := h₅ c hc
    rcases List.mem_cons.1 h with rfl | h
    · exact this.1
    rcases List.mem_cons.1 h with rfl | h
    · exact this.2.1
    rcases List.mem_cons.1 h with rfl | h
    · exact this.2.2.1
    rw [List.mem_singleton.1 h]; exact this.2.2.2

theorem compSet_cases (h : φ ∈ compSet Γ₀ C₀) :
    ∃ x, OrFree x ∧ (x ∈ cl₀ Γ₀ C₀ ∨ ∃ a, .prop a ∈ cl₀ Γ₀ C₀ ∧ x = notPLL (.prop a)) ∧
      φ ∈ sub (nn x) := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 hx with hx | hx
  · exact ⟨x, (orFreeB_iff x).1 (List.mem_filter.1 hx).2, .inl (List.mem_filter.1 hx).1, h⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hy, hy'⟩ := List.mem_filter.1 hy
    cases y with
    | prop a =>
        have hx : OrFree (notPLL (.prop a)) := ⟨trivial, trivial⟩
        exact ⟨notPLL (.prop a), hx, .inr ⟨a, hy, rfl⟩, h⟩
    | falsePLL => cases hy'
    | and _ _ => cases hy'
    | or _ _ => cases hy'
    | ifThen _ _ => cases hy'
    | somehow _ => cases hy'

theorem compSet_flat (h : φ ∈ compSet Γ₀ C₀) : Flat φ := by
  obtain ⟨x, hx, -, h⟩ := compSet_cases h
  exact sub_flat (flat_nn hx) h

theorem compSet_sub (h : φ ∈ compSet Γ₀ C₀) (h' : ψ ∈ sub φ) : ψ ∈ compSet Γ₀ C₀ := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨x, hx, sub_trans h h'⟩

theorem boundSet_cases (h : c ∈ boundSet Γ₀ C₀) :
    (PLLFormula.somehow c ∈ cl₀ Γ₀ C₀ ∧ OrFree c) ∨ c ∈ compSet Γ₀ C₀ := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 h
    obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
    cases x with
    | somehow y =>
        cases e
        exact .inl ⟨hx, (orFreeB_iff (.somehow c)).1 hx'⟩
    | prop _ => cases e
    | falsePLL => cases e
    | and _ _ => cases e
    | or _ _ => cases e
    | ifThen _ _ => cases e
  · exact .inr h

theorem boundSet_orFree (h : c ∈ boundSet Γ₀ C₀) : OrFree c := by
  rcases boundSet_cases h with ⟨_, h⟩ | h
  · exact h
  · exact (compSet_flat h).1

/-- `φ` and its subformulas are in `clO`. -/
def Good (Γ₀ : List PLLFormula) (C₀ φ : PLLFormula) : Prop := ∀ ψ ∈ sub φ, ψ ∈ clO Γ₀ C₀

theorem good_imp (h : PLLFormula.ifThen φ ψ ∈ clO Γ₀ C₀) (h₁ : Good Γ₀ C₀ φ)
    (h₂ : Good Γ₀ C₀ ψ) : Good Γ₀ C₀ (.ifThen φ ψ) := fun χ hχ => by
  rcases List.mem_cons.1 hχ with rfl | hχ
  · exact h
  rcases List.mem_append.1 hχ with hχ | hχ
  · exact h₁ χ hχ
  · exact h₂ χ hχ

theorem good_lax (h : PLLFormula.somehow φ ∈ clO Γ₀ C₀) (h₁ : Good Γ₀ C₀ φ) :
    Good Γ₀ C₀ (.somehow φ) := fun χ hχ => by
  rcases List.mem_cons.1 hχ with rfl | hχ
  · exact h
  · exact h₁ χ hχ

theorem good_bot : Good Γ₀ C₀ .falsePLL := fun χ hχ => by
  rw [List.mem_singleton.1 hχ]; exact clO_bot

theorem good_cl₀ (h : φ ∈ cl₀ Γ₀ C₀) : Good Γ₀ C₀ φ := fun _ hχ => clO_of_cl₀ (mem_cl₀_sub h hχ)

theorem good_comp (h : φ ∈ compSet Γ₀ C₀) : Good Γ₀ C₀ φ := fun _ hχ =>
  clO_of_comp (compSet_sub h hχ)

theorem good_body (h : c ∈ boundSet Γ₀ C₀) : Good Γ₀ C₀ c := by
  rcases boundSet_cases h with ⟨h, _⟩ | h
  · exact good_cl₀ (mem_cl₀_sub h (List.mem_cons_of_mem _ (mem_sub_self c)))
  · exact good_comp h

/-- **`clO` is closed under subformulas.** -/
theorem mem_clO_sub (h : φ ∈ clO Γ₀ C₀) (h' : ψ ∈ sub φ) : ψ ∈ clO Γ₀ C₀ := by
  refine clO_ind (P := Good Γ₀ C₀) (fun _ h => good_cl₀ h) ?_ good_bot (fun _ h => good_comp h)
    ?_ ?_ φ h ψ h'
  · exact good_lax clO_nf good_bot
  · intro α hα β hβ
    have hp := clO_pair hα hβ
    have hp' := clO_pair hβ hα
    have gα := good_lax hp.2.1 (good_comp hα)
    have gβ := good_lax hp'.2.1 (good_comp hβ)
    have gab := good_imp hp.2.2.1 gα gβ
    exact ⟨good_imp hp.1 (good_comp hα) (good_comp hβ), gα, gab, good_imp hp.2.2.2 gab gα⟩
  · intro c hc
    have hb := clO_bound hc
    have g₁ := good_imp hb.2.2.1 (good_body hc) good_bot
    have g₂ := good_imp hb.2.1 g₁ good_bot
    have g₃ := good_lax hb.2.2.2 (good_body hc)
    exact ⟨good_imp hb.1 g₂ g₃, g₂, g₁, g₃⟩

/-- **The members of `clO` with `∨` are in `cl₀`.** -/
theorem clO_or (h : φ ∈ clO Γ₀ C₀) (hφ : ¬ OrFree φ) : φ ∈ cl₀ Γ₀ C₀ := by
  refine clO_ind (P := fun φ => ¬ OrFree φ → φ ∈ cl₀ Γ₀ C₀) (fun _ h _ => h)
    (fun h => (h trivial).elim) (fun h => (h trivial).elim)
    (fun _ h h' => (h' (compSet_flat h).1).elim) ?_ ?_ φ h hφ
  · intro α hα β hβ
    have fα := (compSet_flat hα).1
    have fβ := (compSet_flat hβ).1
    exact ⟨fun h => (h ⟨fα, fβ⟩).elim, fun h => (h fα).elim,
      fun h => (h ⟨fα, fβ⟩).elim, fun h => (h ⟨⟨fα, fβ⟩, fα⟩).elim⟩
  · intro c hc
    have fc := boundSet_orFree hc
    exact ⟨fun h => (h ⟨⟨⟨fc, trivial⟩, trivial⟩, fc⟩).elim,
      fun h => (h ⟨⟨fc, trivial⟩, trivial⟩).elim, fun h => (h ⟨fc, trivial⟩).elim,
      fun h => (h fc).elim⟩

theorem mem_clO_dnf (h : φ ∈ clO Γ₀ C₀) (hφ : ¬ OrFree φ) (hα : α ∈ dnf φ) :
    α ∈ clO Γ₀ C₀ :=
  clO_of_cl₀ (mem_cl₀_dnf (clO_or h hφ) hφ hα)

theorem cons_clO {a : PLLFormula} {Γ : List PLLFormula} (ha : a ∈ clO Γ₀ C₀)
    (hΓ : ∀ x ∈ Γ, x ∈ clO Γ₀ C₀) : ∀ x ∈ a :: Γ, x ∈ clO Γ₀ C₀ := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ha
  · exact hΓ x hx

end Closure

/-! ## 3. Analyticity -/

theorem mem_sub_lax {A : PLLFormula} : A ∈ sub (.somehow A) :=
  List.mem_cons_of_mem _ (mem_sub_self A)

/-- Every sequent of a derivation with the sets of `Γ₀ ⇒ C₀`, whose end
sequent lies in `clO Γ₀ C₀`, lies in `clO Γ₀ C₀`. -/
theorem within_clO {Γ₀ : List PLLFormula} {C₀ : PLLFormula} :
    ∀ {Γ : List PLLFormula} {C : PLLFormula} (d : Der (compSet Γ₀ C₀) (boundSet Γ₀ C₀) Γ C),
      (∀ x ∈ Γ, x ∈ clO Γ₀ C₀) → C ∈ clO Γ₀ C₀ → d.Within (· ∈ clO Γ₀ C₀)
  | _, _, .ax _, hΓ, hC => ⟨hΓ, hC⟩
  | _, _, .botL _, hΓ, hC => by rw [Der.Within.eq_2]; exact ⟨hΓ, hC⟩
  | _, _, .andL (A := A) (B := B) h d, hΓ, hC => by
      have hab := hΓ _ h
      rw [Der.Within.eq_3]
      exact ⟨⟨hΓ, hC⟩, within_clO d
        (cons_clO (mem_clO_sub hab (mem_sub_left (a := A) (b := B)).2.2.1)
        (cons_clO (mem_clO_sub hab (mem_sub_left (a := A) (b := B)).2.2.2.1) hΓ)) hC⟩
  | _, _, .andR (A := A) (B := B) d₁ d₂, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_clO d₁ hΓ (mem_clO_sub hC (mem_sub_left (a := A) (b := B)).2.2.1),
        within_clO d₂ hΓ (mem_clO_sub hC (mem_sub_left (a := A) (b := B)).2.2.2.1)⟩
  | _, _, .orL (A := A) (B := B) h d₁ d₂, hΓ, hC => by
      have hab := hΓ _ h
      rw [Der.Within.eq_5]
      exact ⟨⟨hΓ, hC⟩,
        within_clO d₁ (cons_clO (mem_clO_sub hab (mem_sub_left (a := A) (b := B)).2.2.2.2.1) hΓ) hC,
        within_clO d₂ (cons_clO (mem_clO_sub hab (mem_sub_left (a := A) (b := B)).2.2.2.2.2) hΓ) hC⟩
  | _, _, .orR₁ (A := A) (B := B) d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_clO d hΓ (mem_clO_sub hC (mem_sub_left (a := A) (b := B)).2.2.2.2.1)⟩
  | _, _, .orR₂ (A := A) (B := B) d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_clO d hΓ (mem_clO_sub hC (mem_sub_left (a := A) (b := B)).2.2.2.2.2)⟩
  | _, _, .impR (A := A) (B := B) d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_clO d (cons_clO (mem_clO_sub hC (mem_sub_left (a := A) (b := B)).1) hΓ)
        (mem_clO_sub hC (mem_sub_left (a := A) (b := B)).2.1)⟩
  | _, _, .impL (A := A) (B := B) h d₁ d₂, hΓ, hC => by
      have hab := hΓ _ h
      rw [Der.Within.eq_9]
      exact ⟨⟨hΓ, hC⟩, within_clO d₁ hΓ (mem_clO_sub hab (mem_sub_left (a := A) (b := B)).1),
        within_clO d₂ (cons_clO (mem_clO_sub hab (mem_sub_left (a := A) (b := B)).2.1) hΓ) hC⟩
  | _, _, .laxR d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_clO d hΓ (mem_clO_sub hC mem_sub_lax)⟩
  | _, _, .laxL h d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_clO d (cons_clO (mem_clO_sub (hΓ _ h) mem_sub_lax) hΓ) hC⟩
  | _, _, .laxDnf hD hα d, hΓ, hC =>
      ⟨⟨hΓ, hC⟩, within_clO d hΓ (mem_clO_dnf hC hD
        (by rw [dnf_somehow hD]; exact List.mem_map.2 ⟨_, hα, rfl⟩))⟩
  | _, _, .split h hγ d, hΓ, hC => by
      rw [Der.Within.eq_13]
      exact ⟨⟨hΓ, hC⟩, fun α hα =>
        within_clO (d α hα) (cons_clO (mem_clO_dnf (hΓ _ h) hγ hα) hΓ) hC⟩
  | _, _, .lin hα hβ _ _ _ d₁ d₂, hΓ, hC => by
      rw [Der.Within.eq_14]
      exact ⟨⟨hΓ, hC⟩, within_clO d₁ (cons_clO (clO_pair hα hβ).1 hΓ) hC,
        within_clO d₂ (cons_clO (clO_pair hβ hα).1 hΓ) hC⟩
  | _, _, .delay hα hβ _ _ _ d₁ d₂, hΓ, hC => by
      rw [Der.Within.eq_15]
      exact ⟨⟨hΓ, hC⟩, within_clO d₁ (cons_clO (clO_pair hα hβ).2.2.1 hΓ) hC,
        within_clO d₂ (cons_clO (clO_pair hα hβ).2.2.2 hΓ) hC⟩
  | _, _, .bounded hc _ _ d, hΓ, hC => by
      rw [Der.Within.eq_16]
      exact ⟨⟨hΓ, hC⟩, within_clO d (cons_clO (clO_bound hc).1 hΓ) hC⟩
  | _, _, .noFail d, hΓ, hC => by
      rw [Der.Within.eq_17]
      exact ⟨⟨hΓ, hC⟩, within_clO d hΓ clO_nf⟩

/-- **D4.** -/
theorem d4 : D4 := fun _ _ d => within_clO d
  (fun _ hx => clO_of_cl₀ (mem_cl₀_root (List.mem_cons_of_mem _ hx)))
  (clO_of_cl₀ (mem_cl₀_root (List.mem_cons_self ..)))

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Classical.choice, Quot.sound]
