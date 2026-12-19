import LaxLogic.PLL.PST.Bounds.Statements

/-!
# PST, stage 5, task 6: the order, extraction and its soundness (B0, B1)

2026-12-19.  Proofs of `LePreorder`, `BoundMono` (B0), `ExtractSound` (B1)
and `BNDSound` (the soundness half of B4), from
`LaxLogic/PLL/PST/Bounds/Statements.lean`.
-/

open PLLFormula

namespace PLLND.PST.Bounds
open PLLND.Circuits

/-! ## Shifts -/

theorem shift_zero {S : Type} (V : Exec S) : shift V 0 = V := rfl

theorem lsolves_later {S : Type} {lit : Reading S} {φ : PLLFormula} {c : LSol φ}
    {V : Exec S} {m n : Nat} (h : LSolves lit φ c (shift V m)) (hmn : m ≤ n) :
    LSolves lit φ c (shift V n) := by
  have h' := lsolves_shift φ c (shift V m) (n - m) h
  rwa [shift_shift, Nat.add_sub_of_le hmn] at h'

/-! ## B0 -/

theorem le_refl : ∀ (φ : PLLFormula) (c : LSol φ), Le φ c c
  | .prop _, _ => trivial
  | .falsePLL, _ => trivial
  | .and φ ψ, c => ⟨le_refl φ c.1, le_refl ψ c.2⟩
  | .or φ _, Sum.inl c => le_refl φ c
  | .or _ ψ, Sum.inr c => le_refl ψ c
  | .ifThen _ ψ, f => fun c => le_refl ψ (f c)
  | .somehow φ, c => ⟨Nat.le_refl _, le_refl φ c.2⟩

theorem le_trans : ∀ (φ : PLLFormula) (c d e : LSol φ), Le φ c d → Le φ d e → Le φ c e
  | .prop _, _, _, _, _, _ => trivial
  | .falsePLL, _, _, _, _, _ => trivial
  | .and φ ψ, _, _, _, h₁, h₂ => ⟨le_trans φ _ _ _ h₁.1 h₂.1, le_trans ψ _ _ _ h₁.2 h₂.2⟩
  | .or φ _, Sum.inl _, Sum.inl _, Sum.inl _, h₁, h₂ => le_trans φ _ _ _ h₁ h₂
  | .or _ ψ, Sum.inr _, Sum.inr _, Sum.inr _, h₁, h₂ => le_trans ψ _ _ _ h₁ h₂
  | .or _ _, Sum.inl _, Sum.inr _, _, h₁, _ => h₁.elim
  | .or _ _, Sum.inr _, Sum.inl _, _, h₁, _ => h₁.elim
  | .or _ _, Sum.inl _, Sum.inl _, Sum.inr _, _, h₂ => h₂.elim
  | .or _ _, Sum.inr _, Sum.inr _, Sum.inl _, _, h₂ => h₂.elim
  | .ifThen _ ψ, _, _, _, h₁, h₂ => fun c => le_trans ψ _ _ _ (h₁ c) (h₂ c)
  | .somehow φ, _, _, _, h₁, h₂ => ⟨Nat.le_trans h₁.1 h₂.1, le_trans φ _ _ _ h₁.2 h₂.2⟩

theorem lePreorder : LePreorder := fun φ c d e => ⟨le_refl φ c, le_trans φ c d e⟩

theorem bound_mono {S : Type} (lit : Reading S) :
    ∀ (φ : PLLFormula) (c d : LSol φ) (V : Exec S),
      Le φ c d → LSolves lit φ c V → LSolves lit φ d V
  | .prop _, _, _, _, _, h => h
  | .falsePLL, _, _, _, _, h => h
  | .and φ ψ, _, _, V, hle, h => ⟨bound_mono lit φ _ _ V hle.1 h.1, bound_mono lit ψ _ _ V hle.2 h.2⟩
  | .or φ _, Sum.inl _, Sum.inl _, V, hle, h => bound_mono lit φ _ _ V hle h
  | .or _ ψ, Sum.inr _, Sum.inr _, V, hle, h => bound_mono lit ψ _ _ V hle h
  | .or _ _, Sum.inl _, Sum.inr _, _, hle, _ => hle.elim
  | .or _ _, Sum.inr _, Sum.inl _, _, hle, _ => hle.elim
  | .ifThen _ ψ, _, _, _, hle, h => fun t x hx => bound_mono lit ψ _ _ _ (hle x) (h t x hx)
  | .somehow φ, c, d, _, hle, h => bound_mono lit φ c.2 d.2 _ hle.2 (lsolves_later h hle.1)

theorem boundMono : BoundMono := fun _ lit => bound_mono lit

/-! ## Hypotheses -/

theorem look_sound {S : Type} {lit : Reading S} :
    ∀ (Γ : List PLLFormula) (φ : PLLFormula) (h : φ ∈ Γ) (e : Env Γ) (V : Exec S),
      Holds lit Γ e V → LSolves lit φ (look Γ φ h e) V
  | [], _, h, _, _, _ => absurd h List.not_mem_nil
  | ψ :: Γ, φ, h, e, V, hH => by
      unfold look
      split
      · next hψ => subst hψ; exact hH.1
      · exact look_sound Γ φ _ e.2 V hH.2

theorem holds_shift {S : Type} {lit : Reading S} :
    ∀ (Γ : List PLLFormula) (e : Env Γ) (V : Exec S) (t : Nat),
      Holds lit Γ e V → Holds lit Γ e (shift V t)
  | [], _, _, _, _ => trivial
  | φ :: Γ, e, V, t, h => ⟨lsolves_shift φ _ V t h.1, holds_shift Γ e.2 V t h.2⟩

/-! ## B1: extraction from `LaxND` -/

theorem extract_sound {S : Type} (lit : Reading S) :
    ∀ {Γ : List PLLFormula} {φ : PLLFormula} (d : LaxND Γ φ) (e : Env Γ) (V : Exec S),
      Holds lit Γ e V → LSolves lit φ (extract d e) V
  | Γ, φ, .iden h, e, V, hH => look_sound Γ φ h e V hH
  | _, _, .falsoElim _ p, e, V, hH => (extract_sound lit p e V hH).elim
  | _, _, .impIntro p, e, V, hH => fun t c hc =>
      extract_sound lit p (c, e) (shift V t) ⟨hc, holds_shift _ e V t hH⟩
  | _, _, .impElim p₁ p₂, e, V, hH =>
      extract_sound lit p₁ e V hH 0 _ (extract_sound lit p₂ e V hH)
  | _, _, .andIntro p₁ p₂, e, V, hH => ⟨extract_sound lit p₁ e V hH, extract_sound lit p₂ e V hH⟩
  | _, _, .andElim1 p, e, V, hH => (extract_sound lit p e V hH).1
  | _, _, .andElim2 p, e, V, hH => (extract_sound lit p e V hH).2
  | _, _, .orIntro1 p, e, V, hH => extract_sound lit p e V hH
  | _, _, .orIntro2 p, e, V, hH => extract_sound lit p e V hH
  | _, _, @LaxND.orElim _ φ ψ _ p₀ p₁ p₂, e, V, hH => by
      have h₀ := extract_sound lit p₀ e V hH
      simp only [extract]
      split
      · next c hc =>
          rw [hc] at h₀
          exact extract_sound lit p₁ (c, e) V ⟨h₀, hH⟩
      · next d hd =>
          rw [hd] at h₀
          exact extract_sound lit p₂ (d, e) V ⟨h₀, hH⟩
  | _, _, .laxIntro p, e, V, hH => extract_sound lit p e V hH
  | _, _, .laxElim p₁ p₂, e, V, hH => by
      have h₁ := extract_sound lit p₁ e V hH
      have h₂ := extract_sound lit p₂ ((extract p₁ e).2, e) _ ⟨h₁, holds_shift _ e V _ hH⟩
      show LSolves lit _ _ (shift V _)
      have h₂ : LSolves lit _ _ (shift (shift V _) _) := h₂
      rwa [shift_shift] at h₂

theorem extractSound : ExtractSound := fun _ lit _ _ d e V hH => extract_sound lit d e V hH

/-! ## B4, soundness: `BND` -/

theorem bext_sound {S : Type} (lit : Reading S) :
    ∀ {Γ : List PLLFormula} {φ : PLLFormula} (d : BND Γ φ) (e : Env Γ) (V : Exec S),
      Holds lit Γ e V → LSolves lit φ (bext d e) V
  | Γ, φ, .iden h, e, V, hH => look_sound Γ φ h e V hH
  | _, _, .falsoElim _ p, e, V, hH => (bext_sound lit p e V hH).elim
  | _, _, .impIntro p, e, V, hH => fun t c hc =>
      bext_sound lit p (c, e) (shift V t) ⟨hc, holds_shift _ e V t hH⟩
  | _, _, .impElim p₁ p₂, e, V, hH => bext_sound lit p₁ e V hH 0 _ (bext_sound lit p₂ e V hH)
  | _, _, .andIntro p₁ p₂, e, V, hH => ⟨bext_sound lit p₁ e V hH, bext_sound lit p₂ e V hH⟩
  | _, _, .andElim1 p, e, V, hH => (bext_sound lit p e V hH).1
  | _, _, .andElim2 p, e, V, hH => (bext_sound lit p e V hH).2
  | _, _, .orIntro1 p, e, V, hH => bext_sound lit p e V hH
  | _, _, .orIntro2 p, e, V, hH => bext_sound lit p e V hH
  | _, _, @BND.orElim _ φ ψ _ p₀ p₁ p₂, e, V, hH => by
      have h₀ := bext_sound lit p₀ e V hH
      simp only [bext]
      split
      · next c hc =>
          rw [hc] at h₀
          exact bext_sound lit p₁ (c, e) V ⟨h₀, hH⟩
      · next d hd =>
          rw [hd] at h₀
          exact bext_sound lit p₂ (d, e) V ⟨h₀, hH⟩
  | _, _, .laxIntro p, e, V, hH => bext_sound lit p e V hH
  | _, _, .laxElim p₁ p₂, e, V, hH => by
      have h₁ := bext_sound lit p₁ e V hH
      have h₂ := bext_sound lit p₂ ((bext p₁ e).2, e) _ ⟨h₁, holds_shift _ e V _ hH⟩
      show LSolves lit _ _ (shift V _)
      have h₂ : LSolves lit _ _ (shift (shift V _) _) := h₂
      rwa [shift_shift] at h₂
  | _, _, .join p₁ p₂, e, V, hH =>
      ⟨lsolves_later (bext_sound lit p₁ e V hH) (Nat.le_max_left _ _),
        lsolves_later (bext_sound lit p₂ e V hH) (Nat.le_max_right _ _)⟩
  | _, _, .race p₁ p₂, e, V, hH => by
      simp only [bext]
      split
      · exact bext_sound lit p₁ e V hH
      · exact bext_sound lit p₂ e V hH

theorem bNDSound : BNDSound := fun _ lit _ _ d e V hH => bext_sound lit d e V hH

end PLLND.PST.Bounds

#axioms_within_file [propext, Classical.choice, Quot.sound]
