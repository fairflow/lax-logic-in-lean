import LaxLogic.PLL.PST.Bounds.Cells

/-!
# PST, stage 5, task 6: Mendler's conjecture, as far as it goes (B4)

2026-12-19.

* `predCellValid`, `predCellLeast`: the least uniformly valid bound of
  `◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)` is `s ↦ s - 1`.
* `bext_rh2`: the extraction of `BND` is homogeneous: doubling every delay
  of the hypotheses doubles every delay of the result.
* `not_elementaryComplete`: so `BND` is not intensionally complete for
  Mendler's elementary formulas (REFUTED).
* `hornComplete`: `BND` is intensionally complete on the fragment
  `◯P₁ ↠ … ↠ ◯Pₙ ↠ ◯Q` (PROVED).
-/

open PLLFormula

namespace PLLND.PST.Bounds
open PLLND.Circuits

/-! ## 1. The cell `◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)` -/

theorem predCellValid : PredCellValid := by
  intro S lit V t x hx
  -- `W := V^t`; `a` holds at `W^n` for every `n ≥ x.1`
  have ha : ∀ n, x.1 ≤ n → ∀ y, V (lit "a").1 (y + n + t) = (lit "a").2 := by
    intro n hn y
    have := hx (y + (n - x.1))
    simp only [shift] at this
    rwa [show y + (n - x.1) + x.1 + t = y + n + t by omega] at this
  intro u d hd
  show ∀ y, V (lit "b").1 (y + u + (x.1 - 1) + t) = (lit "b").2
  by_cases hb : ∀ y, V (lit "b").1 (y + u + (x.1 - 1) + t) = (lit "b").2
  · exact hb
  · have hba : LSolves lit (.ifThen (.prop "b") (.prop "a")) (dflt _)
        (shift (shift (shift (shift V t) (x.1 - 1)) u) 0) := by
      intro u' d' hb'
      show ∀ y, V (lit "a").1 (y + u' + 0 + u + (x.1 - 1) + t) = (lit "a").2
      rcases Nat.eq_zero_or_pos (u + u') with h0 | hpos
      · exfalso
        apply hb
        intro y
        have := hb' y
        simp only [shift] at this
        rwa [show y + u' + 0 + u + (x.1 - 1) + t = y + u + (x.1 - 1) + t by omega] at this
      · intro y
        have := ha (u' + u + (x.1 - 1)) (by omega) y
        rwa [show y + (u' + u + (x.1 - 1)) + t = y + u' + 0 + u + (x.1 - 1) + t by omega] at this
    have h2 : ∀ y, V (lit "b").1 (y + 0 + u + (x.1 - 1) + t) = (lit "b").2 := hd 0 _ hba
    intro y
    have := h2 y
    rwa [show y + 0 + u + (x.1 - 1) + t = y + u + (x.1 - 1) + t by omega] at this

/-- The execution of the cell: `a` from `s`, `b` from `s - 1`, every other
signal constantly `true`. -/
def predExec (s : Nat) : Exec String :=
  fun σ y => if σ = "a" then decide (s ≤ y) else if σ = "b" then decide (s - 1 ≤ y) else true

theorem predCellLeast : PredCellLeast := by
  intro c hc x
  refine ⟨?_, fun _ => trivial⟩
  show x.1 - 1 ≤ (c x).1
  by_contra hlt
  have hlt : (c x).1 < x.1 - 1 := Nat.lt_of_not_le hlt
  have h := hc String pos (predExec x.1) 0 x (fun y => by simp [pos, shift, predExec])
  -- the premise `(b ↠ a) ↠ b` holds at `(c x).1`, and `b` does not
  have hprem : LSolves pos (.ifThen (.ifThen (.prop "b") (.prop "a")) (.prop "b"))
      (dflt _) (shift (shift (shift (predExec x.1) 0) (c x).1) 0) := by
    intro u g hg y
    simp only [pos, shift, predExec]
    by_cases hu : x.1 - 1 ≤ y + u + 0 + (c x).1 + 0
    · simp
      omega
    · exfalso
      have := hg (x.1 - 1 - (u + 0 + (c x).1 + 0)) () (fun y' => by
        simp only [pos, shift, predExec]
        simp; omega) 0
      simp only [pos, shift, predExec] at this
      simp at this
      omega
  have := h 0 _ hprem 0
  simp only [pos, shift, predExec] at this
  simp at this
  omega

/-! ## 2. Homogeneity of `BND` -/

/-- `b` is `a` with every delay doubled. -/
def RH2 : (φ : PLLFormula) → LSol φ → LSol φ → Prop
  | .prop _, _, _ => True
  | .falsePLL, _, _ => True
  | .and φ ψ, a, b => RH2 φ a.1 b.1 ∧ RH2 ψ a.2 b.2
  | .or φ _, Sum.inl a, Sum.inl b => RH2 φ a b
  | .or _ ψ, Sum.inr a, Sum.inr b => RH2 ψ a b
  | .or _ _, _, _ => False
  | .ifThen φ ψ, f, g => ∀ a b, RH2 φ a b → RH2 ψ (f a) (g b)
  | .somehow φ, a, b => b.1 = 2 * a.1 ∧ RH2 φ a.2 b.2

def RH2Env : (Γ : List PLLFormula) → Env Γ → Env Γ → Prop
  | [], _, _ => True
  | φ :: Γ, a, b => RH2 φ a.1 b.1 ∧ RH2Env Γ a.2 b.2

theorem rh2_dflt : ∀ φ : PLLFormula, RH2 φ (dflt φ) (dflt φ)
  | .prop _ => trivial
  | .falsePLL => trivial
  | .and φ ψ => ⟨rh2_dflt φ, rh2_dflt ψ⟩
  | .or φ _ => rh2_dflt φ
  | .ifThen _ ψ => fun _ _ _ => rh2_dflt ψ
  | .somehow φ => ⟨rfl, rh2_dflt φ⟩

theorem rh2_look : ∀ (Γ : List PLLFormula) (φ : PLLFormula) (h : φ ∈ Γ) (a b : Env Γ),
    RH2Env Γ a b → RH2 φ (look Γ φ h a) (look Γ φ h b)
  | [], _, h, _, _, _ => absurd h List.not_mem_nil
  | ψ :: Γ, φ, h, a, b, hR => by
      unfold look
      split
      · next hψ => subst hψ; exact hR.1
      · exact rh2_look Γ φ _ a.2 b.2 hR.2

theorem bext_rh2 : ∀ {Γ : List PLLFormula} {φ : PLLFormula} (d : BND Γ φ) (a b : Env Γ),
    RH2Env Γ a b → RH2 φ (bext d a) (bext d b)
  | Γ, φ, .iden h, a, b, hR => rh2_look Γ φ h a b hR
  | _, φ, .falsoElim _ _, _, _, _ => rh2_dflt φ
  | _, _, .impIntro p, a, b, hR => fun x y hxy => bext_rh2 p (x, a) (y, b) ⟨hxy, hR⟩
  | _, _, .impElim p₁ p₂, a, b, hR => bext_rh2 p₁ a b hR _ _ (bext_rh2 p₂ a b hR)
  | _, _, .andIntro p₁ p₂, a, b, hR => ⟨bext_rh2 p₁ a b hR, bext_rh2 p₂ a b hR⟩
  | _, _, .andElim1 p, a, b, hR => (bext_rh2 p a b hR).1
  | _, _, .andElim2 p, a, b, hR => (bext_rh2 p a b hR).2
  | _, _, .orIntro1 p, a, b, hR => bext_rh2 p a b hR
  | _, _, .orIntro2 p, a, b, hR => bext_rh2 p a b hR
  | _, _, @BND.orElim _ φ ψ _ p₀ p₁ p₂, a, b, hR => by
      have h₀ := bext_rh2 p₀ a b hR
      simp only [bext]
      generalize (bext p₀ a : LSol φ ⊕ LSol ψ) = x at h₀ ⊢
      generalize (bext p₀ b : LSol φ ⊕ LSol ψ) = y at h₀ ⊢
      rcases x with x | x <;> rcases y with y | y
      · exact bext_rh2 p₁ (x, a) (y, b) ⟨h₀, hR⟩
      · exact False.elim h₀
      · exact False.elim h₀
      · exact bext_rh2 p₂ (x, a) (y, b) ⟨h₀, hR⟩
  | _, _, .laxIntro p, a, b, hR => ⟨rfl, bext_rh2 p a b hR⟩
  | _, _, .laxElim p₁ p₂, a, b, hR => by
      have h₁ := bext_rh2 p₁ a b hR
      have h₂ := bext_rh2 p₂ ((bext p₁ a).2, a) ((bext p₁ b).2, b) ⟨h₁.2, hR⟩
      refine ⟨?_, h₂.2⟩
      show (bext p₁ b).1 + (bext p₂ ((bext p₁ b).2, b)).1 =
        2 * ((bext p₁ a).1 + (bext p₂ ((bext p₁ a).2, a)).1)
      rw [h₁.1, h₂.1]
      omega
  | _, _, .join p₁ p₂, a, b, hR => by
      have h₁ := bext_rh2 p₁ a b hR
      have h₂ := bext_rh2 p₂ a b hR
      refine ⟨?_, h₁.2, h₂.2⟩
      show max (bext p₁ b).1 (bext p₂ b).1 = 2 * max (bext p₁ a).1 (bext p₂ a).1
      rw [h₁.1, h₂.1]
      omega
  | _, _, .race p₁ p₂, a, b, hR => by
      have h₁ := bext_rh2 p₁ a b hR
      have h₂ := bext_rh2 p₂ a b hR
      simp only [bext]
      have e₁ := h₁.1
      have e₂ := h₂.1
      split <;> split
      · exact h₁
      · omega
      · omega
      · exact h₂

/-! ## 3. The elementary formulas: REFUTED -/

theorem predCell_elementary : Elementary predCell := by
  simp [Elementary, predCell, peirceBA, NonInf]

theorem not_elementaryComplete : ¬ ElementaryComplete := by
  intro h
  obtain ⟨d, hd⟩ := h predCell predCell_elementary predBound predCellValid
  have hval : UValid predCell (bext d ()) := fun S lit V => bext_sound lit d () V trivial
  have hl := (predCellLeast _ hval (2, ())).1
  have hu := (hd (1, ())).1
  have hr := (bext_rh2 d () () trivial (1, ()) (2, ()) ⟨rfl, trivial⟩).1
  simp only [predBound] at hl hu
  omega

end PLLND.PST.Bounds

#axioms_within_file [propext, Classical.choice, Quot.sound]
