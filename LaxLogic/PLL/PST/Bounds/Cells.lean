import LaxLogic.PLL.PST.Bounds.Basic

/-!
# PST, stage 5, task 6: the designed cells of B2

2026-12-19.  The cell `◯p ∧ ◯q ↠ ◯(p ∧ q)`: `max` is its least uniformly
valid bound (`cellMaxValid`, `cellMaxLeast`, `cellMaxLeastFor`), the brief's
form with injective readings is refuted (`not_cellMaxLeastInjective`), the
standard derivation extracts `s + t` (`cellExtractSum`), and no `LaxND`
derivation extracts a bound `⊑ max` (`cellLaxNDAboveMax`), because the
extraction of `LaxND` is additive in the input delays (`extract_r3`).
Mendler's `◯◯a`: `mendlerNoMeet`.
-/

open PLLFormula

namespace PLLND.PST.Bounds
open PLLND.Circuits

/-! ## The bound `max` -/

theorem cellMaxValid : CellMaxValid := fun _ _ _ _ _ _ x hx =>
  ⟨lsolves_later (V := shift _ _) hx.1 (Nat.le_max_left x.1.1 x.2.1),
    lsolves_later (V := shift _ _) hx.2 (Nat.le_max_right x.1.1 x.2.1)⟩

/-- One signal late: `σ` has the value `v` from `s` on and `!v` before;
every other signal is constantly `w`. -/
def late {S : Type} [DecidableEq S] (σ : S) (v : Bool) (s : Nat) (w : Bool) : Exec S :=
  fun τ y => if τ = σ then (if s ≤ y then v else !v) else w

theorem late_self {S : Type} [DecidableEq S] (σ : S) (v : Bool) (s : Nat) (w : Bool) (y : Nat) :
    late σ v s w σ (y + s) = v := by
  simp [late]

theorem late_other {S : Type} [DecidableEq S] {σ τ : S} (h : τ ≠ σ) (v : Bool) (s : Nat)
    (w : Bool) (y : Nat) : late σ v s w τ y = w := by
  simp [late, h]

theorem late_early {S : Type} [DecidableEq S] (σ : S) (v : Bool) {s m : Nat} (h : m < s)
    (w : Bool) : late σ v s w σ m ≠ v := by
  simp [late, Nat.not_le.2 h]

/-- If `c` is valid for the cell under `lit`, `p`, `q` on two signals, its
delay is at least the delay of `◯p` and at least that of `◯q`. -/
theorem cell_delay_ge {S : Type} (lit : Reading S) (p q : String) (hpq : (lit p).1 ≠ (lit q).1)
    (c : LSol (cell p q)) (hc : ∀ V : Exec S, LSolves lit (cell p q) c V)
    (x : LSol (.and (.somehow (.prop p)) (.somehow (.prop q)))) :
    x.1.1 ≤ (c x).1 ∧ x.2.1 ≤ (c x).1 := by
  classical
  constructor
  · by_contra hlt
    have hlt : (c x).1 < x.1.1 := Nat.lt_of_not_le hlt
    let V := late (lit p).1 (lit p).2 x.1.1 (lit q).2
    have h := hc V 0 x ⟨fun y => late_self (lit p).1 (lit p).2 x.1.1 (lit q).2 y,
      fun y => late_other (Ne.symm hpq) (lit p).2 x.1.1 (lit q).2 (y + x.2.1 + 0)⟩
    exact late_early (lit p).1 (lit p).2 (m := 0 + (c x).1 + 0) (by omega) (lit q).2 (h.1 0)
  · by_contra hlt
    have hlt : (c x).1 < x.2.1 := Nat.lt_of_not_le hlt
    let V := late (lit q).1 (lit q).2 x.2.1 (lit p).2
    have h := hc V 0 x ⟨fun y => late_other hpq (lit q).2 x.2.1 (lit p).2 (y + x.1.1 + 0),
      fun y => late_self (lit q).1 (lit q).2 x.2.1 (lit p).2 y⟩
    exact late_early (lit q).1 (lit q).2 (m := 0 + (c x).1 + 0) (by omega) (lit p).2 (h.2 0)

theorem cellMaxLeastFor : CellMaxLeastFor := fun _ lit p q hpq c hc x =>
  ⟨Nat.max_le.2 (cell_delay_ge lit p q hpq c hc x), trivial, trivial⟩

/-- Every atom its own signal, read as `true`. -/
def pos : Reading String := fun a => (a, true)

theorem cellMaxLeast : CellMaxLeast := fun p q hpq c hc =>
  cellMaxLeastFor String pos p q hpq c (hc String pos)

/-! ## The brief's form, with injective readings: REFUTED -/

/-- `b` is read as `a = 0`, every other atom `x` as `x = 1`. -/
def litAB : Reading String := fun x => if x = "b" then ("a", false) else (x, true)

theorem litAB_injective : Function.Injective litAB := by
  intro x y h
  by_cases hx : x = "b" <;> by_cases hy : y = "b" <;> simp_all [litAB]

/-- Under `litAB`, `◯a ∧ ◯b` never holds, so the constant `0` is valid for
the cell, and `max` is not below it. -/
theorem not_cellMaxLeastInjective : ¬ CellMaxLeastInjective := by
  intro h
  have hv : ∀ V : Exec String, LSolves litAB (cell "a" "b") (fun _ => (0, ((), ()))) V := by
    intro V t x hx
    exfalso
    have h₁ := hx.1 x.2.1
    have h₂ := hx.2 x.1.1
    simp only [litAB, shift] at h₁ h₂
    simp at h₁ h₂
    rw [show x.2.1 + x.1.1 + t = x.1.1 + x.2.1 + t by omega] at h₁
    rw [h₁] at h₂
    exact Bool.noConfusion h₂
  have := (h String litAB litAB_injective "a" "b" (by decide) _ hv ((1, ()), (1, ()))).1
  simp [maxBound] at this

/-! ## The standard derivation extracts `s + t` -/

theorem cellExtractSum : CellExtractSum := by
  intro p q s t
  simp [cellND, extract, look]

/-! ## Additivity of `LaxND`, and the stretch -/

/-- `c` is the sum of `a` and `b`: delays add, everything else agrees in
shape. -/
def R3 : (φ : PLLFormula) → LSol φ → LSol φ → LSol φ → Prop
  | .prop _, _, _, _ => True
  | .falsePLL, _, _, _ => True
  | .and φ ψ, a, b, c => R3 φ a.1 b.1 c.1 ∧ R3 ψ a.2 b.2 c.2
  | .or φ _, Sum.inl a, Sum.inl b, Sum.inl c => R3 φ a b c
  | .or _ ψ, Sum.inr a, Sum.inr b, Sum.inr c => R3 ψ a b c
  | .or _ _, _, _, _ => False
  | .ifThen φ ψ, f, g, h => ∀ a b c, R3 φ a b c → R3 ψ (f a) (g b) (h c)
  | .somehow φ, a, b, c => c.1 = a.1 + b.1 ∧ R3 φ a.2 b.2 c.2

def R3Env : (Γ : List PLLFormula) → Env Γ → Env Γ → Env Γ → Prop
  | [], _, _, _ => True
  | φ :: Γ, a, b, c => R3 φ a.1 b.1 c.1 ∧ R3Env Γ a.2 b.2 c.2

theorem r3_dflt : ∀ φ : PLLFormula, R3 φ (dflt φ) (dflt φ) (dflt φ)
  | .prop _ => trivial
  | .falsePLL => trivial
  | .and φ ψ => ⟨r3_dflt φ, r3_dflt ψ⟩
  | .or φ _ => r3_dflt φ
  | .ifThen _ ψ => fun _ _ _ _ => r3_dflt ψ
  | .somehow φ => ⟨rfl, r3_dflt φ⟩

theorem r3_look : ∀ (Γ : List PLLFormula) (φ : PLLFormula) (h : φ ∈ Γ) (a b c : Env Γ),
    R3Env Γ a b c → R3 φ (look Γ φ h a) (look Γ φ h b) (look Γ φ h c)
  | [], _, h, _, _, _, _ => absurd h List.not_mem_nil
  | ψ :: Γ, φ, h, a, b, c, hR => by
      unfold look
      split
      · next hψ => subst hψ; exact hR.1
      · exact r3_look Γ φ _ a.2 b.2 c.2 hR.2

theorem extract_r3 : ∀ {Γ : List PLLFormula} {φ : PLLFormula} (d : LaxND Γ φ) (a b c : Env Γ),
    R3Env Γ a b c → R3 φ (extract d a) (extract d b) (extract d c)
  | Γ, φ, .iden h, a, b, c, hR => r3_look Γ φ h a b c hR
  | _, φ, .falsoElim _ _, _, _, _, _ => r3_dflt φ
  | _, _, .impIntro p, a, b, c, hR => fun x y z hxyz => extract_r3 p (x, a) (y, b) (z, c) ⟨hxyz, hR⟩
  | _, _, .impElim p₁ p₂, a, b, c, hR =>
      extract_r3 p₁ a b c hR _ _ _ (extract_r3 p₂ a b c hR)
  | _, _, .andIntro p₁ p₂, a, b, c, hR => ⟨extract_r3 p₁ a b c hR, extract_r3 p₂ a b c hR⟩
  | _, _, .andElim1 p, a, b, c, hR => (extract_r3 p a b c hR).1
  | _, _, .andElim2 p, a, b, c, hR => (extract_r3 p a b c hR).2
  | _, _, .orIntro1 p, a, b, c, hR => extract_r3 p a b c hR
  | _, _, .orIntro2 p, a, b, c, hR => extract_r3 p a b c hR
  | _, _, @LaxND.orElim _ φ ψ _ p₀ p₁ p₂, a, b, c, hR => by
      have h₀ := extract_r3 p₀ a b c hR
      simp only [extract]
      generalize (extract p₀ a : LSol φ ⊕ LSol ψ) = x at h₀ ⊢
      generalize (extract p₀ b : LSol φ ⊕ LSol ψ) = y at h₀ ⊢
      generalize (extract p₀ c : LSol φ ⊕ LSol ψ) = z at h₀ ⊢
      rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
      · exact extract_r3 p₁ (x, a) (y, b) (z, c) ⟨h₀, hR⟩
      all_goals first
        | exact extract_r3 p₂ (x, a) (y, b) (z, c) ⟨h₀, hR⟩
        | exact False.elim h₀
  | _, _, .laxIntro p, a, b, c, hR => ⟨rfl, extract_r3 p a b c hR⟩
  | _, _, .laxElim p₁ p₂, a, b, c, hR => by
      have h₁ := extract_r3 p₁ a b c hR
      have h₂ := extract_r3 p₂ ((extract p₁ a).2, a) ((extract p₁ b).2, b) ((extract p₁ c).2, c)
        ⟨h₁.2, hR⟩
      refine ⟨?_, h₂.2⟩
      show (extract p₁ c).1 + (extract p₂ ((extract p₁ c).2, c)).1 =
        (extract p₁ a).1 + (extract p₂ ((extract p₁ a).2, a)).1 +
          ((extract p₁ b).1 + (extract p₂ ((extract p₁ b).2, b)).1)
      rw [h₁.1, h₂.1]
      omega

theorem cellLaxNDAboveMax : CellLaxNDAboveMax := by
  intro p q hpq d hle
  have hval : UValid (cell p q) (extract d ()) := fun S lit V =>
    extract_sound lit d () V trivial
  have hleast := cellMaxLeast p q hpq _ hval
  have hadd := extract_r3 d () () () trivial ((1, ()), (0, ())) ((0, ()), (1, ()))
    ((1, ()), (1, ())) ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩
  have h₁ := (hleast ((1, ()), (0, ()))).1
  have h₂ := (hleast ((0, ()), (1, ()))).1
  have h₃ := (hle ((1, ()), (1, ()))).1
  have e := hadd.1
  simp only [maxBound] at h₁ h₂ h₃
  simp at h₁ h₂ h₃
  omega

/-! ## Mendler's `◯◯a` -/

theorem mendlerNoMeet : MendlerNoMeet := by
  refine ⟨String, pos, fun _ y => decide (10 ≤ y), ?_, ?_, ?_⟩
  · intro y; simp [pos, shift]
  · intro y; simp [pos, shift]
  · intro c h₁ h₂ hc
    have e₁ : c.1 = 0 := Nat.le_zero.1 h₁.1
    have e₂ : c.2.1 = 0 := Nat.le_zero.1 h₂.2.1
    have := hc 0
    simp [pos, shift, e₁, e₂] at this

end PLLND.PST.Bounds

#axioms_within_file [propext, Classical.choice, Quot.sound]
