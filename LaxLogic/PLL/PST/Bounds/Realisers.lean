import LaxLogic.PLL.PST.Bounds.Basic

/-!
# PST, stage 5, task 6: realisers for St's schemas (B3)

2026-12-19.

* `realiserSound`: the choice-free realisers `rz` are uniformly valid for
  every instance of *noFail*, *orDist*, *linear*, *wait*, *bounded*, and for
  the instances of *split* whose antecedent `A` is non-informative.
* `extractCSound`: extraction from `CirND` is intensionally sound when every
  axiom used is realisable.
* `not_splitContinuousRealiser`: for the instance
  `(◯a ↠ p ∨ q) ↠ (◯a ↠ p) ∨ (◯a ↠ q)` of *split* no uniformly valid bound
  has a tag that is continuous in the argument (REFUTED).  A function
  defined without choice is computable, hence continuous in this sense, so
  this instance has no choice-free realiser (the last step is a meta-level
  remark, not a Lean statement).

The semantic lemmas: bounds of non-informative formulas are irrelevant
(`noninf_irrel`); flat formulas are linearly ordered along one execution
(`flat_linear`); every execution solves `std C` with some bound
(`std_exists`, classical); a bound that holds from time `n` on is turned
into one that holds now by `delayBy n`, provided some bound holds now
(`delay_sound`, the ∨-free case).
-/

open PLLFormula

namespace PLLND.PST.Bounds
open PLLND.Circuits

/-! ## Shapes, joins, non-informative formulas -/

theorem cv_self : ∀ φ : PLLFormula,
    (∀ c : LSol φ, (cv φ φ).1 c = c) ∧ (∀ c : LSol φ, (cv φ φ).2 c = c)
  | .prop _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .falsePLL => ⟨fun _ => rfl, fun _ => rfl⟩
  | .and a b =>
      ⟨fun c => by
        show ((cv a a).1 c.1, (cv b b).1 c.2) = c
        rw [(cv_self a).1, (cv_self b).1]; rfl,
      fun c => by
        show ((cv a a).2 c.1, (cv b b).2 c.2) = c
        rw [(cv_self a).2, (cv_self b).2]; rfl⟩
  | .or a b =>
      ⟨fun c => by
        show Sum.map (cv a a).1 (cv b b).1 c = c
        cases c with
        | inl c => exact congrArg Sum.inl ((cv_self a).1 c)
        | inr c => exact congrArg Sum.inr ((cv_self b).1 c),
      fun c => by
        show Sum.map (cv a a).2 (cv b b).2 c = c
        cases c with
        | inl c => exact congrArg Sum.inl ((cv_self a).2 c)
        | inr c => exact congrArg Sum.inr ((cv_self b).2 c)⟩
  | .ifThen a b =>
      ⟨fun f => by
        show (fun x => (cv b b).1 (f ((cv a a).2 x))) = f
        funext x
        rw [(cv_self a).2, (cv_self b).1],
      fun f => by
        show (fun x => (cv b b).2 (f ((cv a a).1 x))) = f
        funext x
        rw [(cv_self a).1, (cv_self b).2]⟩
  | .somehow a =>
      ⟨fun c => by
        show (c.1, (cv a a).1 c.2) = c
        rw [(cv_self a).1]; rfl,
      fun c => by
        show (c.1, (cv a a).2 c.2) = c
        rw [(cv_self a).2]; rfl⟩

theorem le_join : ∀ (φ : PLLFormula), OrFree φ → ∀ c d : LSol φ,
    Le φ c (join φ c d) ∧ Le φ d (join φ c d)
  | .prop _, _, _, _ => ⟨trivial, trivial⟩
  | .falsePLL, _, _, _ => ⟨trivial, trivial⟩
  | .and a b, h, c, d =>
      ⟨⟨(le_join a h.1 c.1 d.1).1, (le_join b h.2 c.2 d.2).1⟩,
        ⟨(le_join a h.1 c.1 d.1).2, (le_join b h.2 c.2 d.2).2⟩⟩
  | .or _ _, h, _, _ => (h : False).elim
  | .ifThen _ b, h, c, d =>
      ⟨fun x => (le_join b h.2 (c x) (d x)).1, fun x => (le_join b h.2 (c x) (d x)).2⟩
  | .somehow a, h, c, d =>
      ⟨⟨Nat.le_max_left _ _, (le_join a h c.2 d.2).1⟩,
        ⟨Nat.le_max_right _ _, (le_join a h c.2 d.2).2⟩⟩

/-- The bound of a non-informative formula is irrelevant. -/
theorem noninf_irrel {S : Type} (lit : Reading S) : ∀ (φ : PLLFormula), NonInf φ →
    ∀ (c d : LSol φ) (W : Exec S), LSolves lit φ c W → LSolves lit φ d W
  | .prop _, _, _, _, _, h => h
  | .falsePLL, _, _, _, _, h => h
  | .and a b, hN, c, d, W, h =>
      ⟨noninf_irrel lit a hN.1 c.1 d.1 W h.1, noninf_irrel lit b hN.2 c.2 d.2 W h.2⟩
  | .or _ _, hN, _, _, _, _ => (hN : False).elim
  | .ifThen _ b, hN, f, g, _, h => fun t x hx => noninf_irrel lit b hN (f x) (g x) _ (h t x hx)
  | .somehow _, hN, _, _, _, _ => (hN : False).elim

theorem flat_noninf : ∀ {φ : PLLFormula}, Flat φ → NonInf φ
  | .prop _, _ => trivial
  | .falsePLL, _ => trivial
  | .and _ _, h => ⟨flat_noninf ⟨h.1.1, h.2.1⟩, flat_noninf ⟨h.1.2, h.2.2⟩⟩
  | .or _ _, h => (h.1 : False).elim
  | .ifThen _ b, h => flat_noninf (φ := b) ⟨h.1.2, h.2.2⟩
  | .somehow _, h => (h.2 : False).elim

/-! ## Along one execution -/

/-- Flat formulas are linearly ordered along one execution. -/
theorem flat_linear {S : Type} (lit : Reading S) {α β : PLLFormula} (hα : Flat α) (hβ : Flat β)
    (W : Exec S) :
    LSolves lit (.ifThen α β) (dflt _) W ∨ LSolves lit (.ifThen β α) (dflt _) W := by
  classical
  by_cases h : ∀ t, LSolves lit α (dflt α) (shift W t) → LSolves lit β (dflt β) (shift W t)
  · left
    intro t e he
    exact noninf_irrel lit β (flat_noninf hβ) _ _ _
      (h t (noninf_irrel lit α (flat_noninf hα) _ _ _ he))
  · right
    push Not at h
    obtain ⟨t₀, hα₀, hβ₀⟩ := h
    intro t e he
    rcases Nat.lt_or_ge t₀ t with hlt | hle
    · exact noninf_irrel lit α (flat_noninf hα) _ _ _ (lsolves_later hα₀ (Nat.le_of_lt hlt))
    · exact (hβ₀ (noninf_irrel lit β (flat_noninf hβ) _ _ _ (lsolves_later he hle))).elim

/-- Every execution solves `std C` with some bound. -/
theorem std_exists {S : Type} (lit : Reading S) (C : PLLFormula) (W : Exec S) :
    ∃ e : LSol (std C), LSolves lit (std C) e W := by
  by_cases hex : ∃ s c, LSolves lit C c (shift W s)
  · obtain ⟨s, c, hc⟩ := hex
    refine ⟨fun _ => (s, c), fun t _ _ => ?_⟩
    show LSolves lit C c (shift (shift W t) s)
    rw [shift_comm]
    exact lsolves_shift C c _ t hc
  · refine ⟨dflt _, fun t d hd => ?_⟩
    exfalso
    exact hd 0 (fun _ => ()) fun s c hc => hex ⟨t + s, c, by
      have hc : LSolves lit C c (shift (shift W t) s) := hc
      rwa [shift_shift] at hc⟩

/-- **Lemma W.**  For `∨`-free `D`: a bound that holds from time `n` on,
delayed by `n`, holds now, provided some bound holds now. -/
theorem delay_sound {S : Type} (lit : Reading S) : ∀ (D : PLLFormula), OrFree D →
    ∀ (c e : LSol D) (W : Exec S) (n : Nat), LSolves lit D c (shift W n) → LSolves lit D e W →
      LSolves lit D (delayBy n D c) W
  | .prop _, _, _, _, _, _, _, he => he
  | .falsePLL, _, _, _, _, _, _, he => he
  | .and a b, hD, c, e, W, n, hc, he =>
      ⟨delay_sound lit a hD.1 c.1 e.1 W n hc.1 he.1, delay_sound lit b hD.2 c.2 e.2 W n hc.2 he.2⟩
  | .or _ _, hD, _, _, _, _, _, _ => (hD : False).elim
  | .ifThen a b, hD, c, e, W, n, hc, he => fun t x hx => by
      refine delay_sound lit b hD.2 (c x) (e x) (shift W t) n ?_ (he t x hx)
      rw [shift_comm]
      exact hc t x (by rw [shift_comm]; exact lsolves_shift a x _ n hx)
  | .somehow a, _, c, _, W, n, hc, _ => by
      show LSolves lit a c.2 (shift W (n + c.1))
      rw [← shift_shift]
      exact hc

/-! ## The realisers, one schema at a time -/

theorem rz_noFail : UValid (notPLL (.somehow .falsePLL)) (rz .noFail _) :=
  fun _ _ _ _ _ h => (h : False).elim

theorem rz_orDist (a b : PLLFormula) :
    UValid (.ifThen (.somehow (.or a b)) (.or (.somehow a) (.somehow b))) (rz .orDist _) := by
  intro S lit V t x hx
  rcases x with ⟨n, c | c⟩
  · show LSolves lit (.somehow a) (n, (cv a a).1 c) (shift V t)
    rw [(cv_self a).1]
    exact hx
  · show LSolves lit (.somehow b) (n, (cv b b).1 c) (shift V t)
    rw [(cv_self b).1]
    exact hx

theorem rz_split (A a b : PLLFormula) (hA : NonInf A) :
    UValid (.ifThen (.ifThen A (.or a b)) (.or (.ifThen A a) (.ifThen A b))) (rz .split _) := by
  intro S lit V t F hF
  simp only [rz, rzSplit]
  split
  · next c hc =>
      intro u e he
      have h := hF u (dflt A) (noninf_irrel lit A hA e (dflt A) _ he)
      rw [hc] at h
      show LSolves lit a ((cv a a).1 c) _
      rw [(cv_self a).1]
      exact h
  · next c hc =>
      intro u e he
      have h := hF u (dflt A) (noninf_irrel lit A hA e (dflt A) _ he)
      rw [hc] at h
      show LSolves lit b ((cv b b).1 c) _
      rw [(cv_self b).1]
      exact h

theorem rz_linear {α β D : PLLFormula} (hα : Flat α) (hβ : Flat β) (hD : OrFree D) :
    UValid (byCases' (.ifThen α β) (.ifThen β α) D) (rz .linear _) := by
  intro S lit V t f hf u g hg
  show LSolves lit D (join D ((cv D D).1 (f (dflt _))) ((cv D D).1 (g (dflt _)))) _
  simp only [(cv_self D).1]
  rcases flat_linear lit hα hβ (shift (shift V t) u) with h | h
  · exact bound_mono lit D _ _ _ (le_join D hD _ _).1 (hf u _ h)
  · exact bound_mono lit D _ _ _ (le_join D hD _ _).2 (hg 0 _ h)

theorem rz_wait {A C D : PLLFormula} (hD : OrFree D) :
    UValid (.ifThen (.somehow A) (byCases' A (std C) D)) (rz .wait _) := by
  intro S lit V t x hx u f hf u' g hg
  show LSolves lit D (delayBy x.1 D ((cv D D).1 (f ((cv A A).1 x.2)))) _
  simp only [(cv_self D).1, (cv_self A).1]
  obtain ⟨e, he⟩ := std_exists lit C (shift (shift (shift V t) u) u')
  have hgW : LSolves lit D (g e) (shift (shift (shift V t) u) u') := hg 0 e he
  have hA : LSolves lit A x.2 (shift (shift (shift V t) u) (u' + x.1)) := by
    rw [shift_shift (shift V t) u (u' + x.1)]
    exact lsolves_later hx (by omega)
  have hfW : LSolves lit D (f x.2) (shift (shift (shift (shift V t) u) u') x.1) := by
    rw [shift_shift (shift (shift V t) u) u' x.1]
    exact hf (u' + x.1) x.2 hA
  exact delay_sound lit D hD (f x.2) (g e) _ x.1 hfW hgW

theorem rz_bounded {α C : PLLFormula} (hα : Flat α) :
    UValid (.ifThen (.ifThen (std C) α) α) (rz .bounded _) := by
  intro S lit V t f hf
  obtain ⟨e, he⟩ := std_exists lit C (shift V t)
  exact noninf_irrel lit α (flat_noninf hα) _ _ _ (hf 0 e he)

theorem realiserSound : RealiserSound := by
  intro s φ h hr
  cases h with
  | noFail => exact rz_noFail
  | orDist a b => exact rz_orDist a b
  | @split A a b _ => exact rz_split A a b hr
  | linear hα hβ hD => exact rz_linear hα hβ hD
  | delay _ _ _ => exact (hr : False).elim
  | wait _ _ hD => exact rz_wait hD
  | bounded hα _ => exact rz_bounded hα

/-! ## Extraction from `CirND` -/

theorem extractC_sound {S : Type} (lit : Reading S) :
    ∀ {Γ : List PLLFormula} {φ : PLLFormula} (d : CirND Γ φ), AxOK d → ∀ (e : Env Γ)
      (V : Exec S), Holds lit Γ e V → LSolves lit φ (extractC d e) V
  | Γ, φ, .iden h, _, e, V, hH => look_sound Γ φ h e V hH
  | _, _, .falsoElim _ p, hA, e, V, hH => (extractC_sound lit p hA e V hH).elim
  | _, _, .impIntro p, hA, e, V, hH => fun t c hc =>
      extractC_sound lit p hA (c, e) (shift V t) ⟨hc, holds_shift _ e V t hH⟩
  | _, _, .impElim p₁ p₂, hA, e, V, hH =>
      extractC_sound lit p₁ hA.1 e V hH 0 _ (extractC_sound lit p₂ hA.2 e V hH)
  | _, _, .andIntro p₁ p₂, hA, e, V, hH =>
      ⟨extractC_sound lit p₁ hA.1 e V hH, extractC_sound lit p₂ hA.2 e V hH⟩
  | _, _, .andElim1 p, hA, e, V, hH => (extractC_sound lit p hA e V hH).1
  | _, _, .andElim2 p, hA, e, V, hH => (extractC_sound lit p hA e V hH).2
  | _, _, .orIntro1 p, hA, e, V, hH => extractC_sound lit p hA e V hH
  | _, _, .orIntro2 p, hA, e, V, hH => extractC_sound lit p hA e V hH
  | _, _, @CirND.orElim _ φ ψ _ p₀ p₁ p₂, hA, e, V, hH => by
      have h₀ := extractC_sound lit p₀ hA.1 e V hH
      simp only [extractC]
      split
      · next c hc =>
          rw [hc] at h₀
          exact extractC_sound lit p₁ hA.2.1 (c, e) V ⟨h₀, hH⟩
      · next d hd =>
          rw [hd] at h₀
          exact extractC_sound lit p₂ hA.2.2 (d, e) V ⟨h₀, hH⟩
  | _, _, .laxIntro p, hA, e, V, hH => extractC_sound lit p hA e V hH
  | _, _, .laxElim p₁ p₂, hA, e, V, hH => by
      have h₁ := extractC_sound lit p₁ hA.1 e V hH
      have h₂ := extractC_sound lit p₂ hA.2 ((extractC p₁ e).2, e) _
        ⟨h₁, holds_shift _ e V _ hH⟩
      show LSolves lit _ _ (shift V _)
      have h₂ : LSolves lit _ _ (shift (shift V _) _) := h₂
      rwa [shift_shift] at h₂
  | _, φ, .ax s h, hA, _, V, _ => realiserSound s φ h hA _ lit V

theorem extractCSound : ExtractCSound := fun _ lit _ _ d hA e V hH => extractC_sound lit d hA e V hH

/-! ## *split* with an informative antecedent: no continuous realiser -/

/-- `a` from `N` on, `p` from `1` on, every other signal always. -/
def splitExec (N : Nat) : Exec String :=
  fun σ y => if σ = "a" then decide (N ≤ y) else if σ = "p" then decide (1 ≤ y) else true

/-- `a` and `p` always, every other signal never. -/
def splitExec' : Exec String :=
  fun σ _ => if σ = "a" then true else if σ = "p" then true else false

/-- `p` when the delay of `◯a` is below `N`, else `q`. -/
def splitF (N : Nat) : LSol splitArg := fun x => if x.1 < N then Sum.inl () else Sum.inr ()

/-- Always `p`. -/
def splitF' : LSol splitArg := fun _ => Sum.inl ()

theorem not_splitContinuousRealiser : ¬ SplitContinuousRealiser := by
  rintro ⟨r, hr, hcont⟩
  have hL : Sum.isLeft (r splitF') = true := by
    have h := hr String pos splitExec' 0 splitF' (by
      intro t x _ y
      simp [splitExec', shift])
    revert h
    generalize r splitF' = z
    rcases z with g | g
    · intro _; rfl
    · intro h
      exfalso
      have := h 0 (0, ()) (fun y => by simp [splitExec', shift]) 0
      simp [splitExec', shift] at this
  have hR : ∀ N, Sum.isLeft (r (splitF N)) = false := by
    intro N
    have h := hr String pos (splitExec N) 0 (splitF N) (by
      intro t x hx
      simp only [splitF]
      split
      · next hlt =>
          have h0 := hx 0
          simp [splitExec, shift] at h0
          intro y
          simp [splitExec, shift]
          omega
      · intro y
        simp [splitExec, shift])
    revert h
    generalize r (splitF N) = z
    rcases z with g | g
    · intro h
      exfalso
      have := h 0 (N, ()) (fun y => by simp [splitExec, shift]) 0
      simp [splitExec, shift] at this
    · intro _; rfl
  obtain ⟨N₀, hN₀⟩ := hcont splitF splitF' fun x => ⟨x.1 + 1, fun N hN => by
    simp only [splitF, splitF']
    rw [if_pos (by omega)]⟩
  have := hN₀ N₀ (Nat.le_refl _)
  rw [hR N₀, hL] at this
  exact Bool.false_ne_true this

end PLLND.PST.Bounds

#axioms_within_file [propext, Classical.choice, Quot.sound]
