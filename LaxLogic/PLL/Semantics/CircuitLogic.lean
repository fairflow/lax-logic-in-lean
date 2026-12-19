import LaxLogic.PLL.Semantics.CircuitsLax
import Meta.Audit

/-!
# The logic of all circuits: the calculus and its soundness

`UnboundedValid φ`: one solution of `φ`, delays included, works for every
execution whatever.  This is validity in all circuits (`unboundedValid_iff`).

`CirD Γ φ`: PLL with seven axiom schemas.  Two are the schemas
`¬◯⊥` and `◯(φ ∨ ψ) ⊃ (◯φ ∨ ◯ψ)` of F&M 1997, Theorem 4.5.  The others carry side
conditions, because the atoms are statements about single executions and the
logic is not closed under substitution.

`UnboundedValid` is M. Mendler's Propositional Stabilisation Theory (PST;
"Characterising combinational timing analyses in intuitionistic modal logic",
Logic J. IGPL 8(6), 2000, §2.2) without the exclusion axiom
`¬(a = 1 ∧ a = 0)` that his reading of the atoms adds; Mendler leaves an
axiomatisation open (§5).  With the exclusion axiom: `PLLND.PST.pstComplete`
(`LaxLogic/PLL/PST/Results.lean`).  One of the seven schemas, *wait*, is
derivable from *bounded* (`PLLND.PST.Wait.waitDerivable`).
-/

open PLLFormula

namespace PLLND.Circuits

/-! ## 1. The semantics -/

/-- Some solution works for every execution: no bound is put on any delay. -/
def UnboundedValid (φ : PLLFormula) : Prop :=
  ∀ (S : Type) (lit : Reading S), ∃ d : LSol φ, ∀ V : Exec S, LSolves lit φ d V

theorem univ_invariant {S : Type} : TimeInvariant (Set.univ : Set (Exec S)) :=
  fun _ _ _ => trivial

theorem unboundedValid_iff (φ : PLLFormula) : UnboundedValid φ ↔
    ∀ (S : Type) (lit : Reading S) (C : Set (Exec S)), CircuitValid lit C φ := by
  constructor
  · exact fun h S lit C w => (circuit_force_iff φ w).2
      ((h S lit).elim fun d hd => ⟨d, fun V _ => hd _⟩)
  · intro h S lit
    obtain ⟨d, hd⟩ := (circuitValid_iff univ_invariant φ).1 (h S lit Set.univ)
    exact ⟨d, fun V => hd V trivial⟩

/-! ## 2. The calculus -/

/-- No `∨`. -/
def OrFree : PLLFormula → Prop
  | .prop _ => True
  | .falsePLL => True
  | .and φ ψ => OrFree φ ∧ OrFree ψ
  | .or _ _ => False
  | .ifThen φ ψ => OrFree φ ∧ OrFree ψ
  | .somehow φ => OrFree φ

/-- No `∨` and no `◯`: a statement about single executions. -/
def Flat (φ : PLLFormula) : Prop := OrFree φ ∧ isIPL φ

/-- `¬¬C ⊃ ◯C`. -/
abbrev std (C : PLLFormula) : PLLFormula := .ifThen (notPLL (notPLL C)) (.somehow C)

/-- `(X ⊃ D) ⊃ (Y ⊃ D) ⊃ D`: the case distinction `X` or `Y`, towards `D`. -/
abbrev byCases' (X Y D : PLLFormula) : PLLFormula :=
  .ifThen (.ifThen X D) (.ifThen (.ifThen Y D) D)

/-- The axioms added to PLL. -/
inductive CAx : PLLFormula → Prop
  /-- `¬◯⊥` -/
  | noFail : CAx (notPLL (.somehow .falsePLL))
  /-- `◯(φ ∨ ψ) ⊃ (◯φ ∨ ◯ψ)` -/
  | orDist (φ ψ) : CAx (.ifThen (.somehow (.or φ ψ)) (.or (.somehow φ) (.somehow ψ)))
  /-- `(A ⊃ φ ∨ ψ) ⊃ (A ⊃ φ) ∨ (A ⊃ ψ)`, `A` without `∨` -/
  | split {A} (φ ψ) (hA : OrFree A) :
      CAx (.ifThen (.ifThen A (.or φ ψ)) (.or (.ifThen A φ) (.ifThen A ψ)))
  /-- cases `α ⊃ β`, `β ⊃ α`; `α`, `β` flat -/
  | linear {α β D} (hα : Flat α) (hβ : Flat β) (hD : OrFree D) :
      CAx (byCases' (.ifThen α β) (.ifThen β α) D)
  /-- cases `◯α ⊃ ◯β`, `(◯α ⊃ ◯β) ⊃ ◯α`; `α`, `β` flat -/
  | delay {α β D} (hα : Flat α) (hβ : Flat β) (hD : OrFree D) :
      CAx (byCases' (.ifThen (.somehow α) (.somehow β))
        (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)) D)
  /-- if `◯A`, cases `A`, `¬¬C ⊃ ◯C` -/
  | wait {A C D} (hA : OrFree A) (hC : OrFree C) (hD : OrFree D) :
      CAx (.ifThen (.somehow A) (byCases' A (std C) D))
  /-- `((¬¬C ⊃ ◯C) ⊃ α) ⊃ α`, `α` flat -/
  | bounded {α C} (hα : Flat α) (hC : OrFree C) : CAx (.ifThen (.ifThen (std C) α) α)

/-- Derivability from `Γ` in PLL with the axioms `CAx`. -/
def CirD (Γ : Set PLLFormula) (φ : PLLFormula) : Prop :=
  ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, χ ∈ Γ ∨ CAx χ) ∧ Nonempty (LaxND Δ φ)

/-! ## 3. Forcing in the circuit of all executions -/

section Sound
variable {S : Type} {lit : Reading S}

variable (lit) in
/-- The model of all executions. -/
abbrev UM : ConstraintModel := circuitModel lit Set.univ

variable (lit) in
/-- The world `(D, t)`. -/
def wd (D : Set (Exec S)) (hD : TimeInvariant D) (t : Nat) : (UM lit).W :=
  (⟨D, Set.subset_univ _, hD⟩, t)

theorem wd_force (φ : PLLFormula) {D : Set (Exec S)} (hD : TimeInvariant D) (t : Nat) :
    (UM lit).force (wd lit D hD t) φ ↔ ∃ d, ∀ V ∈ D, LSolves lit φ d (shift V t) :=
  circuit_force_iff φ _

/-- The executions `V, V¹, V², …`. -/
def orbit (V : Exec S) : Set (Exec S) := {U | ∃ d, U = shift V d}

theorem orbit_inv (V : Exec S) : TimeInvariant (orbit V) := by
  rintro _ ⟨d, rfl⟩ t; exact ⟨d + t, shift_shift V d t⟩

theorem mem_orbit (V : Exec S) : V ∈ orbit V := ⟨0, rfl⟩

theorem orbit_subset {D : Set (Exec S)} (hD : TimeInvariant D) {V : Exec S} (h : V ∈ D) :
    orbit V ⊆ D := by rintro _ ⟨d, rfl⟩; exact hD V h d

variable (lit) in
abbrev orb (V : Exec S) (t : Nat) : (UM lit).W := wd lit (orbit V) (orbit_inv V) t

/-- `∨`-free formulas are closed under unions of sets of executions. -/
theorem force_union (A : PLLFormula) : OrFree A → ∀ w v u : (UM lit).W,
    u.1.1 ⊆ w.1.1 ∪ v.1.1 → w.2 ≤ u.2 → v.2 ≤ u.2 →
      (UM lit).force w A → (UM lit).force v A → (UM lit).force u A := by
  induction A with
  | prop a =>
      intro _ w v u hu hw hv h₁ h₂ V hV x hx
      rcases hu hV with h | h
      · exact h₁ V h x (Nat.le_trans hw hx)
      · exact h₂ V h x (Nat.le_trans hv hx)
  | falsePLL =>
      intro _ w v u hu _ _ h₁ h₂
      refine Set.eq_empty_of_forall_notMem fun V hV => ?_
      have h₁ : w.1.1 = ∅ := h₁
      have h₂ : v.1.1 = ∅ := h₂
      have := hu hV
      rw [h₁, h₂] at this
      exact this.elim id id
  | and φ ψ ihφ ihψ => exact fun hA w v u hu hw hv h₁ h₂ =>
      ⟨ihφ hA.1 w v u hu hw hv h₁.1 h₂.1, ihψ hA.2 w v u hu hw hv h₁.2 h₂.2⟩
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA w v u hu hw hv h₁ h₂ z hz hφ
      have hzt : u.2 ≤ z.2 := hz.2
      have inv : ∀ y : (UM lit).W, TimeInvariant (z.1.1 ∩ y.1.1) :=
        fun y V hV d => ⟨z.1.2.2 V hV.1 d, y.1.2.2 V hV.2 d⟩
      refine ihψ hA.2 (wd lit _ (inv w) z.2) (wd lit _ (inv v) z.2) z
        (fun V hV => (hu (hz.1 hV)).elim (fun h => .inl ⟨hV, h⟩) fun h => .inr ⟨hV, h⟩)
        (Nat.le_refl _) (Nat.le_refl _) ?_ ?_
      · exact h₁ _ ⟨fun _ h => h.2, Nat.le_trans hw hzt⟩
          ((UM lit).force_hered (w := z) ⟨fun _ h => h.1, Nat.le_refl _⟩ hφ)
      · exact h₂ _ ⟨fun _ h => h.2, Nat.le_trans hv hzt⟩
          ((UM lit).force_hered (w := z) ⟨fun _ h => h.1, Nat.le_refl _⟩ hφ)
  | somehow φ ih =>
      intro hA w v u hu hw hv h₁ h₂
      obtain ⟨t, ht, h₁⟩ := (somehow_iff φ w).1 h₁
      obtain ⟨t', ht', h₂⟩ := (somehow_iff φ v).1 h₂
      exact (somehow_iff φ u).2 ⟨max u.2 (max t t'), Nat.le_max_left _ _,
        ih hA (w.1, t) (v.1, t') _ hu
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h₁ h₂⟩

/-- A flat formula need only be checked on orbits. -/
theorem flat_of_orbits (α : PLLFormula) : Flat α → ∀ w : (UM lit).W,
    (∀ V t, orbit V ⊆ w.1.1 → w.2 ≤ t → (UM lit).force (orb lit V t) α) →
      (UM lit).force w α := by
  induction α with
  | prop a =>
      intro _ w h V hV
      exact h V w.2 (orbit_subset w.1.2.2 hV) (Nat.le_refl _) V (mem_orbit V)
  | falsePLL =>
      intro _ w h
      refine Set.eq_empty_of_forall_notMem fun V hV => ?_
      have h : orbit V = ∅ := h V w.2 (orbit_subset w.1.2.2 hV) (Nat.le_refl _)
      have := mem_orbit V
      rw [h] at this; exact this
  | and φ ψ ihφ ihψ => exact fun hα w h =>
      ⟨ihφ ⟨hα.1.1, hα.2.1⟩ w fun V t hV ht => (h V t hV ht).1,
       ihψ ⟨hα.1.2, hα.2.2⟩ w fun V t hV ht => (h V t hV ht).2⟩
  | or φ ψ => exact fun hα => hα.1.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hα w h u hu hφ
      exact ihψ ⟨hα.1.2, hα.2.2⟩ u fun V t hV ht =>
        h V t (hV.trans hu.1) (Nat.le_trans hu.2 ht) _ ((UM lit).refl_i _)
          ((UM lit).force_hered (w := u) ⟨hV, ht⟩ hφ)
  | somehow φ => exact fun hα => hα.2.elim

/-- A world inside an orbit is the orbit at some later time. -/
theorem inside_orbit {V : Exec S} {E : Set (Exec S)} (hE : TimeInvariant E)
    (hEV : E ⊆ orbit V) (hne : E.Nonempty) : ∃ m, ∀ t φ,
      (UM lit).force (wd lit E hE t) φ ↔ (UM lit).force (orb lit V (m + t)) φ := by
  classical
  have hex : ∃ m, shift V m ∈ E := by
    obtain ⟨U, hU⟩ := hne
    obtain ⟨m, rfl⟩ := hEV hU
    exact ⟨m, hU⟩
  refine ⟨Nat.find hex, fun t φ => ?_⟩
  rw [wd_force, wd_force]
  refine exists_congr fun d => ⟨?_, ?_⟩
  · rintro h _ ⟨x, rfl⟩
    have := h _ (hE _ (Nat.find_spec hex) x)
    rw [shift_shift, shift_shift] at this
    rw [shift_shift, show x + (Nat.find hex + t) = Nat.find hex + (x + t) by omega]
    exact this
  · intro h U hU
    obtain ⟨x, rfl⟩ := hEV hU
    have hx := Nat.find_min' hex hU
    have := h _ ⟨x - Nat.find hex, rfl⟩
    rw [shift_shift, show x - Nat.find hex + (Nat.find hex + t) = x + t by omega] at this
    rw [shift_shift]; exact this

theorem orb_shift (V : Exec S) (d t : Nat) (φ : PLLFormula) :
    (UM lit).force (orb lit (shift V d) t) φ ↔ (UM lit).force (orb lit V (d + t)) φ := by
  rw [wd_force, wd_force]
  refine exists_congr fun e => ⟨?_, ?_⟩
  · rintro h _ ⟨x, rfl⟩
    have := h _ ⟨x, rfl⟩
    rw [shift_shift, shift_shift] at this
    rw [shift_shift, show x + (d + t) = d + (x + t) by omega]; exact this
  · rintro h _ ⟨x, rfl⟩
    have := h _ ⟨x, rfl⟩
    rw [shift_shift] at this
    rw [shift_shift, shift_shift, show d + (x + t) = x + (d + t) by omega]; exact this

theorem orb_mono {V : Exec S} {t u : Nat} (h : t ≤ u) {φ : PLLFormula}
    (hφ : (UM lit).force (orb lit V t) φ) : (UM lit).force (orb lit V u) φ :=
  (UM lit).force_hered (w := orb lit V t) ⟨fun _ h => h, h⟩ hφ

theorem orb_linear (V : Exec S) (t : Nat) (φ ψ : PLLFormula) :
    (UM lit).force (orb lit V t) (.ifThen φ ψ) ∨ (UM lit).force (orb lit V t) (.ifThen ψ φ) := by
  classical
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  have key : ∀ φ ψ, ¬ (UM lit).force (orb lit V t) (.ifThen φ ψ) →
      ∃ n, (UM lit).force (orb lit V n) φ ∧ ¬ (UM lit).force (orb lit V n) ψ := by
    intro φ ψ h
    obtain ⟨u, h⟩ := not_forall.1 h
    obtain ⟨hu, h⟩ := Classical.not_imp.1 h
    obtain ⟨hφ, hψ⟩ := Classical.not_imp.1 h
    have hne : u.1.1.Nonempty := Set.nonempty_iff_ne_empty.2 fun e =>
      hψ ((UM lit).force_of_fallible (w := u) e)
    obtain ⟨m, hm⟩ := inside_orbit (lit := lit) u.1.2.2 hu.1 hne
    exact ⟨m + u.2, (hm u.2 φ).1 hφ, fun h => hψ ((hm u.2 ψ).2 h)⟩
  obtain ⟨n, hn, hn'⟩ := key _ _ h₁
  obtain ⟨k, hk, hk'⟩ := key _ _ h₂
  rcases Nat.le_total n k with h | h
  · exact hk' (orb_mono h hn)
  · exact hn' (orb_mono h hk)

theorem orb_std (V : Exec S) (t : Nat) (C : PLLFormula) :
    (UM lit).force (orb lit V t) (std C) := by
  classical
  intro u hu hC
  by_cases hne : u.1.1.Nonempty
  · obtain ⟨m, hm⟩ := inside_orbit (lit := lit) u.1.2.2 hu.1 hne
    have : ∃ v, (UM lit).Ri u v ∧ v.1.1.Nonempty ∧ (UM lit).force v C := by
      by_contra h
      refine hne.ne_empty (hC u ((UM lit).refl_i u) fun v hv hvC => ?_)
      by_contra hv0
      exact h ⟨v, hv, Set.nonempty_iff_ne_empty.2 hv0, hvC⟩
    obtain ⟨v, hv, hvne, hvC⟩ := this
    obtain ⟨n, hn⟩ := inside_orbit (lit := lit) v.1.2.2 (hv.1.trans hu.1) hvne
    have hvC := (hn v.2 C).1 hvC
    refine (somehow_iff C u).2 ⟨max u.2 (n + v.2), Nat.le_max_left _ _, (hm _ C).2 ?_⟩
    exact orb_mono (Nat.le_trans (Nat.le_max_right u.2 _) (Nat.le_add_left _ _)) hvC
  · exact (UM lit).force_of_fallible (Set.not_nonempty_iff_eq_empty.1 hne)

/-- If an `∨`-free formula holds at `(D, t)` for some `t ≥ s`, and at `(O, s)` for
every orbit `O ⊆ D`, then it holds at `(D, s)`. -/
theorem force_collapse (A : PLLFormula) : OrFree A → ∀ (w : (UM lit).W) (t : Nat), w.2 ≤ t →
    (UM lit).force (w.1, t) A →
    (∀ V x, orbit V ⊆ w.1.1 → w.2 ≤ x → (UM lit).force (orb lit V x) A) →
      (UM lit).force w A := by
  induction A with
  | prop a => exact fun _ w t _ _ h => flat_of_orbits (.prop a) ⟨trivial, trivial⟩ w h
  | falsePLL => exact fun _ w t _ _ h => flat_of_orbits .falsePLL ⟨trivial, trivial⟩ w h
  | and φ ψ ihφ ihψ => exact fun hA w t ht h₁ h₂ =>
      ⟨ihφ hA.1 w t ht h₁.1 fun V x hV hx => (h₂ V x hV hx).1,
       ihψ hA.2 w t ht h₁.2 fun V x hV hx => (h₂ V x hV hx).2⟩
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA w t ht h₁ h₂ u hu hφ
      refine ihψ hA.2 u (max t u.2) (Nat.le_max_right _ _) ?_ fun V x hV hx => ?_
      · exact h₁ (u.1, max t u.2) ⟨hu.1, Nat.le_max_left _ _⟩
          ((UM lit).force_hered (w := u) ⟨fun _ h => h, Nat.le_max_right _ _⟩ hφ)
      · exact h₂ V x (hV.trans hu.1) (Nat.le_trans hu.2 hx) _ ((UM lit).refl_i _)
          ((UM lit).force_hered (w := u) ⟨hV, hx⟩ hφ)
  | somehow φ ih =>
      intro hA w t ht h₁ _
      obtain ⟨x, hx, h⟩ := (somehow_iff φ _).1 h₁
      exact (somehow_iff φ w).2 ⟨x, Nat.le_trans ht hx, h⟩

/-! ### Sequences of executions -/

/-- The shifts of the executions `V n`, `n ∈ I`. -/
def shiftsOf (V : Nat → Exec S) (I : Set Nat) : Set (Exec S) :=
  {U | ∃ n ∈ I, U ∈ orbit (V n)}

theorem shiftsOf_inv (V : Nat → Exec S) (I : Set Nat) : TimeInvariant (shiftsOf V I) :=
  fun _ ⟨n, hn, h⟩ d => ⟨n, hn, orbit_inv _ _ h d⟩

/-- If an `∨`-free formula fails, it fails on the shifts of one sequence, chosen
inside any class `P` that every sequence meets along a subsequence. -/
theorem fails_on_sequence (P : ∀ E : Set (Exec S), TimeInvariant E → Prop)
    (hP : ∀ V : Nat → Exec S, ∃ I : Set Nat, I.Infinite ∧ P _ (shiftsOf_inv V I))
    (A : PLLFormula) : OrFree A → ∀ w : (UM lit).W, ¬ (UM lit).force w A →
      ∃ (E : Set (Exec S)) (hE : TimeInvariant E), P E hE ∧ E ⊆ w.1.1 ∧
        ¬ (UM lit).force (wd lit E hE w.2) A := by
  classical
  have single : ∀ (w : (UM lit).W) V, V ∈ w.1.1 → ∃ (E : Set (Exec S)) (hE : TimeInvariant E),
      P E hE ∧ E ⊆ w.1.1 ∧ V ∈ E := by
    intro w V hV
    obtain ⟨I, hI, hPI⟩ := hP fun _ => V
    obtain ⟨n, hn⟩ := hI.nonempty
    refine ⟨_, _, hPI, ?_, n, hn, mem_orbit V⟩
    rintro U ⟨_, _, hU⟩
    exact orbit_subset w.1.2.2 hV hU
  induction A with
  | prop a =>
      intro _ w h
      obtain ⟨V, h⟩ := not_forall.1 h
      obtain ⟨hV, h⟩ := Classical.not_imp.1 h
      obtain ⟨E, hE, hPE, hEw, hVE⟩ := single w V hV
      exact ⟨E, hE, hPE, hEw, fun h' => h (h' V hVE)⟩
  | falsePLL =>
      intro _ w h
      obtain ⟨V, hV⟩ := Set.nonempty_iff_ne_empty.2 h
      obtain ⟨E, hE, hPE, hEw, hVE⟩ := single w V hV
      refine ⟨E, hE, hPE, hEw, fun h' => ?_⟩
      have h' : E = ∅ := h'
      rw [h'] at hVE; exact hVE
  | and φ ψ ihφ ihψ =>
      intro hA w h
      by_cases h₁ : (UM lit).force w φ
      · obtain ⟨E, hE, hPE, hEw, h'⟩ := ihψ hA.2 w fun h₂ => h ⟨h₁, h₂⟩
        exact ⟨E, hE, hPE, hEw, fun h => h' h.2⟩
      · obtain ⟨E, hE, hPE, hEw, h'⟩ := ihφ hA.1 w h₁
        exact ⟨E, hE, hPE, hEw, fun h => h' h.1⟩
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA w h
      obtain ⟨u, h⟩ := not_forall.1 h
      obtain ⟨hu, h⟩ := Classical.not_imp.1 h
      obtain ⟨hφ, hψ⟩ := Classical.not_imp.1 h
      obtain ⟨E, hE, hPE, hEu, h'⟩ := ihψ hA.2 u hψ
      exact ⟨E, hE, hPE, hEu.trans hu.1, fun h => h' (h (wd lit E hE u.2) ⟨fun _ h => h, hu.2⟩
        ((UM lit).force_hered (w := u) ⟨hEu, Nat.le_refl _⟩ hφ))⟩
  | somehow φ ih =>
      intro hA w h
      by_contra hcon
      have hall : ∀ (E : Set (Exec S)) (hE : TimeInvariant E), P E hE → E ⊆ w.1.1 →
          (UM lit).force (wd lit E hE w.2) (.somehow φ) := fun E hE hPE hEw => by
        by_contra h'; exact hcon ⟨E, hE, hPE, hEw, h'⟩
      -- for each `n`, an orbit on which `φ` fails at some time after `n`
      have step : ∀ n : Nat, ∃ (V : Exec S) (x : Nat), V ∈ w.1.1 ∧ n ≤ x ∧
          ¬ (UM lit).force (orb lit V x) φ := by
        intro n
        have hn : ¬ (UM lit).force (w.1, w.2 + n) φ := fun h' =>
          h ((somehow_iff φ w).2 ⟨_, Nat.le_add_right _ _, h'⟩)
        obtain ⟨E, hE, hPE, hEw, hfail⟩ := ih hA _ hn
        obtain ⟨t, _, ht⟩ := (somehow_iff φ _).1 (hall E hE hPE hEw)
        by_contra hno
        refine hfail (force_collapse φ hA (wd lit E hE (w.2 + n)) (max (w.2 + n) t)
          (Nat.le_max_left _ _) ((UM lit).force_hered (w := (⟨E, Set.subset_univ _, hE⟩, t))
            ⟨fun _ h => h, Nat.le_max_right _ _⟩ ht) fun V x hV hx => ?_)
        by_contra h'
        exact hno ⟨V, x, hEw (hV (mem_orbit V)),
          Nat.le_trans (Nat.le_add_left _ _) hx, h'⟩
      choose V x hV hx hfail using step
      obtain ⟨I, hI, hPI⟩ := hP V
      have hsub : shiftsOf V I ⊆ w.1.1 := by
        rintro U ⟨n, _, hU⟩; exact orbit_subset w.1.2.2 (hV n) hU
      obtain ⟨t, _, ht⟩ := (somehow_iff φ _).1 (hall _ _ hPI hsub)
      obtain ⟨n, hn, htn⟩ := hI.exists_gt t
      exact hfail n ((UM lit).force_hered (w := (⟨_, Set.subset_univ _, shiftsOf_inv V I⟩, t))
        ⟨fun U hU => ⟨n, hn, hU⟩, Nat.le_trans (Nat.le_of_lt htn) (hx n)⟩ ht)

/-- Along a subsequence, either the delay from `α` to `β` is bounded, or it
tends to infinity. -/
theorem delay_dichotomy {α β : PLLFormula} (hα : Flat α) (hβ : Flat β) (V : Nat → Exec S) :
    ∃ I : Set Nat, I.Infinite ∧
      ((∀ t, (UM lit).force (wd lit _ (shiftsOf_inv V I) t)
          (.ifThen (.somehow α) (.somehow β))) ∨
       (∀ t, (UM lit).force (wd lit _ (shiftsOf_inv V I) t)
          (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)))) := by
  classical
  let G : Nat → Nat → Prop := fun n B => ∀ t,
    (UM lit).force (orb lit (V n) t) α → (UM lit).force (orb lit (V n) (t + B)) β
  by_cases hB : ∃ B, {n | G n B}.Infinite
  · obtain ⟨B, hB⟩ := hB
    refine ⟨_, hB, .inl fun t u hu hα' => ?_⟩
    obtain ⟨x, hx, h⟩ := (somehow_iff α u).1 hα'
    refine (somehow_iff β u).2 ⟨x + B, Nat.le_trans hx (Nat.le_add_right _ _),
      flat_of_orbits β hβ _ fun U y hU hy => ?_⟩
    obtain ⟨n, hn, d, rfl⟩ := hu.1 (hU (mem_orbit U))
    have h₁ : (UM lit).force (orb lit (shift (V n) d) x) α :=
      (UM lit).force_hered (w := (u.1, x)) ⟨hU, Nat.le_refl _⟩ h
    have h₂ := hn _ ((orb_shift _ _ _ _).1 h₁)
    rw [Nat.add_assoc] at h₂
    exact orb_mono hy ((orb_shift _ _ _ _).2 h₂)
  · have hfin : ∀ B, {n | G n B}.Finite := fun B => by
      by_contra h; exact hB ⟨B, h⟩
    refine ⟨{n | G n 0}ᶜ, (hfin 0).infinite_compl, .inr fun t u hu himp => ?_⟩
    have hev : ∀ n ∈ ({n | G n 0}ᶜ : Set Nat), ∃ r, (UM lit).force (orb lit (V n) r) α := by
      intro n hn
      by_contra h
      exact hn fun r hr => (h ⟨r, hr⟩).elim
    choose! r hr using hev
    -- the part of `u` where `α` holds already
    let F : Set (Exec S) := {U | U ∈ u.1.1 ∧ (UM lit).force (orb lit U u.2) α}
    have hF : TimeInvariant F := fun U hU d => ⟨u.1.2.2 U hU.1 d,
      (UM lit).force_hered (w := orb lit U u.2)
        ⟨orbit_subset (orbit_inv U) ⟨d, rfl⟩, Nat.le_refl _⟩ hU.2⟩
    have hFα : (UM lit).force (wd lit F hF u.2) α := flat_of_orbits α hα _ fun U y hU hy =>
      orb_mono hy (hU (mem_orbit U)).2
    obtain ⟨x, hx, hβ'⟩ := (somehow_iff β _).1 (himp (wd lit F hF u.2)
      ⟨fun _ h => h.1, Nat.le_refl _⟩ ((somehow_iff α _).2 ⟨u.2, Nat.le_refl _, hFα⟩))
    have hx : u.2 ≤ x := hx
    obtain ⟨R, hR⟩ := ((hfin (x - u.2)).image r).bddAbove
    refine (somehow_iff α u).2 ⟨max u.2 R, Nat.le_max_left _ _,
      flat_of_orbits α hα _ fun U y hU hy => ?_⟩
    have hUu : U ∈ u.1.1 := hU (mem_orbit U)
    obtain ⟨n, hn, d, rfl⟩ := hu.1 hUu
    by_cases hnow : (UM lit).force (orb lit (shift (V n) d) u.2) α
    · exact orb_mono (Nat.le_trans (Nat.le_max_left _ _) hy) hnow
    · have hG : G n (x - u.2) := by
        intro s hs
        have hds : d + u.2 ≤ s := by
          by_contra h'
          exact hnow ((orb_shift _ _ _ _).2 (orb_mono (by omega) hs))
        have hmem : shift (V n) (s - u.2) ∈ F := by
          refine ⟨?_, (orb_shift _ _ _ _).2 (by rwa [Nat.sub_add_cancel (by omega)])⟩
          have := u.1.2.2 _ hUu (s - u.2 - d)
          rwa [shift_shift, show d + (s - u.2 - d) = s - u.2 by omega] at this
        have h₁ : (UM lit).force (orb lit (shift (V n) (s - u.2)) x) β :=
          (UM lit).force_hered (w := (⟨F, Set.subset_univ _, hF⟩, x))
            ⟨orbit_subset hF hmem, Nat.le_refl _⟩ hβ'
        have h₂ := (orb_shift _ _ _ _).1 h₁
        rwa [show s - u.2 + x = s + (x - u.2) by omega] at h₂
      have hrR : r n ≤ R := hR ⟨n, hG, rfl⟩
      refine (orb_shift _ _ _ _).2 (orb_mono ?_ (hr n hn))
      have : max u.2 R ≤ y := hy
      omega

/-! ### Soundness -/

theorem cax_sound {φ : PLLFormula} (h : CAx φ) : ∀ w : (UM lit).W, (UM lit).force w φ := by
  classical
  induction h with
  | noFail => exact circuit_not_somehow_false
  | orDist φ ψ => exact circuit_somehow_or φ ψ
  | @split A φ ψ hA =>
      intro _ w _ h
      by_contra hcon
      obtain ⟨h₁, h₂⟩ := not_or.1 hcon
      -- bring a later world back to the time of `w`
      have back : ∀ χ, ¬ (UM lit).force w (.ifThen A χ) → ∃ v : (UM lit).W, v.1.1 ⊆ w.1.1 ∧
          v.2 = w.2 ∧ (UM lit).force v A ∧ ¬ (UM lit).force v χ := by
        intro χ h
        obtain ⟨u, h⟩ := not_forall.1 h
        obtain ⟨hu, h⟩ := Classical.not_imp.1 h
        obtain ⟨hA', hχ⟩ := Classical.not_imp.1 h
        have hut : w.2 ≤ u.2 := hu.2
        let E : Set (Exec S) := {U | ∃ V ∈ u.1.1, U = shift V (u.2 - w.2)}
        have hE : TimeInvariant E := by
          rintro _ ⟨V, hV, rfl⟩ d
          exact ⟨shift V d, u.1.2.2 V hV d, shift_comm V _ _⟩
        have e : ∀ φ, (UM lit).force (wd lit E hE w.2) φ ↔ (UM lit).force u φ := by
          intro φ
          rw [wd_force, circuit_force_iff]
          refine exists_congr fun d => ⟨fun h V hV => ?_, ?_⟩
          · have := h _ ⟨V, hV, rfl⟩
            rwa [shift_shift, Nat.sub_add_cancel hut] at this
          · rintro h _ ⟨V, hV, rfl⟩
            rw [shift_shift, Nat.sub_add_cancel hut]; exact h V hV
        refine ⟨wd lit E hE w.2, ?_, rfl, (e A).2 hA', fun h => hχ ((e χ).1 h)⟩
        rintro _ ⟨V, hV, rfl⟩
        exact hu.1 (u.1.2.2 V hV _)
      obtain ⟨v₁, hv₁, ht₁, hA₁, hφ⟩ := back φ h₁
      obtain ⟨v₂, hv₂, ht₂, hA₂, hψ⟩ := back ψ h₂
      let u : (UM lit).W := wd lit (v₁.1.1 ∪ v₂.1.1)
        (fun V hV d => hV.imp (fun h => v₁.1.2.2 V h d) fun h => v₂.1.2.2 V h d) w.2
      have hu := force_union (lit := lit) A hA v₁ v₂ u (fun _ h => h) (Nat.le_of_eq ht₁)
        (Nat.le_of_eq ht₂) hA₁ hA₂
      rcases h u ⟨Set.union_subset hv₁ hv₂, Nat.le_refl _⟩ hu with h | h
      · exact hφ ((UM lit).force_hered (w := u) ⟨Set.subset_union_left, Nat.le_of_eq ht₁.symm⟩ h)
      · exact hψ ((UM lit).force_hered (w := u) ⟨Set.subset_union_right, Nat.le_of_eq ht₂.symm⟩ h)
  | @linear α β D hα hβ hD =>
      intro _ w₀ _ h₁ w hw h₂
      have h₁ := (UM lit).force_hered hw h₁
      let E : PLLFormula → Set (Exec S) := fun χ =>
        {U | U ∈ w.1.1 ∧ (UM lit).force (orb lit U w.2) χ}
      have hE : ∀ χ, TimeInvariant (E χ) := fun χ U hU d => ⟨w.1.2.2 U hU.1 d,
        (UM lit).force_hered (w := orb lit U w.2)
          ⟨orbit_subset (orbit_inv U) ⟨d, rfl⟩, Nat.le_refl _⟩ hU.2⟩
      have hfl : ∀ χ, Flat χ → (UM lit).force (wd lit (E χ) (hE χ) w.2) χ := fun χ hχ =>
        flat_of_orbits χ hχ _ fun U y hU hy => orb_mono hy (hU (mem_orbit U)).2
      refine force_union (lit := lit) D hD (wd lit _ (hE (.ifThen α β)) w.2)
        (wd lit _ (hE (.ifThen β α)) w.2) w (fun V hV => ?_) (Nat.le_refl _) (Nat.le_refl _)
        (h₁ _ ⟨fun _ h => h.1, Nat.le_refl _⟩ (hfl _ ⟨⟨hα.1, hβ.1⟩, hα.2, hβ.2⟩))
        (h₂ _ ⟨fun _ h => h.1, Nat.le_refl _⟩ (hfl _ ⟨⟨hβ.1, hα.1⟩, hβ.2, hα.2⟩))
      exact (orb_linear V w.2 α β).imp (fun h => ⟨hV, h⟩) fun h => ⟨hV, h⟩
  | @delay α β D hα hβ hD =>
      intro _ w₀ _ h₁ w hw h₂
      have h₁ := (UM lit).force_hered hw h₁
      by_contra hcon
      obtain ⟨E, hE, hPE, hEw, hfail⟩ := fails_on_sequence (lit := lit)
        (fun E hE =>
          (∀ t, (UM lit).force (wd lit E hE t) (.ifThen (.somehow α) (.somehow β))) ∨
          (∀ t, (UM lit).force (wd lit E hE t)
            (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α))))
        (delay_dichotomy hα hβ) D hD w hcon
      rcases hPE with h | h
      · exact hfail (h₁ _ ⟨hEw, Nat.le_refl _⟩ (h w.2))
      · exact hfail (h₂ _ ⟨hEw, Nat.le_refl _⟩ (h w.2))
  | @wait A C D hA hC hD =>
      intro _ w₀ _ h₀ w₁ hw₁ h₁ w hw h₂
      have h₁ := (UM lit).force_hered hw h₁
      have h₀ := (UM lit).force_hered ((UM lit).trans_i hw₁ hw) h₀
      obtain ⟨t, ht, h₀⟩ := (somehow_iff A w).1 h₀
      exact force_collapse D hD w t ht (h₁ _ ⟨fun _ h => h, ht⟩ h₀) fun V x hV hx =>
        h₂ _ ⟨hV, hx⟩ (orb_std V x C)
  | @bounded α C hα hC =>
      intro _ w _ h
      exact flat_of_orbits α hα w fun V x hV hx => h _ ⟨hV, hx⟩ (orb_std V x C)

/-- **Soundness**: theorems are valid in all circuits. -/
theorem cirD_sound {φ : PLLFormula} (h : CirD ∅ φ) : UnboundedValid φ := by
  rw [unboundedValid_iff]
  intro S lit C w
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := h
  have := soundness p (UM lit) (wd lit w.1.1 w.1.2.2 w.2) fun χ hχ =>
    cax_sound ((hΔ χ hχ).resolve_left id) _
  exact (circuit_force_iff φ w).2 ((wd_force φ _ _).1 this)

end Sound

end PLLND.Circuits

#axioms_within PLLND.Circuits.unboundedValid_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.delay_dichotomy [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.cax_sound [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.cirD_sound [propext, Classical.choice, Quot.sound]
