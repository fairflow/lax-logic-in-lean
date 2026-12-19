import LaxLogic.PLL.Semantics.Circuits

/-!
# What `◯` adds on circuits (F&M 1997, §7.2)

* `circuitValid_iff`: the refinement semantics the paper states without proof.
  `◯M` is solved by a delay together with a solution of `M`.  `prop_7_4` and
  `prop_7_5` follow.
* `somehow_atom_iff`, `notnot_atom_iff`: `◯A` is `∃ t ∀ V`, `¬¬A` is `∀ V ∃ t`.
* `somehow_eliminable`: with finitely many executions, every formula is
  equivalent to a `◯`-free one.
* `somehow_not_definable`: if a step can come arbitrarily late, `◯A` is
  equivalent to no `◯`-free formula.
* `circuit_not_somehow_false`, `circuit_somehow_or`, `unitDelay_refutes`: of the
  three schemas of Figure 3, circuits validate two and refute the third.
* `somehow_iff_notnot`: if `Rₘ = Rᵢ` and no world is fallible, `◯` is `¬¬`.
-/

open PLLFormula

namespace PLLND.Circuits

/-! ## 1. Solutions with delays -/

/-- Possible solutions: as for singleton problems, but `◯M` takes a delay. -/
def LSol : PLLFormula → Type
  | .prop _ => Unit
  | .falsePLL => Unit
  | .and φ ψ => LSol φ × LSol ψ
  | .or φ ψ => LSol φ ⊕ LSol ψ
  | .ifThen φ ψ => LSol φ → LSol ψ
  | .somehow φ => Nat × LSol φ

/-- `d` solves `φ` for the execution `V`. -/
def LSolves {S : Type} (lit : Reading S) : (φ : PLLFormula) → LSol φ → Exec S → Prop
  | .prop q, _, V => ∀ x, V (lit q).1 x = (lit q).2
  | .falsePLL, _, _ => False
  | .and φ ψ, d, V => LSolves lit φ d.1 V ∧ LSolves lit ψ d.2 V
  | .or φ _, .inl d, V => LSolves lit φ d V
  | .or _ ψ, .inr d, V => LSolves lit ψ d V
  | .ifThen φ ψ, f, V => ∀ t d, LSolves lit φ d (shift V t) → LSolves lit ψ (f d) (shift V t)
  | .somehow φ, d, V => LSolves lit φ d.2 (shift V d.1)

theorem shift_shift {S : Type} (V : Exec S) (s t : Nat) :
    shift (shift V s) t = shift V (s + t) := by
  funext a x
  show V a (x + t + s) = V a (x + (s + t))
  congr 1; omega

theorem shift_comm {S : Type} (V : Exec S) (s t : Nat) :
    shift (shift V s) t = shift (shift V t) s := by
  rw [shift_shift, shift_shift, Nat.add_comm]

theorem lsolves_shift {S : Type} {lit : Reading S} (φ : PLLFormula) :
    ∀ d (V : Exec S) t, LSolves lit φ d V → LSolves lit φ d (shift V t) := by
  induction φ with
  | prop q => exact fun _ V t h x => h (x + t)
  | falsePLL => exact fun _ _ _ h => h
  | and φ ψ ihφ ihψ => exact fun d V t h => ⟨ihφ _ V t h.1, ihψ _ V t h.2⟩
  | or φ ψ ihφ ihψ =>
      rintro (d | d) V t h
      · exact ihφ d V t h
      · exact ihψ d V t h
  | ifThen φ ψ ihφ ihψ =>
      intro f V t h u d hd
      rw [shift_shift] at hd ⊢
      exact h _ d hd
  | somehow φ ih =>
      intro d V t h
      show LSolves lit φ d.2 (shift (shift V t) d.1)
      rw [shift_comm]
      exact ih _ _ t h

theorem lsol_nonempty : ∀ φ, Nonempty (LSol φ)
  | .prop _ => ⟨()⟩
  | .falsePLL => ⟨()⟩
  | .and φ ψ => (lsol_nonempty φ).elim fun x => (lsol_nonempty ψ).elim fun y => ⟨(x, y)⟩
  | .or φ _ => (lsol_nonempty φ).elim fun x => ⟨.inl x⟩
  | .ifThen _ ψ => (lsol_nonempty ψ).elim fun y => ⟨fun _ => y⟩
  | .somehow φ => (lsol_nonempty φ).elim fun x => ⟨(0, x)⟩

/-- **Refinement semantics.**  `M` holds at `(D, s)` iff one solution, delays
included, works for every execution in `D`, from time `s`. -/
theorem circuit_force_iff {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (φ : PLLFormula) : ∀ w : (circuitModel lit C).W,
    (circuitModel lit C).force w φ ↔
      ∃ d : LSol φ, ∀ V ∈ w.1.1, LSolves lit φ d (shift V w.2) := by
  classical
  induction φ with
  | prop q =>
      intro w
      constructor
      · exact fun h => ⟨(), fun V hV x => h V hV (x + w.2) (Nat.le_add_left _ _)⟩
      · rintro ⟨_, h⟩ V hV x hx
        have := h V hV (x - w.2)
        simpa [shift, Nat.sub_add_cancel hx] using this
  | falsePLL =>
      intro w
      constructor
      · intro h
        have h : w.1.1 = ∅ := h
        exact ⟨(), fun V hV => by rw [h] at hV; exact hV⟩
      · exact fun ⟨_, h⟩ => Set.eq_empty_of_forall_notMem fun V hV => h V hV
  | and φ ψ ihφ ihψ =>
      intro w
      constructor
      · rintro ⟨h₁, h₂⟩
        obtain ⟨d, hd⟩ := (ihφ w).1 h₁
        obtain ⟨e, he⟩ := (ihψ w).1 h₂
        exact ⟨(d, e), fun V hV => ⟨hd V hV, he V hV⟩⟩
      · rintro ⟨d, hd⟩
        exact ⟨(ihφ w).2 ⟨d.1, fun V hV => (hd V hV).1⟩,
          (ihψ w).2 ⟨d.2, fun V hV => (hd V hV).2⟩⟩
  | or φ ψ ihφ ihψ =>
      intro w
      constructor
      · rintro (h | h)
        · obtain ⟨d, hd⟩ := (ihφ w).1 h
          exact ⟨.inl d, hd⟩
        · obtain ⟨d, hd⟩ := (ihψ w).1 h
          exact ⟨.inr d, hd⟩
      · rintro ⟨d | d, hd⟩
        · exact .inl ((ihφ w).2 ⟨d, hd⟩)
        · exact .inr ((ihψ w).2 ⟨d, hd⟩)
  | ifThen φ ψ ihφ ihψ =>
      rintro ⟨⟨D, hDC, hD⟩, s⟩
      constructor
      · intro h
        have key : ∀ d : LSol φ, ∃ e : LSol ψ, ∀ V ∈ D,
            LSolves lit φ d (shift V s) → LSolves lit ψ e (shift V s) := fun d => by
          let E : Set (Exec S) := {V | V ∈ D ∧ LSolves lit φ d (shift V s)}
          have hE : TimeInvariant E := fun V hV t =>
            ⟨hD V hV.1 t, by rw [shift_comm]; exact lsolves_shift φ _ _ t hV.2⟩
          let v : (circuitModel lit C).W := (⟨E, fun _ hV => hDC hV.1, hE⟩, s)
          obtain ⟨e, he⟩ := (ihψ v).1
            (h v ⟨fun _ hV => hV.1, Nat.le_refl _⟩ ((ihφ v).2 ⟨d, fun _ hV => hV.2⟩))
          exact ⟨e, fun V hV hd => he V ⟨hV, hd⟩⟩
        choose f hf using key
        refine ⟨f, fun V hV t d hd => ?_⟩
        have hd : LSolves lit φ d (shift (shift V s) t) := hd
        show LSolves lit ψ (f d) (shift (shift V s) t)
        rw [shift_comm] at hd ⊢
        exact hf d _ (hD V hV t) hd
      · rintro ⟨f, hf⟩ ⟨⟨E, hEC, hE⟩, t⟩ ⟨hED, hst⟩ hφ
        obtain ⟨d, hd⟩ := (ihφ _).1 hφ
        refine (ihψ _).2 ⟨f d, fun V hV => ?_⟩
        have h₁ := hf V (hED hV) (t - s) d
        have hst : s ≤ t := hst
        have e : shift (shift V s) (t - s) = shift V t := by
          rw [shift_shift, Nat.add_sub_cancel' hst]
        have h₁ : LSolves lit φ d (shift (shift V s) (t - s)) →
          LSolves lit ψ (f d) (shift (shift V s) (t - s)) := h₁
        rw [e] at h₁
        exact h₁ (hd V hV)
  | somehow φ ih =>
      rintro ⟨⟨D, hDC, hD⟩, s⟩
      constructor
      · intro h
        obtain ⟨⟨⟨E, hEC, hE⟩, t⟩, ⟨hED, hst⟩, hφ⟩ := h _ ((circuitModel lit C).refl_i _)
        obtain rfl : E = D := congrArg Subtype.val hED
        obtain ⟨d, hd⟩ := (ih _).1 hφ
        refine ⟨(t - s, d), fun V hV => ?_⟩
        have hst : s ≤ t := hst
        show LSolves lit φ d (shift (shift V s) (t - s))
        rw [shift_shift, Nat.add_sub_cancel' hst]
        exact hd V hV
      · rintro ⟨⟨δ, d⟩, hd⟩ ⟨⟨E, hEC, hE⟩, t⟩ ⟨hED, hst⟩
        refine ⟨(⟨E, hEC, hE⟩, t + δ), ⟨rfl, Nat.le_add_right _ _⟩, (ih _).2 ⟨d, fun V hV => ?_⟩⟩
        have h₁ : LSolves lit φ d (shift (shift V s) δ) := hd V (hED hV)
        have hst : s ≤ t := hst
        have h₂ := lsolves_shift φ _ _ (t - s) h₁
        rw [shift_shift, shift_shift, show s + (δ + (t - s)) = t + δ by omega] at h₂
        exact h₂

/-- The paper's form: `C ⊨ M` iff some `d ∈ ⟦M⟧` works for all `V ∈ C`. -/
theorem circuitValid_iff {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : TimeInvariant C) (φ : PLLFormula) :
    CircuitValid lit C φ ↔ ∃ d : LSol φ, ∀ V ∈ C, LSolves lit φ d V := by
  let w₀ : (circuitModel lit C).W := (⟨C, fun _ h => h, hC⟩, 0)
  constructor
  · exact fun h => (circuit_force_iff φ w₀).1 (h w₀)
  · exact fun h w => (circuitModel lit C).force_hered (w := w₀)
      ⟨w.1.2.1, Nat.zero_le _⟩ ((circuit_force_iff φ w₀).2 h)

/-- `A↓(V, t)`: from time `t` on, the atom `q` is true of `V`. -/
def Stable {S : Type} (lit : Reading S) (q : String) (V : Exec S) (t : Nat) : Prop :=
  ∀ x, t ≤ x → V (lit q).1 x = (lit q).2

theorem stable_iff {S : Type} {lit : Reading S} {q : String} {V : Exec S} {t : Nat} :
    Stable lit q V t ↔ ∀ x, shift V t (lit q).1 x = (lit q).2 :=
  ⟨fun h x => h _ (Nat.le_add_left _ _), fun h x hx => by
    simpa [shift, Nat.sub_add_cancel hx] using h (x - t)⟩

/-- **Proposition 7.4.**  `A ⊃ ◯B` is a transition with one delay for all
executions. -/
theorem prop_7_4 {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : TimeInvariant C) (p q : String) :
    CircuitValid lit C (.ifThen (.prop p) (.somehow (.prop q))) ↔
      ∃ d, ∀ V ∈ C, ∀ t, Stable lit p V t → Stable lit q V (t + d) := by
  rw [circuitValid_iff hC]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(f ()).1, fun V hV t hp => stable_iff.2 ?_⟩
    have := hf V hV t () (stable_iff.1 hp)
    rw [← shift_shift]; exact this
  · rintro ⟨d, hd⟩
    refine ⟨fun _ => (d, ()), fun V hV t _ hp => ?_⟩
    have := stable_iff.1 (hd V hV t (stable_iff.2 hp))
    rw [← shift_shift] at this; exact this

/-- **Proposition 7.5** (stated without proof in the paper). -/
theorem prop_7_5 {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : TimeInvariant C) (p₁ q₁ p₂ q₂ : String) :
    CircuitValid lit C (.ifThen (.ifThen (.prop p₁) (.somehow (.prop q₁)))
        (.ifThen (.prop p₂) (.somehow (.prop q₂)))) ↔
      ∃ f : Nat → Nat, ∀ V ∈ C, ∀ d,
        (∀ t, Stable lit p₁ V t → Stable lit q₁ V (t + d)) →
        (∀ t, Stable lit p₂ V t → Stable lit q₂ V (t + f d)) := by
  rw [circuitValid_iff hC]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun d => (g (fun _ => (d, ())) ()).1, fun V hV d h t hp => stable_iff.2 ?_⟩
    have := hg V hV 0 (fun _ => (d, ())) (fun u _ hu => ?_) t ()
      (by have := stable_iff.1 hp; exact this)
    · rw [← shift_shift]; exact this
    · have := stable_iff.1 (h u (stable_iff.2 hu))
      rw [← shift_shift] at this; exact this
  · rintro ⟨f, hf⟩
    refine ⟨fun g _ => (f (g ()).1, ()), fun V hV s g hg t _ hp => ?_⟩
    have := stable_iff.1 (hf (shift V s) (hC V hV s) (g ()).1 (fun u hu => stable_iff.2 ?_) t
      (stable_iff.2 hp))
    · rw [← shift_shift] at this; exact this
    · have := hg u () (stable_iff.1 hu)
      rw [← shift_shift]; exact this

/-! ## 2. Finitely many executions: `◯` is eliminable -/

/-- Circuit models are confluent: `◯M` at `(D, s)` is `M` at some later
`(D, t)`. -/
theorem somehow_iff {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (φ : PLLFormula) (w : (circuitModel lit C).W) :
    (circuitModel lit C).force w (.somehow φ) ↔
      ∃ t, w.2 ≤ t ∧ (circuitModel lit C).force (w.1, t) φ := by
  constructor
  · intro h
    obtain ⟨⟨E, t⟩, ⟨hE, ht⟩, hφ⟩ := h w ((circuitModel lit C).refl_i w)
    obtain rfl : E = w.1 := hE
    exact ⟨t, ht, hφ⟩
  · rintro ⟨t, ht, hφ⟩ v hv
    exact ⟨(v.1, max t v.2), ⟨rfl, Nat.le_max_right _ _⟩,
      (circuitModel lit C).force_hered (w := (w.1, t)) ⟨hv.1, Nat.le_max_left _ _⟩ hφ⟩

theorem finite_bound {α : Type} {s : Set α} (hs : s.Finite) {P : α → Nat → Prop}
    (mono : ∀ a m n, m ≤ n → P a m → P a n) (h : ∀ a ∈ s, ∃ n, P a n) :
    ∃ N, ∀ a ∈ s, P a N := by
  classical
  choose! f hf using h
  obtain ⟨N, hN⟩ := (hs.image f).bddAbove
  exact ⟨N, fun a ha => mono a _ _ (hN ⟨a, ha, rfl⟩) (hf a ha)⟩

/-- `◯A` is `∃ t ∀ V`: one bound for all executions. -/
theorem somehow_atom_iff {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (q : String) (w : (circuitModel lit C).W) :
    (circuitModel lit C).force w (.somehow (.prop q)) ↔
      ∃ n, ∀ V ∈ w.1.1, Stable lit q V n := by
  rw [somehow_iff]
  exact ⟨fun ⟨t, _, h⟩ => ⟨t, h⟩, fun ⟨n, h⟩ => ⟨max w.2 n, Nat.le_max_left _ _,
    fun V hV x hx => h V hV x (Nat.le_trans (Nat.le_max_right _ _) hx)⟩⟩

/-- `¬¬A` is `∀ V ∃ t`: every execution stabilises, in its own time. -/
theorem notnot_atom_iff {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (q : String) (w : (circuitModel lit C).W) :
    (circuitModel lit C).force w (notPLL (notPLL (.prop q))) ↔
      ∀ V ∈ w.1.1, ∃ n, Stable lit q V n := by
  classical
  constructor
  · intro h V hV
    by_contra hn
    let O : Set (Exec S) := {U | ∃ d, U = shift V d}
    have hO : TimeInvariant O := by
      rintro _ ⟨d, rfl⟩ t
      exact ⟨d + t, shift_shift V d t⟩
    have hOD : O ⊆ w.1.1 := by
      rintro _ ⟨d, rfl⟩; exact w.1.2.2 V hV d
    let v : (circuitModel lit C).W := (⟨O, fun _ hU => w.1.2.1 (hOD hU), hO⟩, w.2)
    have hv : O = ∅ := h v ⟨hOD, Nat.le_refl _⟩ fun u hu hq => by
      refine Set.eq_empty_of_forall_notMem fun U hU => ?_
      obtain ⟨d, rfl⟩ := hu.1 hU
      refine hn ⟨u.2 + d, fun x hx => ?_⟩
      have := hq _ hU (x - d) (by omega)
      simpa [shift, Nat.sub_add_cancel (show d ≤ x by omega)] using this
    have hmem : V ∈ O := ⟨0, rfl⟩
    rw [hv] at hmem; exact hmem
  · intro h v hv hn
    refine Set.eq_empty_of_forall_notMem fun V hV => ?_
    obtain ⟨n, hn'⟩ := h V (hv.1 hV)
    let O : Set (Exec S) := {U | U ∈ v.1.1 ∧ Stable lit q U n}
    have hO : TimeInvariant O := fun U hU t =>
      ⟨v.1.2.2 U hU.1 t, fun x hx => hU.2 (x + t) (by omega)⟩
    have hO' : O = ∅ := hn (⟨O, fun _ hU => v.1.2.1 hU.1, hO⟩, max n v.2)
      ⟨fun _ hU => hU.1, Nat.le_max_right _ _⟩
      (fun U hU x hx => hU.2 x (Nat.le_trans (Nat.le_max_left _ _) hx))
    have hmem : V ∈ O := ⟨hV, hn'⟩
    rw [hO'] at hmem; exact hmem

/-- For finitely many executions, `◯p` and `¬¬p` agree on atoms. -/
theorem somehow_atom_finite {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : C.Finite) (q : String) (w : (circuitModel lit C).W) :
    (circuitModel lit C).force w (.somehow (.prop q)) ↔
      (circuitModel lit C).force w (notPLL (notPLL (.prop q))) := by
  rw [somehow_atom_iff, notnot_atom_iff]
  exact ⟨fun ⟨n, h⟩ V hV => ⟨n, h V hV⟩, fun h =>
    finite_bound (hC.subset w.1.2.1) (P := fun V n => Stable lit q V n)
      (fun _ _ _ hmn h x hx => h x (Nat.le_trans hmn hx)) h⟩

/-- For finitely many executions, `◯` distributes over `⊃`. -/
theorem somehow_imp_finite {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : C.Finite) (φ ψ : PLLFormula) (w : (circuitModel lit C).W) :
    (circuitModel lit C).force w (.somehow (.ifThen φ ψ)) ↔
      (circuitModel lit C).force w (.ifThen (.somehow φ) (.somehow ψ)) := by
  classical
  rw [somehow_iff]
  constructor
  · rintro ⟨t, ht, h⟩ v hv hφ
    obtain ⟨u, hu, hφ⟩ := (somehow_iff φ v).1 hφ
    refine (somehow_iff ψ v).2 ⟨max t u, Nat.le_trans hu (Nat.le_max_right _ _), ?_⟩
    exact h (v.1, max t u) ⟨hv.1, Nat.le_max_left _ _⟩
      ((circuitModel lit C).force_hered (w := (v.1, u))
        ⟨fun _ h => h, Nat.le_max_right _ _⟩ hφ)
  · intro h
    let P : Set (Exec S) → Nat → Prop := fun E n =>
      ∀ hE : E ⊆ C ∧ TimeInvariant E, E ⊆ w.1.1 → ∀ t, n ≤ t → w.2 ≤ t →
        (circuitModel lit C).force (⟨E, hE⟩, t) φ → (circuitModel lit C).force (⟨E, hE⟩, t) ψ
    obtain ⟨N, hN⟩ := finite_bound hC.finite_subsets (P := P)
      (fun _ _ _ hmn h hE hD t ht => h hE hD t (Nat.le_trans hmn ht)) (fun E _ => by
        by_cases hex : ∃ (hE : E ⊆ C ∧ TimeInvariant E) (t : Nat), E ⊆ w.1.1 ∧ w.2 ≤ t ∧
            (circuitModel lit C).force (⟨E, hE⟩, t) φ
        · obtain ⟨hE, t, hD, ht, hφ⟩ := hex
          obtain ⟨n, _, hψ⟩ := (somehow_iff ψ _).1 (h (⟨E, hE⟩, w.2) ⟨hD, Nat.le_refl _⟩
            ((somehow_iff φ _).2 ⟨t, ht, hφ⟩))
          exact ⟨n, fun _ _ u hu _ _ => (circuitModel lit C).force_hered (w := (⟨E, hE⟩, n))
            ⟨fun _ h => h, hu⟩ hψ⟩
        · exact ⟨0, fun hE hD t _ ht hφ => (hex ⟨hE, t, hD, ht, hφ⟩).elim⟩)
    exact ⟨max w.2 N, Nat.le_max_left _ _, fun v hv hφ =>
      hN v.1.1 v.1.2.1 v.1.2 hv.1 v.2 (Nat.le_trans (Nat.le_max_right _ _) hv.2)
        (Nat.le_trans (Nat.le_max_left _ _) hv.2) hφ⟩

/-- Put `¬¬` on every atom and delete every `◯`. -/
def dnAtoms (φ : PLLFormula) : PLLFormula :=
  erase (subst (fun q => notPLL (notPLL (.prop q))) φ)

theorem somehow_finite {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : C.Finite) (φ : PLLFormula) : ∀ w : (circuitModel lit C).W,
    (circuitModel lit C).force w (.somehow φ) ↔
      (circuitModel lit C).force w (dnAtoms φ) := by
  induction φ with
  | prop q => exact somehow_atom_finite hC q
  | falsePLL =>
      exact fun w => (somehow_iff _ w).trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨w.2, Nat.le_refl _, h⟩⟩
  | and φ ψ ihφ ihψ =>
      intro w
      refine Iff.trans ?_ (and_congr (ihφ w) (ihψ w))
      rw [somehow_iff, somehow_iff, somehow_iff]
      constructor
      · exact fun ⟨t, ht, h₁, h₂⟩ => ⟨⟨t, ht, h₁⟩, ⟨t, ht, h₂⟩⟩
      · rintro ⟨⟨t, ht, h₁⟩, ⟨u, hu, h₂⟩⟩
        exact ⟨max t u, Nat.le_trans ht (Nat.le_max_left _ _),
          (circuitModel lit C).force_hered (w := (w.1, t)) ⟨fun _ h => h, Nat.le_max_left _ _⟩ h₁,
          (circuitModel lit C).force_hered (w := (w.1, u)) ⟨fun _ h => h, Nat.le_max_right _ _⟩ h₂⟩
  | or φ ψ ihφ ihψ =>
      intro w
      refine Iff.trans ?_ (or_congr (ihφ w) (ihψ w))
      rw [somehow_iff, somehow_iff, somehow_iff]
      constructor
      · rintro ⟨t, ht, h | h⟩
        · exact .inl ⟨t, ht, h⟩
        · exact .inr ⟨t, ht, h⟩
      · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
        · exact ⟨t, ht, .inl h⟩
        · exact ⟨t, ht, .inr h⟩
  | ifThen φ ψ ihφ ihψ =>
      exact fun w => (somehow_imp_finite hC φ ψ w).trans
        (forall_congr' fun v => imp_congr_right fun _ => imp_congr (ihφ v) (ihψ v))
  | somehow φ ih =>
      intro w
      refine Iff.trans ?_ (ih w)
      rw [somehow_iff, somehow_iff]
      constructor
      · rintro ⟨t, ht, h⟩
        obtain ⟨u, hu, h⟩ := (somehow_iff φ _).1 h
        exact ⟨u, Nat.le_trans ht hu, h⟩
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ht, (somehow_iff φ _).2 ⟨t, Nat.le_refl _, h⟩⟩

/-- Replace each outermost `◯M` by `dnAtoms M`. -/
def noCirc : PLLFormula → PLLFormula
  | .prop q => .prop q
  | .falsePLL => .falsePLL
  | .and φ ψ => .and (noCirc φ) (noCirc ψ)
  | .or φ ψ => .or (noCirc φ) (noCirc ψ)
  | .ifThen φ ψ => .ifThen (noCirc φ) (noCirc ψ)
  | .somehow φ => dnAtoms φ

theorem isIPL_noCirc : ∀ φ, isIPL (noCirc φ)
  | .prop _ => trivial
  | .falsePLL => trivial
  | .and φ ψ => ⟨isIPL_noCirc φ, isIPL_noCirc ψ⟩
  | .or φ ψ => ⟨isIPL_noCirc φ, isIPL_noCirc ψ⟩
  | .ifThen φ ψ => ⟨isIPL_noCirc φ, isIPL_noCirc ψ⟩
  | .somehow _ => isIPL_erase _

/-- **`◯` is eliminable when there are finitely many executions**, by one
translation for all such circuits. -/
theorem somehow_eliminable {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : C.Finite) (φ : PLLFormula) : ∀ w : (circuitModel lit C).W,
    (circuitModel lit C).force w φ ↔ (circuitModel lit C).force w (noCirc φ) := by
  induction φ with
  | prop q => exact fun _ => Iff.rfl
  | falsePLL => exact fun _ => Iff.rfl
  | and φ ψ ihφ ihψ => exact fun w => and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact fun w => or_congr (ihφ w) (ihψ w)
  | ifThen φ ψ ihφ ihψ =>
      intro w
      exact forall_congr' fun v => imp_congr_right fun _ => imp_congr (ihφ v) (ihψ v)
  | somehow φ _ => exact somehow_finite hC φ

/-! ## 3. Steps that can come arbitrarily late: `◯` is not definable -/

section Steps
variable {S : Type} (π : S → Bool)

/-- Every signal `a` takes its final value `π a` at time `n`. -/
def step (n : Nat) : Exec S := fun a t => if n ≤ t then π a else !π a

theorem shift_step (n d : Nat) : shift (step π n) d = step π (n - d) := by
  funext a t
  simp only [shift, step, show n ≤ t + d ↔ n - d ≤ t by omega]

/-- `step 0, step 1, step 2, …`: each stabilises, with no common bound. -/
def Steps : Set (Exec S) := {V | ∃ n, V = step π n}

variable {π} {lit : Reading S}

theorem step_le {n m : Nat} (a : S) (h : step π n = step π m) : n ≤ m := by
  by_contra hn
  have := congrFun (congrFun h a) m
  simp only [step, if_neg hn, Nat.le_refl, if_true] at this
  cases h : π a <;> rw [h] at this <;> cases this

theorem stable_step {q : String} {n t : Nat} :
    Stable lit q (step π n) t ↔ (lit q).2 = π (lit q).1 ∧ n ≤ t := by
  constructor
  · intro h
    have h₁ := h (max n t) (Nat.le_max_right _ _)
    have h₂ := h t (Nat.le_refl _)
    simp only [step, Nat.le_max_left, if_true] at h₁
    refine ⟨h₁.symm, ?_⟩
    by_contra hn
    simp only [step, if_neg hn, ← h₁] at h₂
    cases h : π (lit q).1 <;> rw [h] at h₂ <;> cases h₂
  · rintro ⟨h, hn⟩ x hx
    simp only [step, if_pos (Nat.le_trans hn hx), h]

/-- Truth of a `◯`-free formula at the final values. -/
def hi (T : String → Prop) : PLLFormula → Prop
  | .prop q => T q
  | .falsePLL => False
  | .and φ ψ => hi T φ ∧ hi T ψ
  | .or φ ψ => hi T φ ∨ hi T ψ
  | .ifThen φ ψ => hi T φ → hi T ψ
  | .somehow φ => hi T φ

/-- Truth at a world where no atom holds yet. -/
def lo (T : String → Prop) : PLLFormula → Prop
  | .prop _ => False
  | .falsePLL => False
  | .and φ ψ => lo T φ ∧ lo T ψ
  | .or φ ψ => lo T φ ∨ lo T ψ
  | .ifThen φ ψ => (lo T φ → lo T ψ) ∧ (hi T φ → hi T ψ)
  | .somehow φ => lo T φ

/-- Among the steps, a `◯`-free formula sees only whether all have happened. -/
theorem steps_circFree {C : Set (Exec S)} (φ : PLLFormula) : isIPL φ →
    ∀ w : (circuitModel lit C).W, w.1.1.Nonempty → w.1.1 ⊆ Steps π →
      ((∀ n, step π n ∈ w.1.1 → n ≤ w.2) →
        ((circuitModel lit C).force w φ ↔ hi (fun q => (lit q).2 = π (lit q).1) φ)) ∧
      ((¬ ∀ n, step π n ∈ w.1.1 → n ≤ w.2) →
        ((circuitModel lit C).force w φ ↔ lo (fun q => (lit q).2 = π (lit q).1) φ)) := by
  classical
  induction φ with
  | prop q =>
      intro _ w hw hS
      constructor
      · intro h
        constructor
        · intro hq
          obtain ⟨V, hV⟩ := hw
          obtain ⟨n, rfl⟩ := hS hV
          exact (stable_step.1 (hq _ hV)).1
        · intro hq V hV
          obtain ⟨n, rfl⟩ := hS hV
          exact stable_step.2 ⟨hq, h n hV⟩
      · intro h
        exact ⟨fun hq => h fun n hn => (stable_step.1 (hq _ hn)).2, fun h' => h'.elim⟩
  | falsePLL => exact fun _ w hw _ => ⟨fun _ => ⟨fun h => hw.ne_empty h, fun h => h.elim⟩,
      fun _ => ⟨fun h => hw.ne_empty h, fun h => h.elim⟩⟩
  | and φ ψ ihφ ihψ => exact fun hI w hw hS =>
      ⟨fun h => and_congr ((ihφ hI.1 w hw hS).1 h) ((ihψ hI.2 w hw hS).1 h),
       fun h => and_congr ((ihφ hI.1 w hw hS).2 h) ((ihψ hI.2 w hw hS).2 h)⟩
  | or φ ψ ihφ ihψ => exact fun hI w hw hS =>
      ⟨fun h => or_congr ((ihφ hI.1 w hw hS).1 h) ((ihψ hI.2 w hw hS).1 h),
       fun h => or_congr ((ihφ hI.1 w hw hS).2 h) ((ihψ hI.2 w hw hS).2 h)⟩
  | ifThen φ ψ ihφ ihψ =>
      intro hI w hw hS
      constructor
      · intro h
        constructor
        · exact fun hf hh => ((ihψ hI.2 w hw hS).1 h).1
            (hf w ((circuitModel lit C).refl_i w) (((ihφ hI.1 w hw hS).1 h).2 hh))
        · intro himp v hv hφ
          by_cases hne : v.1.1.Nonempty
          · have hSv := hv.1.trans hS
            have h' : ∀ n, step π n ∈ v.1.1 → n ≤ v.2 :=
              fun n hn => Nat.le_trans (h n (hv.1 hn)) hv.2
            exact ((ihψ hI.2 v hne hSv).1 h').2 (himp (((ihφ hI.1 v hne hSv).1 h').1 hφ))
          · exact (circuitModel lit C).force_of_fallible (Set.not_nonempty_iff_eq_empty.1 hne)
      · intro h
        constructor
        · intro hf
          refine ⟨fun hl => ((ihψ hI.2 w hw hS).2 h).1
            (hf w ((circuitModel lit C).refl_i w) (((ihφ hI.1 w hw hS).2 h).2 hl)), fun hh => ?_⟩
          -- `{step 0}` lies below every nonempty world
          obtain ⟨V, hV⟩ := hw
          obtain ⟨n, rfl⟩ := hS hV
          have h0 : step π 0 ∈ w.1.1 := by
            have := w.1.2.2 _ hV n
            rwa [shift_step, Nat.sub_self] at this
          let v : (circuitModel lit C).W := (⟨{step π 0}, by
            rintro _ rfl; exact w.1.2.1 h0, by
            rintro _ rfl d; rw [shift_step, Nat.zero_sub]; rfl⟩, w.2)
          have hne : v.1.1.Nonempty := ⟨_, rfl⟩
          have hSv : v.1.1 ⊆ Steps π := by rintro _ rfl; exact ⟨0, rfl⟩
          have h' : ∀ n, step π n ∈ v.1.1 → n ≤ v.2 := fun n hn =>
            Nat.le_trans (step_le (lit "").1 hn) (Nat.zero_le _)
          exact ((ihψ hI.2 v hne hSv).1 h').1 (hf v ⟨by rintro _ rfl; exact h0, Nat.le_refl _⟩
            (((ihφ hI.1 v hne hSv).1 h').2 hh))
        · rintro ⟨hl, hh⟩ v hv hφ
          by_cases hne : v.1.1.Nonempty
          · have hSv := hv.1.trans hS
            by_cases h' : ∀ n, step π n ∈ v.1.1 → n ≤ v.2
            · exact ((ihψ hI.2 v hne hSv).1 h').2 (hh (((ihφ hI.1 v hne hSv).1 h').1 hφ))
            · exact ((ihψ hI.2 v hne hSv).2 h').2 (hl (((ihφ hI.1 v hne hSv).2 h').1 hφ))
          · exact (circuitModel lit C).force_of_fallible (Set.not_nonempty_iff_eq_empty.1 hne)
  | somehow φ _ => exact fun h => h.elim

/-- The steps up to time `N`, at time 0. -/
def upTo {C : Set (Exec S)} (hC : Steps π ⊆ C) (N : Nat) : (circuitModel lit C).W :=
  (⟨{V | ∃ n, n ≤ N ∧ V = step π n}, fun _ ⟨n, _, h⟩ => hC ⟨n, h⟩, by
    rintro _ ⟨n, hn, rfl⟩ d
    exact ⟨n - d, Nat.le_trans (Nat.sub_le _ _) hn, shift_step π n d⟩⟩, 0)

/-- All the steps, at time 0. -/
def allSteps {C : Set (Exec S)} (hC : Steps π ⊆ C) : (circuitModel lit C).W :=
  (⟨Steps π, hC, by rintro _ ⟨n, rfl⟩ d; exact ⟨n - d, shift_step π n d⟩⟩, 0)

theorem allSteps_not_somehow {C : Set (Exec S)} (hC : Steps π ⊆ C) (p : String) :
    ¬ (circuitModel lit C).force (allSteps hC) (.somehow (.prop p)) := by
  intro h
  obtain ⟨t, h⟩ := (somehow_atom_iff _ _).1 h
  exact Nat.not_succ_le_self t (stable_step.1 (h _ ⟨t + 1, rfl⟩)).2

/-- **`◯A` is not definable.**  If the steps `step 0, step 1, …` are all
executions of `C`, then no `◯`-free formula, in any atoms, is equivalent to
`◯A` in `M(C)`. -/
theorem somehow_not_definable {C : Set (Exec S)} (hC : Steps π ⊆ C) (p : String)
    (hp : (lit p).2 = π (lit p).1) (ψ : PLLFormula) (hψ : isIPL ψ) :
    ¬ ∀ w, (circuitModel lit C).force w (.somehow (.prop p)) ↔
      (circuitModel lit C).force w ψ := by
  intro h
  have e₁ := (steps_circFree (π := π) ψ hψ (upTo (lit := lit) hC 1) ⟨_, 0, Nat.zero_le _, rfl⟩
    (fun _ ⟨n, _, e⟩ => ⟨n, e⟩)).2
    fun h => absurd (h 1 ⟨1, Nat.le_refl _, rfl⟩) (Nat.not_succ_le_self 0)
  have e₂ := (steps_circFree (π := π) ψ hψ (allSteps (lit := lit) hC) ⟨_, 0, rfl⟩
    (fun _ h => h)).2 fun h => absurd (h 1 ⟨1, rfl⟩) (Nat.not_succ_le_self 0)
  have h₁ : (circuitModel lit C).force (upTo hC 1) (.somehow (.prop p)) :=
    (somehow_atom_iff _ _).2 ⟨1, by rintro _ ⟨n, hn, rfl⟩; exact stable_step.2 ⟨hp, hn⟩⟩
  exact allSteps_not_somehow hC p ((h _).2 (e₂.2 (e₁.1 ((h _).1 h₁))))

/-- `¬¬A ⊃ ◯A` fails in such a circuit. -/
theorem notnot_somehow_fails {C : Set (Exec S)} (hC : Steps π ⊆ C) (p : String)
    (hp : (lit p).2 = π (lit p).1) :
    ¬ CircuitValid lit C (.ifThen (notPLL (notPLL (.prop p))) (.somehow (.prop p))) := by
  intro h
  refine allSteps_not_somehow hC p
    (h _ _ ((circuitModel lit C).refl_i _) ((notnot_atom_iff _ _).2 ?_))
  rintro _ ⟨n, rfl⟩
  exact ⟨n, stable_step.2 ⟨hp, Nat.le_refl _⟩⟩

end Steps

/-- The steps satisfy every transition specification `A ⊃ ◯B` with bound `δ`,
when `A` and `B` are statements about final values.  So the circuit "`B` follows
`A` within `δ`", with unconstrained input, is one of those above. -/
theorem steps_subset_transition {S : Type} {π : S → Bool} {lit : Reading S} {p q : String}
    (hq : (lit q).2 = π (lit q).1) (δ : Nat) :
    Steps π ⊆ {V | ∀ t, Stable lit p V t → Stable lit q V (t + δ)} := by
  rintro _ ⟨n, rfl⟩ t h
  exact stable_step.2 ⟨hq, Nat.le_trans (stable_step.1 h).2 (Nat.le_add_right _ _)⟩

/-- `¬¬A ⊃ ◯A` holds in every circuit with finitely many executions. -/
theorem notnot_somehow_finite {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : C.Finite) (p : String) :
    CircuitValid lit C (.ifThen (notPLL (notPLL (.prop p))) (.somehow (.prop p))) :=
  fun _ v _ h => (somehow_atom_finite hC p v).2 h

/-! ## 4. The three schemas of F&M Figure 3 -/

/-- `¬◯⊥` holds in every circuit. -/
theorem circuit_not_somehow_false {S : Type} {lit : Reading S} {C : Set (Exec S)} :
    CircuitValid lit C (notPLL (.somehow .falsePLL)) :=
  fun _ v _ h => ((somehow_iff _ v).1 h).elim fun _ h => h.2

/-- `◯(M ∨ N) ⊃ (◯M ∨ ◯N)` holds in every circuit. -/
theorem circuit_somehow_or {S : Type} {lit : Reading S} {C : Set (Exec S)} (φ ψ : PLLFormula) :
    CircuitValid lit C
      (.ifThen (.somehow (.or φ ψ)) (.or (.somehow φ) (.somehow ψ))) := by
  intro _ v _ h
  obtain ⟨t, ht, h | h⟩ := (somehow_iff _ v).1 h
  · exact .inl ((somehow_iff _ v).2 ⟨t, ht, h⟩)
  · exact .inr ((somehow_iff _ v).2 ⟨t, ht, h⟩)

/-- The unit delay: the output `false` repeats the input `true` one step later. -/
def unitDelay : Set (Exec Bool) := {V | ∀ t, V false (t + 1) = V true t}

/-- `"a"` says that the input is stable 1, every other constant that the output
is. -/
def delayLit : Reading Bool := fun q => (q == "a", true)

/-- The unit delay satisfies `a ⊃ ◯b`, hence `◯a ⊃ ◯b` … -/
theorem unitDelay_transition :
    CircuitValid delayLit unitDelay (.ifThen (.somehow (.prop "a")) (.somehow (.prop "b"))) := by
  intro _ v _ h
  obtain ⟨n, h⟩ := (somehow_atom_iff _ _).1 h
  refine (somehow_atom_iff _ _).2 ⟨n + 1, fun V hV x hx => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  exact (v.1.2.1 hV y).trans (h V hV y (by omega))

/-- … and refutes `(◯a ⊃ ◯b) ⊃ ◯(a ⊃ b)`. -/
theorem unitDelay_refutes :
    ¬ CircuitValid delayLit unitDelay
      (.ifThen (.ifThen (.somehow (.prop "a")) (.somehow (.prop "b")))
        (.somehow (.ifThen (.prop "a") (.prop "b")))) := by
  intro h
  have hinv : TimeInvariant unitDelay := fun V hV d t => by
    have := hV (t + d)
    show V false (t + 1 + d) = V true (t + d)
    rw [← this]; congr 1; omega
  let w₀ : (circuitModel delayLit unitDelay).W := (⟨unitDelay, fun _ h => h, hinv⟩, 0)
  obtain ⟨t, _, h⟩ := (somehow_iff _ _).1 (h w₀ w₀ ((circuitModel _ _).refl_i _)
    (fun v hv => unitDelay_transition w₀ v hv))
  -- the input rises at `t`, the output at `t + 1`
  let V : Exec Bool := fun a x => if a then decide (t ≤ x) else decide (t + 1 ≤ x)
  have hV : V ∈ unitDelay := fun x => by simp [V]
  let E : Set (Exec Bool) := {U | U ∈ unitDelay ∧ Stable delayLit "a" U t}
  have hE : TimeInvariant E := fun U hU d =>
    ⟨hinv U hU.1 d, fun x hx => hU.2 (x + d) (by omega)⟩
  have hb := h (⟨E, fun _ h => h.1, hE⟩, t) ⟨fun _ h => h.1, Nat.le_refl _⟩
    (fun U hU x hx => hU.2 x hx) V
    ⟨hV, fun x hx => decide_eq_true (show t ≤ x from hx)⟩ t (Nat.le_refl _)
  have hb : decide (t + 1 ≤ t) = true := hb
  exact Nat.not_succ_le_self t (of_decide_eq_true hb)

/-! ## 5. The second relation -/

/-- If `Rₘ = Rᵢ` and no world is fallible, `◯` is `¬¬`. -/
theorem somehow_iff_notnot (K : ConstraintModel) (hR : ∀ w v, K.Ri w v → K.Rm w v)
    (hF : ∀ w, w ∉ K.F) (φ : PLLFormula) (w : K.W) :
    K.force w (.somehow φ) ↔ K.force w (notPLL (notPLL φ)) := by
  classical
  constructor
  · intro h v hv hn
    obtain ⟨u, hu, hφ⟩ := h v hv
    exact (hF u (hn u (K.sub_mi hu) hφ)).elim
  · intro h v hv
    by_contra hn
    exact hF v (h v hv fun u hu hφ => (hn ⟨u, hR _ _ hu, hφ⟩).elim)

end PLLND.Circuits

#axioms_within PLLND.Circuits.circuit_force_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.circuitValid_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.prop_7_4 [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.prop_7_5 [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.somehow_atom_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.notnot_atom_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.somehow_atom_finite [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.somehow_imp_finite [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.somehow_finite [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.somehow_eliminable [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.somehow_not_definable [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.notnot_somehow_fails [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.steps_subset_transition [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.notnot_somehow_finite [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.circuit_not_somehow_false [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.circuit_somehow_or [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.unitDelay_transition [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.unitDelay_refutes [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.somehow_iff_notnot [propext, Classical.choice, Quot.sound]
