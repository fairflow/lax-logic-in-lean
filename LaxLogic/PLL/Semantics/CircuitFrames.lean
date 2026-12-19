import LaxLogic.PLL.Semantics.CircuitLogic
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Powerset

/-!
# Finite frames for the logic of circuits, and completeness

A *frame* is a `⊆`-chain `𝒞` of finite sets of atoms and a part `ℰ ⊆ 𝒞`.  Its
worlds are

* `(true, X)`, `X ∈ 𝒞`, *running*: the atoms in `X` hold, and what is still to
  come will come within a bounded time;
* `(false, X)`, `X ∈ ℰ`, *waiting*: the atoms in `X` hold, and nothing more will
  come within any bounded time.

`cirD_of_frames`: an `∨`-free formula true in all frames on its atoms is
derivable.
-/

open PLLFormula

namespace PLLND.Circuits

/-! ## 1. Frames -/

/-- Truth of a formula at a world `(m, X)`. -/
def Tr (𝒞 ℰ : Finset (Finset String)) : PLLFormula → Bool → Finset String → Prop
  | .prop p, _, X => p ∈ X
  | .falsePLL, _, _ => False
  | .and φ ψ, m, X => Tr 𝒞 ℰ φ m X ∧ Tr 𝒞 ℰ ψ m X
  | .or φ ψ, m, X => Tr 𝒞 ℰ φ m X ∨ Tr 𝒞 ℰ ψ m X
  | .ifThen φ ψ, m, X =>
      (∀ Y ∈ 𝒞, X ⊆ Y → Tr 𝒞 ℰ φ true Y → Tr 𝒞 ℰ ψ true Y) ∧
      (m = false → ∀ Y ∈ ℰ, X ⊆ Y → Tr 𝒞 ℰ φ false Y → Tr 𝒞 ℰ ψ false Y)
  | .somehow φ, m, X =>
      (m = true ∧ ∃ Y ∈ 𝒞, X ⊆ Y ∧ Tr 𝒞 ℰ φ true Y) ∨ (m = false ∧ Tr 𝒞 ℰ φ false X)

instance decTr (𝒞 ℰ : Finset (Finset String)) : ∀ φ m X, Decidable (Tr 𝒞 ℰ φ m X)
  | .prop p, _, X => inferInstanceAs (Decidable (p ∈ X))
  | .falsePLL, _, _ => inferInstanceAs (Decidable False)
  | .and φ ψ, m, X =>
      have := decTr 𝒞 ℰ φ m X; have := decTr 𝒞 ℰ ψ m X
      inferInstanceAs (Decidable (_ ∧ _))
  | .or φ ψ, m, X =>
      have := decTr 𝒞 ℰ φ m X; have := decTr 𝒞 ℰ ψ m X
      inferInstanceAs (Decidable (_ ∨ _))
  | .ifThen φ ψ, m, X =>
      have := decTr 𝒞 ℰ φ; have := decTr 𝒞 ℰ ψ
      inferInstanceAs (Decidable ((∀ Y ∈ 𝒞, X ⊆ Y → Tr 𝒞 ℰ φ true Y → Tr 𝒞 ℰ ψ true Y) ∧
        (m = false → ∀ Y ∈ ℰ, X ⊆ Y → Tr 𝒞 ℰ φ false Y → Tr 𝒞 ℰ ψ false Y)))
  | .somehow φ, m, X =>
      have := decTr 𝒞 ℰ φ
      inferInstanceAs (Decidable ((m = true ∧ ∃ Y ∈ 𝒞, X ⊆ Y ∧ Tr 𝒞 ℰ φ true Y) ∨
        (m = false ∧ Tr 𝒞 ℰ φ false X)))

/-- `𝒞` is a chain, and `ℰ ⊆ 𝒞`. -/
def IsFrame (𝒞 ℰ : Finset (Finset String)) : Prop :=
  (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ⊆ Y ∨ Y ⊆ X) ∧ ℰ ⊆ 𝒞

instance (𝒞 ℰ) : Decidable (IsFrame 𝒞 ℰ) := inferInstanceAs (Decidable (_ ∧ _))

/-- True at every world of the frame. -/
def TrueIn (𝒞 ℰ : Finset (Finset String)) (φ : PLLFormula) : Prop :=
  (∀ X ∈ 𝒞, Tr 𝒞 ℰ φ true X) ∧ (∀ X ∈ ℰ, Tr 𝒞 ℰ φ false X)

instance (𝒞 ℰ φ) : Decidable (TrueIn 𝒞 ℰ φ) := inferInstanceAs (Decidable (_ ∧ _))

/-- Truth persists: time passes, and waiting may turn into running. -/
theorem Tr.mono {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) (φ : PLLFormula) :
    ∀ {m n : Bool} {X Y : Finset String}, X ⊆ Y → Y ∈ 𝒞 → (m = true → n = true) →
      Tr 𝒞 ℰ φ m X → Tr 𝒞 ℰ φ n Y := by
  induction φ with
  | prop p => exact fun hXY _ _ h => hXY h
  | falsePLL => exact fun _ _ _ h => h
  | and φ ψ ihφ ihψ => exact fun hXY hY hm h => ⟨ihφ hXY hY hm h.1, ihψ hXY hY hm h.2⟩
  | or φ ψ ihφ ihψ => exact fun hXY hY hm h => h.imp (ihφ hXY hY hm) (ihψ hXY hY hm)
  | ifThen φ ψ =>
      intro m n X Y hXY _ hm h
      refine ⟨fun Z hZ hYZ => h.1 Z hZ (hXY.trans hYZ), fun hn Z hZ hYZ => h.2 ?_ Z hZ (hXY.trans hYZ)⟩
      cases m with
      | false => rfl
      | true => rw [hm rfl] at hn; cases hn
  | somehow φ ih =>
      rintro m n X Y hXY hY hm (⟨rfl, Z, hZ, hXZ, h⟩ | ⟨rfl, h⟩)
      · refine .inl ⟨hm rfl, ?_⟩
        rcases hF.1 Y hY Z hZ with h' | h'
        · exact ⟨Z, hZ, h', h⟩
        · exact ⟨Y, hY, fun _ h => h, ih h' hY id h⟩
      · cases n with
        | false => exact .inr ⟨rfl, ih hXY hY id h⟩
        | true => exact .inl ⟨rfl, Y, hY, fun _ h => h, ih hXY hY (fun _ => rfl) h⟩

/-! ## 2. Derivations from sets -/

namespace CirD
variable {Γ Γ' : Set PLLFormula} {A B C φ : PLLFormula}

theorem mono (h : Γ ⊆ Γ') : CirD Γ φ → CirD Γ' φ
  | ⟨Δ, hΔ, p⟩ => ⟨Δ, fun _ hχ => (hΔ _ hχ).imp_left fun hm => h hm, p⟩

theorem hyp (h : φ ∈ Γ) : CirD Γ φ :=
  ⟨[φ], fun _ hχ => .inl (List.mem_singleton.1 hχ ▸ h), ⟨.iden (List.mem_singleton.2 rfl)⟩⟩

theorem ax (h : CAx φ) : CirD Γ φ :=
  ⟨[φ], fun _ hχ => .inr (List.mem_singleton.1 hχ ▸ h), ⟨.iden (List.mem_singleton.2 rfl)⟩⟩

theorem mp : CirD Γ (.ifThen A B) → CirD Γ A → CirD Γ B
  | ⟨Δ, hΔ, ⟨p⟩⟩, ⟨Δ', hΔ', ⟨q⟩⟩ => ⟨Δ ++ Δ', fun χ hχ =>
      (List.mem_append.1 hχ).elim (hΔ χ) (hΔ' χ),
      ⟨.impElim (p.rename fun _ h => List.mem_append_left _ h)
        (q.rename fun _ h => List.mem_append_right _ h)⟩⟩

theorem ded : CirD (insert A Γ) B → CirD Γ (.ifThen A B)
  | ⟨Δ, hΔ, ⟨p⟩⟩ => by
      refine ⟨Δ.filter (· ≠ A), fun χ hχ => ?_, ⟨.impIntro (p.rename fun χ hχ => ?_)⟩⟩
      · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hχ
        exact (hΔ χ h₁).imp_left fun h => h.resolve_left (of_decide_eq_true h₂)
      · by_cases h : χ = A
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hχ, decide_eq_true h⟩)

theorem cut (h : CirD Γ A) (h' : CirD (insert A Γ) B) : CirD Γ B := (ded h').mp h

/-- Any PLL derivation from derivable premisses. -/
theorem nd : ∀ {Δ : List PLLFormula} {φ : PLLFormula}, LaxND Δ φ →
    (∀ χ ∈ Δ, CirD Γ χ) → CirD Γ φ
  | [], _, p, _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, ⟨p⟩⟩
  | χ :: _, _, p, h => (nd (.impIntro p) fun _ hχ => h _ (List.mem_cons_of_mem _ hχ)).mp
      (h χ (List.mem_cons_self ..))

theorem nd₁ (p : LaxND [A] φ) (h : CirD Γ A) : CirD Γ φ :=
  nd p fun _ hχ => List.mem_singleton.1 hχ ▸ h

theorem nd₂ (p : LaxND [A, B] φ) (h : CirD Γ A) (h' : CirD Γ B) : CirD Γ φ :=
  nd p fun χ hχ => by
    rcases List.mem_cons.1 hχ with rfl | hχ
    · exact h
    · exact List.mem_singleton.1 hχ ▸ h'

theorem and_intro (h : CirD Γ A) (h' : CirD Γ B) : CirD Γ (.and A B) :=
  nd₂ (.andIntro (.iden (by simp)) (.iden (by simp))) h h'
theorem and_left (h : CirD Γ (.and A B)) : CirD Γ A :=
  nd₁ (.andElim1 (ψ := B) (.iden (by simp))) h
theorem and_right (h : CirD Γ (.and A B)) : CirD Γ B :=
  nd₁ (.andElim2 (φ := A) (.iden (by simp))) h
theorem exfalso (h : CirD Γ .falsePLL) : CirD Γ A := nd₁ (.falsoElim _ (.iden (by simp))) h
theorem lax (h : CirD Γ A) : CirD Γ (.somehow A) := nd₁ (.laxIntro (.iden (by simp))) h
theorem bind (h : CirD Γ (.somehow A)) (h' : CirD (insert A Γ) (.somehow B)) :
    CirD Γ (.somehow B) :=
  nd₂ (.laxElim (.iden (φ := .somehow A) (by simp))
    (.impElim (.iden (φ := .ifThen A (.somehow B)) (by simp)) (.iden (by simp)))) h (ded h')
theorem self : CirD (insert A Γ) A := hyp (Set.mem_insert _ _)
theorem wk (h : CirD Γ B) : CirD (insert A Γ) B := mono (Set.subset_insert _ _) h

/-- `¬◯⊥`. -/
theorem noFail (h : CirD Γ (.somehow .falsePLL)) : CirD Γ .falsePLL := (ax .noFail).mp h

end CirD

/-! ## 3. Relatively maximal theories -/

/-- `W` is maximal among the sets that do not derive `δ`. -/
def Avoids (W : Set PLLFormula) (δ : PLLFormula) : Prop :=
  ¬ CirD W δ ∧ ∀ A, A ∉ W → CirD (insert A W) δ

theorem exists_avoids {T : Set PLLFormula} {δ : PLLFormula} (h : ¬ CirD T δ) :
    ∃ W, T ⊆ W ∧ Avoids W δ := by
  obtain ⟨W, hTW, hW⟩ := zorn_subset_nonempty {W | ¬ CirD W δ} (by
    intro c hc hch hne
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro ⟨Δ, hΔ, p⟩
    have : ∃ s ∈ c, ∀ χ ∈ Δ, χ ∈ s ∨ CAx χ := by
      clear p
      induction Δ with
      | nil => exact hne.elim fun s hs => ⟨s, hs, fun _ h => (List.not_mem_nil h).elim⟩
      | cons χ Δ ih =>
          obtain ⟨s, hs, h⟩ := ih fun χ hχ => hΔ χ (List.mem_cons_of_mem _ hχ)
          rcases hΔ χ (List.mem_cons_self ..) with ⟨t, ht, hχ⟩ | hχ
          · rcases hch.total hs ht with hst | hts
            · exact ⟨t, ht, fun ξ hξ => (List.mem_cons.1 hξ).elim (fun e => e ▸ .inl hχ)
                fun hξ => (h ξ hξ).imp_left fun h => hst h⟩
            · exact ⟨s, hs, fun ξ hξ => (List.mem_cons.1 hξ).elim (fun e => e ▸ .inl (hts hχ))
                (h ξ)⟩
          · exact ⟨s, hs, fun ξ hξ => (List.mem_cons.1 hξ).elim (fun e => e ▸ .inr hχ) (h ξ)⟩
    obtain ⟨s, hs, h⟩ := this
    exact hc hs ⟨Δ, h, p⟩) T h
  refine ⟨W, hTW, hW.prop, fun A hA => ?_⟩
  by_contra h
  exact hA (hW.le_of_ge h (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- The worlds: theories maximal for avoiding some `∨`-free formula. -/
def World (W : Set PLLFormula) : Prop := ∃ δ, OrFree δ ∧ Avoids W δ

/-- Every bound case: all that is to come comes within a bounded time. -/
def Running (W : Set PLLFormula) : Prop := ∀ C, OrFree C → std C ∈ W

/-- Nothing comes within a bounded time. -/
def Waiting (W : Set PLLFormula) : Prop := ∀ A, OrFree A → .somehow A ∈ W → A ∈ W

namespace World
variable {W : Set PLLFormula} {A B : PLLFormula}

theorem closed (hW : World W) (h : CirD W A) : A ∈ W := by
  obtain ⟨δ, _, h₁, h₂⟩ := hW
  by_contra hA
  exact h₁ (h.cut (h₂ A hA))

theorem mem_iff (hW : World W) : A ∈ W ↔ CirD W A := ⟨.hyp, hW.closed⟩

theorem mp (hW : World W) (h : .ifThen A B ∈ W) (h' : A ∈ W) : B ∈ W :=
  hW.closed ((CirD.hyp h).mp (.hyp h'))

theorem consistent (hW : World W) : PLLFormula.falsePLL ∉ W := by
  obtain ⟨δ, _, h₁, _⟩ := hW
  exact fun h => h₁ (CirD.hyp h).exfalso

theorem and_iff (hW : World W) : .and A B ∈ W ↔ A ∈ W ∧ B ∈ W :=
  ⟨fun h => ⟨hW.closed (CirD.hyp h).and_left, hW.closed (CirD.hyp h).and_right⟩,
   fun h => hW.closed (.and_intro (.hyp h.1) (.hyp h.2))⟩

theorem cases (hW : World W) (h : ∀ D, OrFree D → CirD W (byCases' A B D)) : A ∈ W ∨ B ∈ W := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := hW
  by_contra hcon
  obtain ⟨hA, hB⟩ := not_or.1 hcon
  exact h₁ (((h δ hδ).mp (.ded (h₂ A hA))).mp (.ded (h₂ B hB)))

theorem linear (hW : World W) (hA : Flat A) (hB : Flat B) :
    .ifThen A B ∈ W ∨ .ifThen B A ∈ W := hW.cases fun _ hD => .ax (.linear hA hB hD)

theorem running_or_waiting (hW : World W) : Running W ∨ Waiting W := by
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.1 hcon
  obtain ⟨C, h₁⟩ := not_forall.1 h₁
  obtain ⟨hC, h₁⟩ := Classical.not_imp.1 h₁
  obtain ⟨A, h₂⟩ := not_forall.1 h₂
  obtain ⟨hA, h₂⟩ := Classical.not_imp.1 h₂
  obtain ⟨hA', h₂⟩ := Classical.not_imp.1 h₂
  exact (hW.cases fun D hD => (CirD.ax (.wait hA hC hD)).mp (.hyp hA')).elim h₂ h₁

/-- If `A ⊃ B ∉ W`, some larger world contains `A` and avoids `B`. -/
theorem imp_counter (hW : World W) (hB : OrFree B) (h : .ifThen A B ∉ W) :
    ∃ U, World U ∧ W ⊆ U ∧ A ∈ U ∧ B ∉ U := by
  obtain ⟨U, hU, hU'⟩ := exists_avoids (T := insert A W) (δ := B)
    fun h' => h (hW.closed h'.ded)
  exact ⟨U, ⟨B, hB, hU'⟩, (Set.subset_insert _ _).trans hU, hU (Set.mem_insert _ _),
    fun h => hU'.1 (.hyp h)⟩

end World

/-! ## 4. Running worlds are determined by flat formulas -/

/-- Write `¬¬` for `◯`. -/
def nn : PLLFormula → PLLFormula
  | .prop p => .prop p
  | .falsePLL => .falsePLL
  | .and φ ψ => .and (nn φ) (nn ψ)
  | .or φ ψ => .or (nn φ) (nn ψ)
  | .ifThen φ ψ => .ifThen (nn φ) (nn ψ)
  | .somehow φ => notPLL (notPLL (nn φ))

theorem flat_nn : ∀ {φ}, OrFree φ → Flat (nn φ)
  | .prop _, _ => ⟨trivial, trivial⟩
  | .falsePLL, _ => ⟨trivial, trivial⟩
  | .and _ _, h => ⟨⟨(flat_nn h.1).1, (flat_nn h.2).1⟩, (flat_nn h.1).2, (flat_nn h.2).2⟩
  | .or _ _, h => h.elim
  | .ifThen _ _, h => ⟨⟨(flat_nn h.1).1, (flat_nn h.2).1⟩, (flat_nn h.1).2, (flat_nn h.2).2⟩
  | .somehow φ, h => ⟨⟨⟨(flat_nn (φ := φ) h).1, trivial⟩, trivial⟩,
      ⟨(flat_nn (φ := φ) h).2, trivial⟩, trivial⟩

theorem atoms_nn : ∀ φ, ∀ p ∈ atoms (nn φ), p ∈ atoms φ
  | .prop _, _, h => h
  | .falsePLL, _, h => h
  | .and φ ψ, p, h => List.mem_append.2 ((List.mem_append.1 h).imp (atoms_nn φ p) (atoms_nn ψ p))
  | .or φ ψ, p, h => List.mem_append.2 ((List.mem_append.1 h).imp (atoms_nn φ p) (atoms_nn ψ p))
  | .ifThen φ ψ, p, h =>
      List.mem_append.2 ((List.mem_append.1 h).imp (atoms_nn φ p) (atoms_nn ψ p))
  | .somehow φ, p, h => by
      simp only [nn, atoms, List.append_nil] at h
      exact atoms_nn φ p h

theorem nn_equiv {T : Set PLLFormula} (hT : ∀ C, OrFree C → CirD T (std C)) (A : PLLFormula) :
    OrFree A → CirD T (.ifThen A (nn A)) ∧ CirD T (.ifThen (nn A) A) := by
  induction A with
  | prop p => exact fun _ => ⟨.ded .self, .ded .self⟩
  | falsePLL => exact fun _ => ⟨.ded .self, .ded .self⟩
  | and φ ψ ihφ ihψ => exact fun hA =>
      ⟨.ded (.and_intro ((ihφ hA.1).1.wk.mp (.and_left .self))
         ((ihψ hA.2).1.wk.mp (.and_right .self))),
       .ded (.and_intro ((ihφ hA.1).2.wk.mp (.and_left .self))
         ((ihψ hA.2).2.wk.mp (.and_right .self)))⟩
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ => exact fun hA =>
      ⟨.ded (.ded ((ihψ hA.2).1.wk.wk.mp (CirD.self.wk.mp ((ihφ hA.1).2.wk.wk.mp .self)))),
       .ded (.ded ((ihψ hA.2).2.wk.wk.mp (CirD.self.wk.mp ((ihφ hA.1).1.wk.wk.mp .self))))⟩
  | somehow φ ih => exact fun hA =>
      ⟨.ded (.ded (.noFail (.bind (A := φ) CirD.self.wk
        (.lax (CirD.self.wk.mp ((ih hA).1.wk.wk.wk.mp .self)))))),
       .ded ((hT φ hA).wk.mp (.ded (CirD.self.wk.mp
        (.ded (CirD.self.wk.mp ((ih hA).2.wk.wk.wk.mp .self))))))⟩

theorem mem_nn {W : Set PLLFormula} (hW : World W) (hR : Running W) {A : PLLFormula}
    (hA : OrFree A) : A ∈ W ↔ nn A ∈ W :=
  have h := nn_equiv (fun C hC => .hyp (hR C hC)) A hA
  ⟨fun h' => hW.closed (h.1.mp (.hyp h')), fun h' => hW.closed (h.2.mp (.hyp h'))⟩

/-- Flat consequences need no boundedness assumptions. -/
theorem drop_std {T : Set PLLFormula} {α : PLLFormula} (hα : Flat α)
    (h : CirD (T ∪ {χ | ∃ C, OrFree C ∧ χ = std C}) α) : CirD T α := by
  obtain ⟨Δ, hΔ, p⟩ := h
  have : ∃ Cs : List PLLFormula, (∀ C ∈ Cs, OrFree C) ∧
      ∀ χ ∈ Δ, χ ∈ T ∪ {χ | ∃ C ∈ Cs, χ = std C} ∨ CAx χ := by
    clear p
    induction Δ with
    | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    | cons χ Δ ih =>
        obtain ⟨Cs, hCs, h⟩ := ih fun χ hχ => hΔ χ (List.mem_cons_of_mem _ hχ)
        rcases hΔ χ (List.mem_cons_self ..) with (hχ | ⟨C, hC, hχ⟩) | hχ
        · exact ⟨Cs, hCs, fun ξ hξ => (List.mem_cons.1 hξ).elim (fun e => e ▸ .inl (.inl hχ)) (h ξ)⟩
        · refine ⟨C :: Cs, fun D hD => (List.mem_cons.1 hD).elim (fun e => e ▸ hC) (hCs D),
            fun ξ hξ => ?_⟩
          rcases List.mem_cons.1 hξ with rfl | hξ
          · exact .inl (.inr ⟨C, List.mem_cons_self .., hχ⟩)
          · exact (h ξ hξ).imp_left fun h => h.imp id
              fun ⟨D, hD, e⟩ => ⟨D, List.mem_cons_of_mem _ hD, e⟩
        · exact ⟨Cs, hCs, fun ξ hξ => (List.mem_cons.1 hξ).elim (fun e => e ▸ .inr hχ) (h ξ)⟩
  obtain ⟨Cs, hCs, h⟩ := this
  have main : ∀ Cs : List PLLFormula, (∀ C ∈ Cs, OrFree C) →
      CirD (T ∪ {χ | ∃ C ∈ Cs, χ = std C}) α → CirD T α := by
    intro Cs
    induction Cs with
    | nil =>
        rintro - h
        refine h.mono (Set.union_subset (fun _ h => h) ?_)
        rintro _ ⟨_, h, _⟩
        exact (List.not_mem_nil h).elim
    | cons C Cs ih =>
        intro hCs h
        refine ih (fun D hD => hCs D (List.mem_cons_of_mem _ hD))
          ((CirD.ax (.bounded hα (hCs C (List.mem_cons_self ..)))).mp (.ded (h.mono ?_)))
        rintro χ (hχ | ⟨D, hD, rfl⟩)
        · exact .inr (.inl hχ)
        · rcases List.mem_cons.1 hD with rfl | hD
          · exact .inl rfl
          · exact .inr (.inr ⟨D, hD, rfl⟩)
  exact main Cs hCs ⟨Δ, h, p⟩

/-! ## 5. The frame of a world -/

section Canonical
variable (𝒱 : Finset String) (W₀ : Set PLLFormula)

/-- All atoms are in `𝒱`. -/
def Over (A : PLLFormula) : Prop := ∀ p ∈ atoms A, p ∈ 𝒱

open Classical in
/-- The atoms of `𝒱` that hold at `W`. -/
noncomputable def pts (W : Set PLLFormula) : Finset String := 𝒱.filter fun p => .prop p ∈ W

variable {𝒱 W₀}

theorem mem_pts {W : Set PLLFormula} {p : String} : p ∈ pts 𝒱 W ↔ p ∈ 𝒱 ∧ .prop p ∈ W := by
  classical exact Finset.mem_filter

theorem pts_mono {W U : Set PLLFormula} (h : W ⊆ U) : pts 𝒱 W ⊆ pts 𝒱 U :=
  fun _ hp => mem_pts.2 ⟨(mem_pts.1 hp).1, h (mem_pts.1 hp).2⟩

theorem flat_total (h₀ : World W₀) {U V : Set PLLFormula} (hU : World U) (hV : World V)
    (hU₀ : W₀ ⊆ U) (hV₀ : W₀ ⊆ V) :
    (∀ α, Flat α → α ∈ U → α ∈ V) ∨ (∀ α, Flat α → α ∈ V → α ∈ U) := by
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.1 hcon
  obtain ⟨α, h₁⟩ := not_forall.1 h₁
  obtain ⟨hα, h₁⟩ := Classical.not_imp.1 h₁
  obtain ⟨hαU, hαV⟩ := Classical.not_imp.1 h₁
  obtain ⟨β, h₂⟩ := not_forall.1 h₂
  obtain ⟨hβ, h₂⟩ := Classical.not_imp.1 h₂
  obtain ⟨hβV, hβU⟩ := Classical.not_imp.1 h₂
  rcases h₀.linear hα hβ with h | h
  · exact hβU (hU.mp (hU₀ h) hαU)
  · exact hαV (hV.mp (hV₀ h) hβV)

/-- The atoms that hold determine the flat formulas that hold. -/
theorem flat_mono (h₀ : World W₀) (β : PLLFormula) : Flat β → Over 𝒱 β →
    ∀ {U V : Set PLLFormula}, World U → World V → W₀ ⊆ U → W₀ ⊆ V →
      pts 𝒱 V ⊆ pts 𝒱 U → β ∈ V → β ∈ U := by
  induction β with
  | prop p => exact fun _ hp _ _ _ _ _ _ h hV =>
      (mem_pts.1 (h (mem_pts.2 ⟨hp p (List.mem_singleton.2 rfl), hV⟩))).2
  | falsePLL => exact fun _ _ _ _ _ hV _ _ _ h => (hV.consistent h).elim
  | and φ ψ ihφ ihψ =>
      intro hβ hp U V hU hV hU₀ hV₀ h hm
      exact hU.and_iff.2 ⟨
        ihφ ⟨hβ.1.1, hβ.2.1⟩ (fun p h => hp p (List.mem_append_left _ h)) hU hV hU₀ hV₀ h
          (hV.and_iff.1 hm).1,
        ihψ ⟨hβ.1.2, hβ.2.2⟩ (fun p h => hp p (List.mem_append_right _ h)) hU hV hU₀ hV₀ h
          (hV.and_iff.1 hm).2⟩
  | or φ ψ => exact fun hβ => hβ.1.elim
  | ifThen φ ψ _ ihψ =>
      intro hβ hp U V hU hV hU₀ hV₀ h hm
      by_contra hcon
      obtain ⟨U', hU', hUU', hφ, hψ⟩ := hU.imp_counter hβ.1.2 hcon
      rcases flat_total h₀ hU' hV (hU₀.trans hUU') hV₀ with ht | ht
      · refine hψ (ihψ ⟨hβ.1.2, hβ.2.2⟩ (fun p h => hp p (List.mem_append_right _ h)) hU' hV
          (hU₀.trans hUU') hV₀ (h.trans (pts_mono hUU')) (hV.mp hm (ht φ ⟨hβ.1.1, hβ.2.1⟩ hφ)))
      · exact hψ (hU'.mp (ht _ hβ hm) hφ)
  | somehow φ => exact fun hβ => hβ.2.elim

theorem pts_total (h₀ : World W₀) {U V : Set PLLFormula} (hU : World U) (hV : World V)
    (hU₀ : W₀ ⊆ U) (hV₀ : W₀ ⊆ V) : pts 𝒱 U ⊆ pts 𝒱 V ∨ pts 𝒱 V ⊆ pts 𝒱 U :=
  (flat_total h₀ hU hV hU₀ hV₀).imp
    (fun h _ hp => mem_pts.2 ⟨(mem_pts.1 hp).1, h _ ⟨trivial, trivial⟩ (mem_pts.1 hp).2⟩)
    (fun h _ hp => mem_pts.2 ⟨(mem_pts.1 hp).1, h _ ⟨trivial, trivial⟩ (mem_pts.1 hp).2⟩)

/-- For a world `U`, a flat `β ∉ U` such that the worlds avoiding `β` have no more
atoms than `U`.  Either `β = ⊥`, or `β` will come. -/
theorem cap (h₀ : World W₀) {U : Set PLLFormula} (hU : World U) :
    ∃ β, Flat β ∧ β ∉ U ∧ (β = .falsePLL ∨ notPLL (notPLL β) ∈ W₀) ∧
      ∀ U', World U' → W₀ ⊆ U' → β ∉ U' → pts 𝒱 U' ⊆ pts 𝒱 U := by
  classical
  have flat_atom : ∀ p, Flat (.prop p) := fun _ => ⟨trivial, trivial⟩
  have key : ∀ s : Finset String, s = ∅ ∨ ∃ q ∈ s, ∀ p ∈ s, .ifThen (.prop p) (.prop q) ∈ W₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact .inl rfl
    | insert a s _ ih =>
        refine .inr ?_
        rcases ih with rfl | ⟨q, hq, h⟩
        · refine ⟨a, Finset.mem_insert_self _ _, fun p hp => ?_⟩
          obtain rfl : p = a := by simpa using hp
          exact h₀.closed (.ded .self)
        · rcases h₀.linear (flat_atom a) (flat_atom q) with h' | h'
          · exact ⟨q, Finset.mem_insert_of_mem hq, fun p hp =>
              (Finset.mem_insert.1 hp).elim (fun e => e ▸ h') (h p)⟩
          · refine ⟨a, Finset.mem_insert_self _ _, fun p hp => ?_⟩
            rcases Finset.mem_insert.1 hp with rfl | hp
            · exact h₀.closed (.ded .self)
            · exact h₀.closed (.ded ((CirD.hyp h').wk.mp ((CirD.hyp (h p hp)).wk.mp .self)))
  have bot : (∀ p ∈ 𝒱 \ pts 𝒱 U, notPLL (.prop p) ∈ W₀) → ∃ β, Flat β ∧ β ∉ U ∧
      (β = .falsePLL ∨ notPLL (notPLL β) ∈ W₀) ∧
      ∀ U', World U' → W₀ ⊆ U' → β ∉ U' → pts 𝒱 U' ⊆ pts 𝒱 U := by
    refine fun h => ⟨.falsePLL, ⟨trivial, trivial⟩, hU.consistent, .inl rfl,
      fun U' hU' hU₀ _ p hp => ?_⟩
    by_contra hcon
    exact hU'.consistent (hU'.mp (hU₀ (h p (Finset.mem_sdiff.2 ⟨(mem_pts.1 hp).1, hcon⟩)))
      (mem_pts.1 hp).2)
  rcases key (𝒱 \ pts 𝒱 U) with h | ⟨q, hq, h⟩
  · exact bot fun p hp => by rw [h] at hp; exact absurd hp (Finset.notMem_empty p)
  · rcases h₀.linear (flat_atom q) (B := notPLL (.prop q)) ⟨⟨trivial, trivial⟩, trivial, trivial⟩ with h' | h'
    · refine bot fun p hp => h₀.closed (.ded ?_)
      have hq' : CirD (insert (.prop p) W₀) (.prop q) := (CirD.hyp (h p hp)).wk.mp .self
      exact ((CirD.hyp h').wk.mp hq').mp hq'
    · refine ⟨.prop q, flat_atom q, fun hqU => (Finset.mem_sdiff.1 hq).2
        (mem_pts.2 ⟨(Finset.mem_sdiff.1 hq).1, hqU⟩), .inr (h₀.closed (.ded ?_)),
        fun U' hU' hU₀ hqU' p hp => ?_⟩
      · exact CirD.self.mp ((CirD.hyp h').wk.mp .self)
      · by_contra hcon
        exact hqU' (hU'.mp (hU₀ (h p (Finset.mem_sdiff.2 ⟨(mem_pts.1 hp).1, hcon⟩)))
          (mem_pts.1 hp).2)

/-- Every world has the same atoms as some running world. -/
theorem exists_running (h₀ : World W₀) {W : Set PLLFormula} (hW : World W) (hW₀ : W₀ ⊆ W) :
    ∃ U, World U ∧ W ⊆ U ∧ Running U ∧ pts 𝒱 U = pts 𝒱 W := by
  obtain ⟨β, hβ, hβW, _, hcap⟩ := cap (𝒱 := 𝒱) h₀ hW
  obtain ⟨U, hU, hU'⟩ := exists_avoids
    (T := W ∪ {χ | ∃ C, OrFree C ∧ χ = std C}) (δ := β) fun h => hβW (hW.closed (drop_std hβ h))
  have hWU : W ⊆ U := Set.subset_union_left.trans hU
  have hUw : World U := ⟨β, hβ.1, hU'⟩
  exact ⟨U, hUw, hWU, fun C hC => hU (.inr ⟨C, hC, rfl⟩),
    (hcap U hUw (hW₀.trans hWU) fun h => hU'.1 (.hyp h)).antisymm (pts_mono hWU)⟩

/-- The conjunction of the atoms in a list. -/
def conj : List String → PLLFormula
  | [] => .ifThen .falsePLL .falsePLL
  | p :: l => .and (.prop p) (conj l)

theorem flat_conj : ∀ l, Flat (conj l)
  | [] => ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  | _ :: l => ⟨⟨trivial, (flat_conj l).1⟩, trivial, (flat_conj l).2⟩

theorem atoms_conj : ∀ l, ∀ p ∈ atoms (conj l), p ∈ l
  | [], _, h => h
  | _ :: l, p, h => (List.mem_append.1 h).elim
      (fun h => List.mem_singleton.1 h ▸ List.mem_cons_self ..)
      fun h => List.mem_cons_of_mem _ (atoms_conj l p h)

theorem conj_mem {W : Set PLLFormula} (hW : World W) :
    ∀ l, conj l ∈ W ↔ ∀ p ∈ l, PLLFormula.prop p ∈ W
  | [] => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => hW.closed (.ded .self)⟩
  | q :: l => by
      rw [conj, hW.and_iff, conj_mem hW l, List.forall_mem_cons]

/-- A waiting world above `W₀` with more atoms than `V` can be found above `V`. -/
theorem exists_waiting (h₀ : World W₀) {U V : Set PLLFormula} (hU : World U) (hV : World V)
    (hU₀ : W₀ ⊆ U) (hV₀ : W₀ ⊆ V) (hUw : Waiting U) (hVw : Waiting V)
    (h : pts 𝒱 V ⊆ pts 𝒱 U) :
    ∃ U', World U' ∧ V ⊆ U' ∧ Waiting U' ∧ pts 𝒱 U' = pts 𝒱 U := by
  by_cases heq : pts 𝒱 V = pts 𝒱 U
  · exact ⟨V, hV, fun _ h => h, hVw, heq⟩
  obtain ⟨p, hpU, hpV⟩ : ∃ p ∈ pts 𝒱 U, p ∉ pts 𝒱 V := by
    by_contra hcon
    refine heq (h.antisymm fun p hp => ?_)
    by_contra hpV; exact hcon ⟨p, hp, hpV⟩
  obtain ⟨β, hβ, hβU, hβ₀, hcap⟩ := cap (𝒱 := 𝒱) h₀ hU
  let ρ := conj (pts 𝒱 U).toList
  have hρ : Flat ρ := flat_conj _
  have hρ𝒱 : Over 𝒱 ρ := fun q hq => (mem_pts.1 (Finset.mem_toList.1 (atoms_conj _ q hq))).1
  have hρU : ρ ∈ U := (conj_mem hU _).2 fun q hq => (mem_pts.1 (Finset.mem_toList.1 hq)).2
  have up : ∀ U', World U' → ρ ∈ U' → pts 𝒱 U ⊆ pts 𝒱 U' := fun U' hU' hρ' q hq =>
    mem_pts.2 ⟨(mem_pts.1 hq).1, (conj_mem hU' _).1 hρ' q (Finset.mem_toList.2 hq)⟩
  rcases hβ₀ with rfl | hβ₀
  · -- nothing more will come: take a maximal consistent world
    have hno : notPLL ρ ∉ V := fun h' => hU.consistent (hU.mp (flat_mono (𝒱 := 𝒱) h₀ (notPLL ρ)
      ⟨⟨hρ.1, trivial⟩, hρ.2, trivial⟩ (fun q hq => hρ𝒱 q (by simpa [atoms] using hq))
      hU hV hU₀ hV₀ h h') hρU)
    obtain ⟨U', hU', hU''⟩ := exists_avoids (T := insert ρ V) (δ := .falsePLL)
      fun h' => hno (hV.closed h'.ded)
    have hUw' : World U' := ⟨.falsePLL, trivial, hU''⟩
    have hVU : V ⊆ U' := (Set.subset_insert _ _).trans hU'
    refine ⟨U', hUw', hVU, fun A hA hlax => ?_, (hcap U' hUw' (hV₀.trans hVU)
      hUw'.consistent).antisymm (up U' hUw' (hU' (Set.mem_insert _ _)))⟩
    by_contra hA'
    exact hU''.1 (.noFail (.bind (.hyp hlax) (.lax (hU''.2 A hA'))))
  · -- something more will come, but not within a bounded time
    have hno : .ifThen (.somehow ρ) (.somehow β) ∉ V := by
      intro hin
      rcases h₀.cases fun D hD => .ax (.delay hρ hβ hD) with h' | h'
      · exact hβU (hUw β hβ.1 (hU.mp (hU₀ h') (hU.closed (.lax (.hyp hρU)))))
      · have := hVw ρ hρ.1 (hV.mp (hV₀ h') hin)
        exact hpV (up V hV this hpU)
    obtain ⟨U', hUw', hVU, hρ', hβ'⟩ := hV.imp_counter (B := .somehow β) hβ.1 hno
    have hwait : Waiting U' := hUw'.running_or_waiting.resolve_left fun hR =>
      hβ' (hUw'.mp (hR β hβ.1) (hVU (hV₀ hβ₀)))
    exact ⟨U', hUw', hVU, hwait, (hcap U' hUw' (hV₀.trans hVU) fun h' =>
      hβ' (hUw'.closed (.lax (.hyp h')))).antisymm (up U' hUw' (hwait ρ hρ.1 hρ'))⟩

open Classical in
variable (𝒱 W₀) in
/-- The states of the worlds above `W₀`. -/
noncomputable def canC : Finset (Finset String) :=
  𝒱.powerset.filter fun X => ∃ W, World W ∧ W₀ ⊆ W ∧ pts 𝒱 W = X

open Classical in
variable (𝒱 W₀) in
/-- The states of the waiting worlds above `W₀`. -/
noncomputable def canE : Finset (Finset String) :=
  𝒱.powerset.filter fun X => ∃ W, World W ∧ W₀ ⊆ W ∧ Waiting W ∧ pts 𝒱 W = X

theorem pts_mem_powerset (W : Set PLLFormula) : pts 𝒱 W ∈ 𝒱.powerset :=
  Finset.mem_powerset.2 fun _ hp => (mem_pts.1 hp).1

theorem mem_canC {X : Finset String} :
    X ∈ canC 𝒱 W₀ ↔ ∃ W, World W ∧ W₀ ⊆ W ∧ pts 𝒱 W = X := by
  classical
  exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨by
    obtain ⟨W, _, _, rfl⟩ := h; exact pts_mem_powerset W, h⟩⟩

theorem mem_canE {X : Finset String} :
    X ∈ canE 𝒱 W₀ ↔ ∃ W, World W ∧ W₀ ⊆ W ∧ Waiting W ∧ pts 𝒱 W = X := by
  classical
  exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨by
    obtain ⟨W, _, _, _, rfl⟩ := h; exact pts_mem_powerset W, h⟩⟩

theorem can_isFrame (h₀ : World W₀) : IsFrame (canC 𝒱 W₀) (canE 𝒱 W₀) := by
  constructor
  · intro X hX Y hY
    obtain ⟨U, hU, hU₀, rfl⟩ := mem_canC.1 hX
    obtain ⟨V, hV, hV₀, rfl⟩ := mem_canC.1 hY
    exact pts_total h₀ hU hV hU₀ hV₀
  · intro X hX
    obtain ⟨W, hW, hW₀, _, rfl⟩ := mem_canE.1 hX
    exact mem_canC.2 ⟨W, hW, hW₀, rfl⟩

theorem over_nn {A : PLLFormula} (h : Over 𝒱 A) : Over 𝒱 (nn A) :=
  fun p hp => h p (atoms_nn A p hp)

/-- Truth lemma, running worlds. -/
theorem truth_running (h₀ : World W₀) (A : PLLFormula) : OrFree A → Over 𝒱 A →
    ∀ {U : Set PLLFormula}, World U → W₀ ⊆ U → Running U →
      (A ∈ U ↔ Tr (canC 𝒱 W₀) (canE 𝒱 W₀) A true (pts 𝒱 U)) := by
  have run : ∀ Y ∈ canC 𝒱 W₀, ∃ U, World U ∧ W₀ ⊆ U ∧ Running U ∧ pts 𝒱 U = Y := by
    intro Y hY
    obtain ⟨W, hW, hW₀, rfl⟩ := mem_canC.1 hY
    obtain ⟨U, hU, hWU, hR, h⟩ := exists_running (𝒱 := 𝒱) h₀ hW hW₀
    exact ⟨U, hU, hW₀.trans hWU, hR, h⟩
  induction A with
  | prop p => exact fun _ hp _ _ _ _ =>
      ⟨fun h => mem_pts.2 ⟨hp p (List.mem_singleton.2 rfl), h⟩, fun h => (mem_pts.1 h).2⟩
  | falsePLL => exact fun _ _ _ hU _ _ => ⟨fun h => hU.consistent h, fun h => h.elim⟩
  | and φ ψ ihφ ihψ =>
      intro hA hp _ hU hU₀ hR
      exact hU.and_iff.trans (and_congr (ihφ hA.1 (fun p h => hp p (List.mem_append_left _ h)) hU hU₀ hR)
        (ihψ hA.2 (fun p h => hp p (List.mem_append_right _ h)) hU hU₀ hR))
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA hp U hU hU₀ hR
      have ihφ := fun {U} => ihφ hA.1 (fun p h => hp p (List.mem_append_left _ h)) (U := U)
      have ihψ := fun {U} => ihψ hA.2 (fun p h => hp p (List.mem_append_right _ h)) (U := U)
      constructor
      · refine fun h => ⟨fun Y hY hUY hφ => ?_, fun h => Bool.noConfusion h⟩
        obtain ⟨V, hV, hV₀, hVR, rfl⟩ := run Y hY
        have h' : .ifThen φ ψ ∈ V := (mem_nn hV hVR hA).2 (flat_mono h₀ _ (flat_nn hA)
          (over_nn hp) hV hU hV₀ hU₀ hUY ((mem_nn hU hR hA).1 h))
        exact (ihψ hV hV₀ hVR).1 (hV.mp h' ((ihφ hV hV₀ hVR).2 hφ))
      · intro h
        by_contra hcon
        obtain ⟨V, hV, hUV, hφ, hψ⟩ := hU.imp_counter hA.2 hcon
        have hV₀ := hU₀.trans hUV
        have hVR : Running V := fun C hC => hUV (hR C hC)
        exact hψ ((ihψ hV hV₀ hVR).2 (h.1 _ (mem_canC.2 ⟨V, hV, hV₀, rfl⟩) (pts_mono hUV)
          ((ihφ hV hV₀ hVR).1 hφ)))
  | somehow φ ih =>
      intro hA hp U hU hU₀ hR
      have hA : OrFree φ := hA
      have ih := fun {U} => ih hA hp (U := U)
      constructor
      · intro h
        have hno : notPLL φ ∉ U := fun h' => hU.consistent (hU.closed (.noFail
          (.bind (.hyp h) (.lax ((CirD.hyp h').wk.mp .self)))))
        obtain ⟨V, hV, hUV, hφ, _⟩ := hU.imp_counter (B := .falsePLL) trivial hno
        have hV₀ := hU₀.trans hUV
        exact .inl ⟨rfl, _, mem_canC.2 ⟨V, hV, hV₀, rfl⟩, pts_mono hUV,
          (ih hV hV₀ fun C hC => hUV (hR C hC)).1 hφ⟩
      · rintro (⟨_, Y, hY, hUY, h⟩ | ⟨h, _⟩)
        · obtain ⟨V, hV, hV₀, hVR, rfl⟩ := run Y hY
          have hφV := (mem_nn hV hVR hA).1 ((ih hV hV₀ hVR).2 h)
          by_contra hcon
          have hno : .ifThen (notPLL φ) .falsePLL ∉ U := fun h' => hcon (hU.mp (hR φ hA) h')
          obtain ⟨U', hU', hUU', hφ', _⟩ := hU.imp_counter (B := .falsePLL) trivial hno
          have hR' : Running U' := fun C hC => hUU' (hR C hC)
          have hφU' : notPLL (nn φ) ∈ U' := (mem_nn hU' hR' (A := notPLL φ) ⟨hA, trivial⟩).1 hφ'
          rcases flat_total h₀ hV hU' hV₀ (hU₀.trans hUU') with ht | ht
          · exact hU'.consistent (hU'.mp hφU' (ht _ (flat_nn hA) hφV))
          · exact hV.consistent (hV.mp (ht (notPLL (nn φ))
              ⟨⟨(flat_nn hA).1, trivial⟩, (flat_nn hA).2, trivial⟩ hφU') hφV)
        · cases h

/-- Truth lemma, waiting worlds. -/
theorem truth_waiting (h₀ : World W₀) (A : PLLFormula) : OrFree A → Over 𝒱 A →
    ∀ {V : Set PLLFormula}, World V → W₀ ⊆ V → Waiting V →
      (A ∈ V ↔ Tr (canC 𝒱 W₀) (canE 𝒱 W₀) A false (pts 𝒱 V)) := by
  induction A with
  | prop p => exact fun _ hp _ _ _ _ =>
      ⟨fun h => mem_pts.2 ⟨hp p (List.mem_singleton.2 rfl), h⟩, fun h => (mem_pts.1 h).2⟩
  | falsePLL => exact fun _ _ _ hV _ _ => ⟨fun h => hV.consistent h, fun h => h.elim⟩
  | and φ ψ ihφ ihψ =>
      intro hA hp _ hV hV₀ hw
      exact hV.and_iff.trans (and_congr (ihφ hA.1 (fun p h => hp p (List.mem_append_left _ h)) hV hV₀ hw)
        (ihψ hA.2 (fun p h => hp p (List.mem_append_right _ h)) hV hV₀ hw))
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA hp V hV hV₀ hw
      have hpφ : Over 𝒱 φ := fun p h => hp p (List.mem_append_left _ h)
      have hpψ : Over 𝒱 ψ := fun p h => hp p (List.mem_append_right _ h)
      have ihφ := fun {U} => ihφ hA.1 hpφ (V := U)
      have ihψ := fun {U} => ihψ hA.2 hpψ (V := U)
      constructor
      · refine fun h => ⟨fun Y hY hVY hφ => ?_, fun _ Y hY hVY hφ => ?_⟩
        · obtain ⟨W, hW, hW₀, rfl⟩ := mem_canC.1 hY
          obtain ⟨U, hU, hWU, hR, e⟩ := exists_running (𝒱 := 𝒱) h₀ hW hW₀
          rw [← e] at hVY hφ ⊢
          have hU₀ := hW₀.trans hWU
          have hnn : nn (.ifThen φ ψ) ∈ V := hV.closed (drop_std (flat_nn hA)
            ((nn_equiv (fun C hC => .hyp (.inr ⟨C, hC, rfl⟩)) _ hA).1.mp (.hyp (.inl h))))
          have h' := (mem_nn hU hR hA).2
            (flat_mono h₀ _ (flat_nn hA) (over_nn hp) hU hV hU₀ hV₀ hVY hnn)
          exact (truth_running h₀ ψ hA.2 hpψ hU hU₀ hR).1
            (hU.mp h' ((truth_running h₀ φ hA.1 hpφ hU hU₀ hR).2 hφ))
        · obtain ⟨U, hU, hU₀, hUw, rfl⟩ := mem_canE.1 hY
          obtain ⟨U', hU', hVU', hw', e⟩ := exists_waiting h₀ hU hV hU₀ hV₀ hUw hw hVY
          rw [← e] at hφ ⊢
          have hU₀' := hV₀.trans hVU'
          exact (ihψ hU' hU₀' hw').1 (hU'.mp (hVU' h) ((ihφ hU' hU₀' hw').2 hφ))
      · intro h
        by_contra hcon
        obtain ⟨U, hU, hVU, hφ, hψ⟩ := hV.imp_counter hA.2 hcon
        have hU₀ := hV₀.trans hVU
        rcases hU.running_or_waiting with hR | hUw
        · exact hψ ((truth_running h₀ ψ hA.2 hpψ hU hU₀ hR).2
            (h.1 _ (mem_canC.2 ⟨U, hU, hU₀, rfl⟩) (pts_mono hVU)
              ((truth_running h₀ φ hA.1 hpφ hU hU₀ hR).1 hφ)))
        · exact hψ ((ihψ hU hU₀ hUw).2 (h.2 rfl _ (mem_canE.2 ⟨U, hU, hU₀, hUw, rfl⟩)
            (pts_mono hVU) ((ihφ hU hU₀ hUw).1 hφ)))
  | somehow φ ih =>
      intro hA hp V hV hV₀ hw
      refine (show _ ↔ _ from ⟨hw φ hA, fun h => hV.closed (.lax (.hyp h))⟩).trans
        ((ih hA hp hV hV₀ hw).trans ⟨fun h => .inr ⟨rfl, h⟩, ?_⟩)
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · cases h
      · exact h

end Canonical

/-- **Completeness for frames.**  An `∨`-free formula over `𝒱` that is true in all
frames on `𝒱` is derivable. -/
theorem cirD_of_frames {𝒱 : Finset String} {A : PLLFormula} (hA : OrFree A) (h𝒱 : Over 𝒱 A)
    (h : ∀ 𝒞 ⊆ 𝒱.powerset, ∀ ℰ ⊆ 𝒱.powerset, IsFrame 𝒞 ℰ → TrueIn 𝒞 ℰ A) : CirD ∅ A := by
  classical
  by_contra hcon
  obtain ⟨W, _, hW⟩ := exists_avoids hcon
  have hW' : World W := ⟨A, hA, hW⟩
  have hAW : A ∉ W := fun h => hW.1 (.hyp h)
  obtain ⟨h₁, h₂⟩ := h (canC 𝒱 W) (Finset.filter_subset _ _) (canE 𝒱 W)
    (Finset.filter_subset _ _) (can_isFrame hW')
  rcases hW'.running_or_waiting with hR | hw
  · exact hAW ((truth_running hW' A hA h𝒱 hW' (fun _ h => h) hR).2
      (h₁ _ (mem_canC.2 ⟨W, hW', fun _ h => h, rfl⟩)))
  · exact hAW ((truth_waiting hW' A hA h𝒱 hW' (fun _ h => h) hw).2
      (h₂ _ (mem_canE.2 ⟨W, hW', fun _ h => h, hw, rfl⟩)))

end PLLND.Circuits

#axioms_within PLLND.Circuits.truth_running [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.truth_waiting [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.cirD_of_frames [propext, Classical.choice, Quot.sound]
