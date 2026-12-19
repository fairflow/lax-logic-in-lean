import LaxLogic.PLL.PST.Complexity.Statements
import LaxLogic.PLL.PST.Results.Wait

/-!
# PST, stage 5, task 4: X2, the reduction of classical validity

2026-12-19.  Proofs of `NegTranslation` and `NegTranslationSize`
(`Complexity/Statements.lean`).  Textbook in substance (Glivenko; the
negative translation of Gödel and Gentzen); here for St, on frames.

* `tr_nnAtoms`: in a set of states with a largest member `T` (and waiting
  states below `T`), at every world whose state is below `T`, `φᴺ` holds iff
  `φ` is classically true under the valuation `T`.  By induction on `φ`, for
  every formula: `¬p` holds at a world below `T` iff `p ∉ T`, since `T` is a
  running world above every world; so `¬¬p` holds iff `p ∈ T`; the clauses
  for `∧`, `∨` are pointwise; for `↠` and `◯` the two sides are constant on
  the worlds below `T`, and `T` itself is a running world above every one.
* `trueIn_nnAtoms`: so `φᴺ` is true in every frame if `φ` is a tautology
  (a frame with a state has a largest one, by size; a frame without one is
  empty).
* `negTranslation_orFree`: for `∨`-free `φ` (`◯` allowed, read as the
  identity by `cval`), `StD ∅ φᴺ ↔ Tautology φ`.  Right to left: completeness
  for frames (`cirD_of_frames`), `cirD_iff`, `stComplete`.  Left to right:
  `stComplete`, soundness for frames (`trueIn_of_force`) at the frame with
  the single state `{p ∈ atoms φ | v p}` and no waiting state.
* `negTranslation : NegTranslation`: the case of `Flat φ`.
* `size_nnAtoms`: `size φᴺ = size φ + 4 · (number of atom occurrences)`;
  `negTranslationSize : NegTranslationSize`.

Choice enters through `stComplete`, `cirD_iff`, `cirD_of_frames` and
`trueIn_of_force` of the library; `tr_nnAtoms`, `cval_congr` and
`negTranslationSize` are within `[propext, Quot.sound]` (pinned below).
-/

open PLLFormula

namespace PLLND.PST.Complexity.Glivenko
open PLLND.Circuits PLLND.PST.Complexity

/-! ## 1. Classical values -/

/-- The value depends on the atoms only. -/
theorem cval_congr {v w : String → Bool} : ∀ φ : PLLFormula,
    (∀ p ∈ atoms φ, v p = w p) → cval v φ = cval w φ
  | .prop p, h => h p (List.mem_singleton.2 rfl)
  | .falsePLL, _ => rfl
  | .and φ ψ, h => by
      simp only [cval]
      rw [cval_congr φ fun p hp => h p (List.mem_append_left _ hp),
        cval_congr ψ fun p hp => h p (List.mem_append_right _ hp)]
  | .or φ ψ, h => by
      simp only [cval]
      rw [cval_congr φ fun p hp => h p (List.mem_append_left _ hp),
        cval_congr ψ fun p hp => h p (List.mem_append_right _ hp)]
  | .ifThen φ ψ, h => by
      simp only [cval]
      rw [cval_congr φ fun p hp => h p (List.mem_append_left _ hp),
        cval_congr ψ fun p hp => h p (List.mem_append_right _ hp)]
  | .somehow φ, h => cval_congr φ h

theorem bimp {a b : Bool} : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-! ## 2. The translation -/

theorem orFree_nnAtoms : ∀ {φ : PLLFormula}, OrFree φ → OrFree (nnAtoms φ)
  | .prop _, _ => ⟨⟨trivial, trivial⟩, trivial⟩
  | .falsePLL, _ => trivial
  | .and _ _, h => ⟨orFree_nnAtoms h.1, orFree_nnAtoms h.2⟩
  | .or _ _, h => h.elim
  | .ifThen _ _, h => ⟨orFree_nnAtoms h.1, orFree_nnAtoms h.2⟩
  | .somehow φ, h => orFree_nnAtoms (φ := φ) h

section Top
variable {𝒞 ℰ : Finset (Finset String)} {T : Finset String}

/-- `¬p` at a world below the top `T`. -/
theorem tr_not_prop (hT : T ∈ 𝒞) (h𝒞 : ∀ Y ∈ 𝒞, Y ⊆ T) (hℰ : ∀ Y ∈ ℰ, Y ⊆ T) (p : String)
    (m : Bool) {Y : Finset String} (hY : Y ⊆ T) :
    Tr 𝒞 ℰ (notPLL (.prop p)) m Y ↔ p ∉ T :=
  ⟨fun h => h.1 T hT hY,
   fun hp => ⟨fun Z hZ _ hpZ => hp (h𝒞 Z hZ hpZ), fun _ Z hZ _ hpZ => hp (hℰ Z hZ hpZ)⟩⟩

/-- **`φᴺ` is classical truth at the top.** -/
theorem tr_nnAtoms (hT : T ∈ 𝒞) (h𝒞 : ∀ Y ∈ 𝒞, Y ⊆ T) (hℰ : ∀ Y ∈ ℰ, Y ⊆ T) :
    ∀ (φ : PLLFormula) (m : Bool) (X : Finset String), X ⊆ T →
      (Tr 𝒞 ℰ (nnAtoms φ) m X ↔ cval (fun p => decide (p ∈ T)) φ = true) := by
  intro φ
  induction φ with
  | prop p =>
      intro m X hX
      show Tr 𝒞 ℰ (notPLL (notPLL (.prop p))) m X ↔ decide (p ∈ T) = true
      rw [decide_eq_true_iff]
      constructor
      · intro h
        by_contra hp
        exact h.1 T hT hX ((tr_not_prop hT h𝒞 hℰ p true (Finset.Subset.refl T)).2 hp)
      · intro hp
        exact ⟨fun Y hY _ h => (tr_not_prop hT h𝒞 hℰ p true (h𝒞 Y hY)).1 h hp,
          fun _ Y hY _ h => (tr_not_prop hT h𝒞 hℰ p false (hℰ Y hY)).1 h hp⟩
  | falsePLL =>
      intro m X _
      exact ⟨fun h => h.elim, fun h => Bool.noConfusion h⟩
  | and φ ψ ihφ ihψ =>
      intro m X hX
      show Tr 𝒞 ℰ (nnAtoms φ) m X ∧ Tr 𝒞 ℰ (nnAtoms ψ) m X ↔
        (cval (fun p => decide (p ∈ T)) φ && cval (fun p => decide (p ∈ T)) ψ) = true
      rw [Bool.and_eq_true, ihφ m X hX, ihψ m X hX]
  | or φ ψ ihφ ihψ =>
      intro m X hX
      show Tr 𝒞 ℰ (nnAtoms φ) m X ∨ Tr 𝒞 ℰ (nnAtoms ψ) m X ↔
        (cval (fun p => decide (p ∈ T)) φ || cval (fun p => decide (p ∈ T)) ψ) = true
      rw [Bool.or_eq_true, ihφ m X hX, ihψ m X hX]
  | ifThen φ ψ ihφ ihψ =>
      intro m X hX
      show ((∀ Y ∈ 𝒞, X ⊆ Y → Tr 𝒞 ℰ (nnAtoms φ) true Y → Tr 𝒞 ℰ (nnAtoms ψ) true Y) ∧
          (m = false → ∀ Y ∈ ℰ, X ⊆ Y → Tr 𝒞 ℰ (nnAtoms φ) false Y →
            Tr 𝒞 ℰ (nnAtoms ψ) false Y)) ↔
        (!cval (fun p => decide (p ∈ T)) φ || cval (fun p => decide (p ∈ T)) ψ) = true
      rw [bimp]
      constructor
      · intro h hφ
        exact (ihψ true T (Finset.Subset.refl T)).1
          (h.1 T hT hX ((ihφ true T (Finset.Subset.refl T)).2 hφ))
      · intro h
        exact ⟨fun Y hY _ hφ => (ihψ true Y (h𝒞 Y hY)).2 (h ((ihφ true Y (h𝒞 Y hY)).1 hφ)),
          fun _ Y hY _ hφ => (ihψ false Y (hℰ Y hY)).2 (h ((ihφ false Y (hℰ Y hY)).1 hφ))⟩
  | somehow φ ih =>
      intro m X hX
      show (m = true ∧ ∃ Y ∈ 𝒞, X ⊆ Y ∧ Tr 𝒞 ℰ (nnAtoms φ) true Y) ∨
          (m = false ∧ Tr 𝒞 ℰ (nnAtoms φ) false X) ↔
        cval (fun p => decide (p ∈ T)) φ = true
      constructor
      · rintro (⟨_, Y, hY, _, h⟩ | ⟨_, h⟩)
        · exact (ih true Y (h𝒞 Y hY)).1 h
        · exact (ih false X hX).1 h
      · intro h
        cases m with
        | true => exact .inl ⟨rfl, T, hT, hX, (ih true T (Finset.Subset.refl T)).2 h⟩
        | false => exact .inr ⟨rfl, (ih false X hX).2 h⟩

end Top

/-- A frame with a state has a largest one. -/
theorem exists_top {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) (hne : 𝒞.Nonempty) :
    ∃ T ∈ 𝒞, ∀ Y ∈ 𝒞, Y ⊆ T := by
  obtain ⟨T, hT, hmax⟩ := 𝒞.exists_max_image Finset.card hne
  refine ⟨T, hT, fun Y hY => ?_⟩
  rcases hF.1 Y hY T hT with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmax Y hY)).symm ▸ Finset.Subset.refl Y

/-- If `φ` is true under the valuation of every set of atoms, `φᴺ` is true in
every frame. -/
theorem trueIn_nnAtoms {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) {φ : PLLFormula}
    (h : ∀ T : Finset String, cval (fun p => decide (p ∈ T)) φ = true) :
    TrueIn 𝒞 ℰ (nnAtoms φ) := by
  by_cases hne : 𝒞.Nonempty
  · obtain ⟨T, hT, htop⟩ := exists_top hF hne
    have hℰ : ∀ Y ∈ ℰ, Y ⊆ T := fun Y hY => htop Y (hF.2 hY)
    exact ⟨fun X hX => (tr_nnAtoms hT htop hℰ φ true X (htop X hX)).2 (h T),
      fun X hX => (tr_nnAtoms hT htop hℰ φ false X (hℰ X hX)).2 (h T)⟩
  · have e := Finset.not_nonempty_iff_eq_empty.1 hne
    subst e
    exact ⟨fun X hX => absurd hX (Finset.notMem_empty X),
      fun X hX => absurd (hF.2 hX) (Finset.notMem_empty X)⟩

/-! ## 3. X2 -/

/-- **X2 for `∨`-free formulas**, `◯` allowed and read classically as the
identity. -/
theorem negTranslation_orFree {φ : PLLFormula} (hφ : OrFree φ) :
    StD ∅ (nnAtoms φ) ↔ Tautology φ := by
  constructor
  · intro hD v
    have hV : UnboundedValid (nnAtoms φ) := (PLLND.PST.Wait.stComplete (nnAtoms φ)).1 hD
    let S : Finset String := (atoms φ).toFinset.filter fun p => v p = true
    have hF : IsFrame {S} ∅ :=
      ⟨fun X hX Y hY => by
        rw [Finset.mem_singleton.1 hX, Finset.mem_singleton.1 hY]
        exact .inl (Finset.Subset.refl S), Finset.empty_subset _⟩
    have hT := trueIn_of_force (orFree_nnAtoms hφ)
      ((unboundedValid_iff _).1 hV _ pos Set.univ _) hF
    have h := (tr_nnAtoms (Finset.mem_singleton_self S)
      (fun Y hY => (Finset.mem_singleton.1 hY).symm ▸ Finset.Subset.refl Y)
      (fun Y hY => absurd hY (Finset.notMem_empty Y)) φ true S (Finset.Subset.refl S)).1
      (hT.1 S (Finset.mem_singleton_self S))
    rw [cval_congr φ (w := v) fun p hp => by
      simp only [S, Finset.mem_filter, List.mem_toFinset]
      cases v p <;> simp [hp]] at h
    exact h
  · intro h
    refine (PLLND.PST.Wait.stComplete (nnAtoms φ)).2 ((cirD_iff _).1
      (cirD_of_frames (𝒱 := (atoms (nnAtoms φ)).toFinset) (orFree_nnAtoms hφ)
        (fun p hp => List.mem_toFinset.2 hp) fun 𝒞 _ ℰ _ hF => ?_))
    exact trueIn_nnAtoms hF fun T => h _

/-- **X2.** -/
theorem negTranslation : NegTranslation := fun _ hφ => negTranslation_orFree hφ.1

/-! ## 4. The size -/

/-- The size of `φᴺ`: four more nodes for each occurrence of an atom. -/
theorem size_nnAtoms : ∀ φ : PLLFormula, size (nnAtoms φ) = size φ + 4 * (atoms φ).length
  | .prop _ => rfl
  | .falsePLL => rfl
  | .and φ ψ => by
      simp only [nnAtoms, size, atoms, List.length_append, size_nnAtoms φ, size_nnAtoms ψ]
      omega
  | .or φ ψ => by
      simp only [nnAtoms, size, atoms, List.length_append, size_nnAtoms φ, size_nnAtoms ψ]
      omega
  | .ifThen φ ψ => by
      simp only [nnAtoms, size, atoms, List.length_append, size_nnAtoms φ, size_nnAtoms ψ]
      omega
  | .somehow φ => by
      simp only [nnAtoms, size, atoms, size_nnAtoms φ]
      omega

theorem atoms_length_le : ∀ φ : PLLFormula, (atoms φ).length ≤ size φ
  | .prop _ => Nat.le_refl 1
  | .falsePLL => Nat.zero_le 1
  | .and φ ψ => by
      simp only [atoms, size, List.length_append]
      have := atoms_length_le φ; have := atoms_length_le ψ; omega
  | .or φ ψ => by
      simp only [atoms, size, List.length_append]
      have := atoms_length_le φ; have := atoms_length_le ψ; omega
  | .ifThen φ ψ => by
      simp only [atoms, size, List.length_append]
      have := atoms_length_le φ; have := atoms_length_le ψ; omega
  | .somehow φ => by
      simp only [atoms, size]
      have := atoms_length_le φ; omega

/-- **X2, the size.** -/
theorem negTranslationSize : NegTranslationSize := fun φ => by
  rw [size_nnAtoms]
  have := atoms_length_le φ
  omega

end PLLND.PST.Complexity.Glivenko

#axioms_within PLLND.PST.Complexity.Glivenko.tr_nnAtoms [propext, Quot.sound]
#axioms_within PLLND.PST.Complexity.Glivenko.cval_congr [propext, Quot.sound]
#axioms_within PLLND.PST.Complexity.Glivenko.negTranslation_orFree [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Complexity.Glivenko.negTranslation [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Complexity.Glivenko.negTranslationSize [propext, Quot.sound]
#axioms_within_file [propext, Classical.choice, Quot.sound]
