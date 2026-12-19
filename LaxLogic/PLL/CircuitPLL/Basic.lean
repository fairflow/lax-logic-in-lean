import LaxLogic.PLL.CircuitPLL.Statements

/-!
# Circuit-PLL, `◯`-free fragment: basic facts of the word semantics

2026-12-19.  Stage 5, task 5 of the campaign `LaxLogic/PLL/PST/campaign/`
(brief `brief-5-5.md`).  The semantics `Holds`, `CValid` is in
`Statements.lean`.  Here:

* `factors w`, the list of the non-empty factors of `w`, and `mem_factors`;
* `holdsB`, a Boolean truth function, and `holdsB_iff`: it computes `Holds`
  (so that the kernel decides truth at a given word, `decide +kernel`);
* `holds_mono`: truth persists from a word to its factors;
* the singleton lemmas, and `holds_not_iff`, `holds_notnot_iff`: `¬M` holds
  at `w` iff `M` fails at every one-state word `[s]`, `s ∈ w`; `¬¬M` holds at
  `w` iff `M` holds at every `[s]`, `s ∈ w`;
* `factor_proper`: a factor of `w` other than `w` is a factor of `w.tail` or
  of `w.dropLast`;
* `cvalid_ifThen_iff`: an implication is valid iff at every non-empty word
  where its antecedent holds, its consequent holds.
-/

open PLLFormula

namespace PLLND.CircuitPLL

/-! ## 1. Factors, and the Boolean truth function -/

/-- The non-empty factors of a word. -/
def factors (w : Word) : List Word :=
  (w.tails.flatMap fun t => t.inits).filter fun u => !u.isEmpty

theorem mem_factors {u w : Word} : u ∈ factors w ↔ u ≠ [] ∧ u <:+: w := by
  simp only [factors, List.mem_filter, List.mem_flatMap, List.mem_tails, List.mem_inits,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨⟨t, ht, hu⟩, hne⟩
    exact ⟨hne, t, hu, ht⟩
  · rintro ⟨hne, t, hu, ht⟩
    exact ⟨⟨t, ht, hu⟩, hne⟩

/-- Truth at a word, as a Boolean function. -/
def holdsB : PLLFormula → Word → Bool
  | .prop a, w => w.all fun s => decide (a ∈ s)
  | .falsePLL, _ => false
  | .and M N, w => holdsB M w && holdsB N w
  | .or M N, w => holdsB M w || holdsB N w
  | .ifThen M N, w => (factors w).all fun u => !holdsB M u || holdsB N u
  | .somehow _, _ => false

theorem holdsB_iff (φ : PLLFormula) (w : Word) : holdsB φ w = true ↔ Holds φ w := by
  induction φ generalizing w with
  | prop a => simp [holdsB, Holds, List.all_eq_true]
  | falsePLL => simp [holdsB, Holds]
  | and M N ihM ihN => simp [holdsB, Holds, ihM, ihN]
  | or M N ihM ihN => simp [holdsB, Holds, ihM, ihN]
  | ifThen M N ihM ihN =>
      simp only [holdsB, Holds, List.all_eq_true, mem_factors, Bool.or_eq_true,
        Bool.not_eq_true', ← ihM, ← ihN]
      constructor
      · intro h u hu hinf hM
        rcases h u ⟨hu, hinf⟩ with h | h
        · simp [h] at hM
        · exact h
      · intro h u ⟨hu, hinf⟩
        cases hM : holdsB M u
        · exact Or.inl rfl
        · exact Or.inr (h u hu hinf hM)
  | somehow M _ => simp [holdsB, Holds]

/-! ## 2. Persistence -/

/-- Truth persists from a word to its factors. -/
theorem holds_mono {φ : PLLFormula} {w u : Word} (h : Holds φ w) (hu : u <:+: w) :
    Holds φ u := by
  induction φ generalizing w u with
  | prop a => exact fun s hs => h s (hu.subset hs)
  | falsePLL => exact h
  | and M N ihM ihN => exact ⟨ihM h.1 hu, ihN h.2 hu⟩
  | or M N ihM ihN => exact h.elim (fun h => .inl (ihM h hu)) (fun h => .inr (ihN h hu))
  | ifThen M N _ _ => exact fun v hv hvu hM => h v hv (hvu.trans hu) hM
  | somehow M _ => exact h

/-! ## 3. One-state words, and negation -/

theorem factor_singleton {u : Word} {c : State} (hu : u ≠ []) (h : u <:+: [c]) : u = [c] := by
  apply h.eq_of_length
  have h1 := h.length_le
  have h2 : u.length ≠ 0 := by simpa using hu
  simp only [List.length_singleton] at h1 ⊢
  omega

theorem singleton_factor {c : State} {w : Word} (hc : c ∈ w) : [c] <:+: w :=
  (List.singleton_infix_iff c w).2 hc

theorem holds_ifThen_singleton {A B : PLLFormula} {c : State} :
    Holds (.ifThen A B) [c] ↔ (Holds A [c] → Holds B [c]) := by
  constructor
  · intro h hA
    exact h [c] (List.cons_ne_nil _ _) (List.infix_refl _) hA
  · intro h u hu hinf hA
    rw [factor_singleton hu hinf] at hA ⊢
    exact h hA

/-- `¬M` holds at `w` iff `M` fails at every one-state word `[c]`, `c ∈ w`. -/
theorem holds_not_iff {M : PLLFormula} {w : Word} :
    Holds (notPLL M) w ↔ ∀ c ∈ w, ¬ Holds M [c] := by
  constructor
  · intro h c hc hM
    exact h [c] (List.cons_ne_nil _ _) (singleton_factor hc) hM
  · intro h v hv hvw hM
    obtain ⟨c, v', rfl⟩ := List.exists_cons_of_ne_nil hv
    exact h c (hvw.subset (List.mem_cons_self ..))
      (holds_mono hM (singleton_factor (List.mem_cons_self ..)))

/-- `¬¬M` holds at `w` iff `M` holds at every one-state word `[c]`, `c ∈ w`. -/
theorem holds_notnot_iff {M : PLLFormula} {w : Word} :
    Holds (notPLL (notPLL M)) w ↔ ∀ c ∈ w, Holds M [c] := by
  rw [holds_not_iff]
  apply forall₂_congr
  intro c _
  rw [holds_not_iff]
  simp

/-! ## 4. Proper factors -/

/-- A factor of `w` other than `w` is a factor of `w.tail` or of `w.dropLast`. -/
theorem factor_proper {u w : Word} (h : u <:+: w) (hne : u ≠ w) :
    u <:+: w.tail ∨ u <:+: w.dropLast := by
  obtain ⟨s, t, rfl⟩ := h
  cases s with
  | cons a s =>
      left
      exact ⟨s, t, by simp⟩
  | nil =>
      right
      have ht : t ≠ [] := by
        rintro rfl
        simp at hne
      refine ⟨[], t.dropLast, ?_⟩
      simp [List.dropLast_append_of_ne_nil ht]

/-! ## 5. Validity of an implication -/

theorem cvalid_ifThen_iff {A B : PLLFormula} :
    CValid (.ifThen A B) ↔ ∀ u : Word, u ≠ [] → Holds A u → Holds B u := by
  constructor
  · intro h u hu hA
    exact h u hu u hu (List.infix_refl _) hA
  · intro h w _ u hu _ hA
    exact h u hu hA

end PLLND.CircuitPLL

#axioms_within_file [propext, Classical.choice, Quot.sound]
