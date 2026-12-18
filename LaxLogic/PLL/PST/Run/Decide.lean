import LaxLogic.PLL.PST.Run.Complete

/-!
# PST, stage 3 (Run): validity decided over the frames only

2026-12-18, stage 3 of the campaign `LaxLogic/PLL/PST/campaign/`.  The
statements are in `LaxLogic/PLL/PST/RunStatements.lean`.

The instance `decUnboundedValid` goes through all pairs of sets of sets of
atoms.  Here:

* `trB C E φ m X`: truth at a world, on lists (`C` the states, `E` those with
  a waiting world, `X` a state, each a list of atoms), a Boolean function by
  recursion on the formula; `trB_iff`: it is `Tr (family C) (family E) φ m
  (toFin X)`.
* `chains l`: the sublists of a list of states that are chains, built by
  extension (`chains_sound`, `chains_complete`).
* `validB φ`: some member `α` of the normal form of `φ` is true in every
  frame `(C, E)`, `C` a chain of sublists of the atoms of `α`, `E` a sublist
  of `C`.
* `fastDecision : FastDecision validB` (**R4**) and
  `oneSideAnswers : OneSideAnswers validB` (**R6**).

The kernel runs `validB` on three atoms in under two seconds; on four atoms
(`◯p1 ∧ ◯p2 ∧ ◯p3 ∧ ◯p4 ↠ ◯(p1 ∧ p2 ∧ p3 ∧ p4)`) the check ran out of the
memory cap of 8000 MB and was not settled (`LaxLogic/PLL/PST/campaign/measurements.md`).

Within `[propext, Classical.choice, Quot.sound]`; the pins are at the end.
-/

open PLLND PLLFormula PLLND.Circuits

namespace PLLND.PST.Run

/-! ## 1. Truth at a world, on lists -/

/-- `X ⊆ Y`, for lists of atoms. -/
def subB (X Y : List String) : Bool := X.all fun a => decide (a ∈ Y)

theorem subB_iff {X Y : List String} : subB X Y = true ↔ toFin X ⊆ toFin Y := by
  unfold subB
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    exact mem_toFin.2 (of_dec (h a (mem_toFin.1 ha)))
  · intro h a ha
    exact dec_true (mem_toFin.1 (h (mem_toFin.2 ha)))

/-- Truth at a world, on lists: the clauses of `Tr`. -/
def trB (C E : List (List String)) : PLLFormula → Bool → List String → Bool
  | .prop p, _, X => decide (p ∈ X)
  | .falsePLL, _, _ => false
  | .and φ ψ, m, X => trB C E φ m X && trB C E ψ m X
  | .or φ ψ, m, X => trB C E φ m X || trB C E ψ m X
  | .ifThen φ ψ, m, X =>
      (C.all fun Y => !subB X Y || !trB C E φ true Y || trB C E ψ true Y) &&
      (m || E.all fun Y => !subB X Y || !trB C E φ false Y || trB C E ψ false Y)
  | .somehow φ, m, X =>
      (m && C.any fun Y => subB X Y && trB C E φ true Y) || (!m && trB C E φ false X)

theorem bimp_iff {a b c : Bool} :
    (!a || !b || c) = true ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- The clause for `↠`, over one list of states. -/
theorem all_imp_iff (L : List (List String)) (X : List String) (f g : List String → Bool)
    (P Q : Finset String → Prop) (hf : ∀ Y, f Y = true ↔ P (toFin Y))
    (hg : ∀ Y, g Y = true ↔ Q (toFin Y)) :
    (L.all fun Y => !subB X Y || !f Y || g Y) = true ↔
      ∀ Y ∈ family L, toFin X ⊆ Y → P Y → Q Y := by
  rw [List.all_eq_true]
  constructor
  · intro h Y hY hXY hP
    obtain ⟨s, hs, rfl⟩ := mem_family.1 hY
    exact (hg s).1 (bimp_iff.1 (h s hs) (subB_iff.2 hXY) ((hf s).2 hP))
  · intro h s hs
    exact bimp_iff.2 fun h1 h2 =>
      (hg s).2 (h (toFin s) (mem_family.2 ⟨s, hs, rfl⟩) (subB_iff.1 h1) ((hf s).1 h2))

/-- The clause for `◯` at a running world. -/
theorem any_and_iff (L : List (List String)) (X : List String) (f : List String → Bool)
    (P : Finset String → Prop) (hf : ∀ Y, f Y = true ↔ P (toFin Y)) :
    (L.any fun Y => subB X Y && f Y) = true ↔ ∃ Y ∈ family L, toFin X ⊆ Y ∧ P Y := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨toFin s, mem_family.2 ⟨s, hs, rfl⟩, subB_iff.1 (band_left h), (hf s).1 (band_right h)⟩
  · rintro ⟨Y, hY, hXY, hP⟩
    obtain ⟨s, hs, rfl⟩ := mem_family.1 hY
    exact ⟨s, hs, band_intro (subB_iff.2 hXY) ((hf s).2 hP)⟩

/-- The Boolean function is truth at the world. -/
theorem trB_iff (C E : List (List String)) : ∀ (φ : PLLFormula) (m : Bool) (X : List String),
    trB C E φ m X = true ↔ Tr (family C) (family E) φ m (toFin X)
  | .prop p, m, X => by
      show decide (p ∈ X) = true ↔ p ∈ toFin X
      rw [decide_eq_true_iff, mem_toFin]
  | .falsePLL, m, X => by
      show false = true ↔ False
      exact ⟨fun h => Bool.noConfusion h, False.elim⟩
  | .and φ ψ, m, X => by
      show (trB C E φ m X && trB C E ψ m X) = true ↔
        Tr (family C) (family E) φ m (toFin X) ∧ Tr (family C) (family E) ψ m (toFin X)
      rw [Bool.and_eq_true, trB_iff C E φ m X, trB_iff C E ψ m X]
  | .or φ ψ, m, X => by
      show (trB C E φ m X || trB C E ψ m X) = true ↔
        Tr (family C) (family E) φ m (toFin X) ∨ Tr (family C) (family E) ψ m (toFin X)
      rw [Bool.or_eq_true, trB_iff C E φ m X, trB_iff C E ψ m X]
  | .ifThen φ ψ, m, X => by
      have h1 := all_imp_iff C X (trB C E φ true) (trB C E ψ true)
        (Tr (family C) (family E) φ true) (Tr (family C) (family E) ψ true)
        (trB_iff C E φ true) (trB_iff C E ψ true)
      have h2 := all_imp_iff E X (trB C E φ false) (trB C E ψ false)
        (Tr (family C) (family E) φ false) (Tr (family C) (family E) ψ false)
        (trB_iff C E φ false) (trB_iff C E ψ false)
      show ((C.all fun Y => !subB X Y || !trB C E φ true Y || trB C E ψ true Y) &&
          (m || E.all fun Y => !subB X Y || !trB C E φ false Y || trB C E ψ false Y)) = true ↔
        (∀ Y ∈ family C, toFin X ⊆ Y → Tr (family C) (family E) φ true Y →
          Tr (family C) (family E) ψ true Y) ∧
        (m = false → ∀ Y ∈ family E, toFin X ⊆ Y → Tr (family C) (family E) φ false Y →
          Tr (family C) (family E) ψ false Y)
      rw [Bool.and_eq_true, h1]
      cases m with
      | true => exact ⟨fun h => ⟨h.1, fun hm => Bool.noConfusion hm⟩, fun h => ⟨h.1, rfl⟩⟩
      | false =>
          rw [Bool.false_or, h2]
          exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 rfl⟩⟩
  | .somehow φ, m, X => by
      have h1 := any_and_iff C X (trB C E φ true) (Tr (family C) (family E) φ true)
        (trB_iff C E φ true)
      have h2 := trB_iff C E φ false X
      show ((m && C.any fun Y => subB X Y && trB C E φ true Y) ||
          (!m && trB C E φ false X)) = true ↔
        (m = true ∧ ∃ Y ∈ family C, toFin X ⊆ Y ∧ Tr (family C) (family E) φ true Y) ∨
          (m = false ∧ Tr (family C) (family E) φ false (toFin X))
      cases m with
      | true =>
          rw [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, h1]
          exact ⟨fun h => .inl ⟨rfl, h⟩,
            fun h => h.elim (fun h => h.2) fun h => Bool.noConfusion h.1⟩
      | false =>
          rw [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, h2]
          exact ⟨fun h => .inr ⟨rfl, h⟩,
            fun h => h.elim (fun h => Bool.noConfusion h.1) fun h => h.2⟩

/-- Truth in a frame, on lists. -/
def trueInB (C E : List (List String)) (α : PLLFormula) : Bool :=
  (C.all fun X => trB C E α true X) && (E.all fun X => trB C E α false X)

theorem trueInB_iff (C E : List (List String)) (α : PLLFormula) :
    trueInB C E α = true ↔ TrueIn (family C) (family E) α := by
  constructor
  · intro h
    have h1 := List.all_eq_true.1 (band_left h)
    have h2 := List.all_eq_true.1 (band_right h)
    refine ⟨fun X hX => ?_, fun X hX => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := mem_family.1 hX
      exact (trB_iff C E α true s).1 (h1 s hs)
    · obtain ⟨s, hs, rfl⟩ := mem_family.1 hX
      exact (trB_iff C E α false s).1 (h2 s hs)
  · intro h
    exact band_intro
      (List.all_eq_true.2 fun s hs =>
        (trB_iff C E α true s).2 (h.1 _ (mem_family.2 ⟨s, hs, rfl⟩)))
      (List.all_eq_true.2 fun s hs =>
        (trB_iff C E α false s).2 (h.2 _ (mem_family.2 ⟨s, hs, rfl⟩)))

/-! ## 2. The chains, by extension -/

/-- The sublists of a list of states that are chains: a chain of the tail,
or a state put before a chain of the tail all of whose members it is
comparable with. -/
def chains : List (List String) → List (List (List String))
  | [] => [[]]
  | X :: l =>
      let r := chains l
      r ++ (r.filter fun C => C.all fun Y => subB X Y || subB Y X).map (X :: ·)

theorem chains_cons (X : List String) (l : List (List String)) :
    chains (X :: l) = chains l ++
      ((chains l).filter fun C => C.all fun Y => subB X Y || subB Y X).map (X :: ·) := rfl

/-- A list of states that is a chain, as sets. -/
def ChainL (C : List (List String)) : Prop :=
  ∀ X ∈ C, ∀ Y ∈ C, toFin X ⊆ toFin Y ∨ toFin Y ⊆ toFin X

theorem chains_sound : ∀ (l C : List (List String)), C ∈ chains l → ChainL C
  | [], C, h => by
      have hC : C = [] := List.mem_singleton.1 h
      subst hC
      intro X hX
      exact absurd hX List.not_mem_nil
  | X :: l, C, h => by
      rw [chains_cons, List.mem_append] at h
      rcases h with h | h
      · exact chains_sound l C h
      · obtain ⟨C', hC', rfl⟩ := List.mem_map.1 h
        have hmem := (List.mem_filter.1 hC').1
        have hall := (List.mem_filter.1 hC').2
        have ih := chains_sound l C' hmem
        have hX : ∀ Y ∈ C', toFin X ⊆ toFin Y ∨ toFin Y ⊆ toFin X := fun Y hY => by
          have h' : (subB X Y || subB Y X) = true := List.all_eq_true.1 hall Y hY
          rw [Bool.or_eq_true, subB_iff, subB_iff] at h'
          exact h'
        intro A hA B hB
        rcases List.mem_cons.1 hA with hA | hA
        · rcases List.mem_cons.1 hB with hB | hB
          · rw [hA, hB]
            exact .inl (Finset.Subset.refl _)
          · rw [hA]
            exact hX B hB
        · rcases List.mem_cons.1 hB with hB | hB
          · rw [hB]
            exact (hX A hA).symm
          · exact ih A hA B hB

theorem chains_complete {l C : List (List String)} (h : C.Sublist l) :
    ChainL C → C ∈ chains l := by
  induction h with
  | slnil => exact fun _ => List.mem_singleton.2 rfl
  | cons a _ ih =>
      intro hC
      rw [chains_cons]
      exact List.mem_append_left _ (ih hC)
  | cons_cons a _ ih =>
      intro hC
      rw [chains_cons]
      refine List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ih ?_, ?_⟩, rfl⟩)
      · exact fun X hX Y hY => hC X (List.mem_cons_of_mem _ hX) Y (List.mem_cons_of_mem _ hY)
      · rw [List.all_eq_true]
        intro Y hY
        rw [Bool.or_eq_true, subB_iff, subB_iff]
        exact hC a (List.mem_cons_self ..) Y (List.mem_cons_of_mem _ hY)

/-! ## 3. The frames on a list of atoms are the pairs of lists -/

/-- A chain of the enumeration, with a sublist of it, is a frame. -/
theorem isFrame_of_chains {l C E : List (List String)} (hC : C ∈ chains l) (hE : E.Sublist C) :
    IsFrame (family C) (family E) := by
  refine ⟨fun X hX Y hY => ?_, fun X hX => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_family.1 hX
    obtain ⟨t, ht, rfl⟩ := mem_family.1 hY
    exact chains_sound l C hC s hs t ht
  · obtain ⟨s, hs, rfl⟩ := mem_family.1 hX
    exact mem_family.2 ⟨s, hE.subset hs, rfl⟩

/-- A set of atoms of the list is a sublist of it. -/
theorem exists_state (as : List String) {X : Finset String} (hX : X ⊆ toFin as) :
    ∃ s ∈ as.sublists, toFin s = X := by
  refine ⟨as.filter (fun a => decide (a ∈ X)), List.mem_sublists.2 List.filter_sublist, ?_⟩
  ext a
  rw [mem_toFin, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_toFin.1 (hX h), h⟩⟩

/-- A set of states, all in a list, is the family of a filter of the list. -/
theorem family_filter (l : List (List String)) (𝒞 : Finset (Finset String))
    (p : List String → Bool) (hp : ∀ s, p s = true ↔ toFin s ∈ 𝒞)
    (hl : ∀ X ∈ 𝒞, ∃ s ∈ l, toFin s = X) : family (l.filter p) = 𝒞 := by
  ext X
  rw [mem_family]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (hp s).1 (List.mem_filter.1 hs).2
  · intro hX
    obtain ⟨s, hs, rfl⟩ := hl X hX
    exact ⟨s, List.mem_filter.2 ⟨hs, (hp s).2 hX⟩, rfl⟩

/-- Every frame on the atoms `as` is `(family C, family E)` for a chain `C`
of the enumeration and a sublist `E` of it. -/
theorem exists_lists (as : List String) {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ)
    (h𝒞 : ∀ X ∈ 𝒞, X ⊆ toFin as) :
    ∃ C ∈ chains as.sublists, ∃ E ∈ C.sublists, family C = 𝒞 ∧ family E = ℰ := by
  have hC := family_filter as.sublists 𝒞 (fun s => decide (toFin s ∈ 𝒞))
    (fun _ => decide_eq_true_iff) (fun X hX => exists_state as (h𝒞 X hX))
  have hE := family_filter (as.sublists.filter fun s => decide (toFin s ∈ 𝒞)) ℰ
    (fun s => decide (toFin s ∈ ℰ)) (fun _ => decide_eq_true_iff) (fun X hX => by
      have hXC : X ∈ family (as.sublists.filter fun s => decide (toFin s ∈ 𝒞)) := by
        rw [hC]
        exact hF.2 hX
      exact mem_family.1 hXC)
  refine ⟨_, chains_complete List.filter_sublist ?_, _,
    List.mem_sublists.2 List.filter_sublist, hC, hE⟩
  intro X hX Y hY
  exact hF.1 _ (of_dec (List.mem_filter.1 hX).2) _ (of_dec (List.mem_filter.1 hY).2)

/-! ## 4. The decision -/

/-- **The decision of validity, over the frames only.**  Some member `α` of
the normal form is true in every frame on the atoms of `α`: for every chain
`C` of sublists of the atoms and every sublist `E` of `C`. -/
def validB (φ : PLLFormula) : Bool :=
  (nf φ).any fun α =>
    (chains (nubb (atoms α)).sublists).all fun C =>
      C.sublists.all fun E => trueInB C E α

/-- **R4.**  `validB` decides validity. -/
theorem fastDecision : FastDecision validB := by
  intro φ
  constructor
  · intro h
    obtain ⟨α, hα, h⟩ := List.any_eq_true.1 h
    have h' : ((chains (nubb (atoms α)).sublists).all fun C =>
        C.sublists.all fun E => trueInB C E α) = true := h
    have hframes : ∀ 𝒞 ⊆ (toFin (nubb (atoms α))).powerset,
        ∀ ℰ ⊆ (toFin (nubb (atoms α))).powerset, IsFrame 𝒞 ℰ → TrueIn 𝒞 ℰ α := by
      intro 𝒞 h𝒞 ℰ _ hF
      obtain ⟨C, hC, E, hE, rfl, rfl⟩ :=
        exists_lists (nubb (atoms α)) hF fun X hX => Finset.mem_powerset.1 (h𝒞 hX)
      exact (trueInB_iff C E α).1 (List.all_eq_true.1 (List.all_eq_true.1 h' C hC) E hE)
    have hover : Over (toFin (nubb (atoms α))) α := fun p hp => mem_toFin.2 (mem_nubb.2 hp)
    exact (cirD_iff φ).1
      ((nf_equiv φ ∅).2 α hα (cirD_of_frames (nf_orFree φ α hα) hover hframes))
  · intro hV
    obtain ⟨α, hα, hT, _⟩ := exists_derivable (𝒱 := (atoms φ).toFinset)
      ((unboundedValid_iff φ).1 hV _ pos Set.univ _) fun p hp => List.mem_toFinset.2 hp
    refine List.any_eq_true.2 ⟨α, hα, ?_⟩
    show ((chains (nubb (atoms α)).sublists).all fun C =>
      C.sublists.all fun E => trueInB C E α) = true
    refine List.all_eq_true.2 fun C hC => List.all_eq_true.2 fun E hE => ?_
    exact (trueInB_iff C E α).2 (hT _ _ (isFrame_of_chains hC (List.mem_sublists.1 hE)))

/-- **R6.**  One of the two always answers, and what it answers is so. -/
theorem oneSideAnswers : OneSideAnswers validB := by
  intro φ
  by_cases hV : UnboundedValid φ
  · exact .inl ⟨(fastDecision φ).2 hV, (stComplete φ).2 hV⟩
  · obtain ⟨cs, hcs⟩ := refutesComplete φ hV
    exact .inr ⟨⟨cs, hcs⟩, refutesNoDerivation φ cs hcs⟩

end PLLND.PST.Run

/-! ## The decision is structural (lean-certify R3) -/

#certify_structural PLLND.PST.Run.validB

#axioms_within PLLND.PST.Run.fastDecision [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Run.oneSideAnswers [propext, Classical.choice, Quot.sound]
