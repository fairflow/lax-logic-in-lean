import LaxLogic.PLL.Semantics.CircuitSchematic

/-!
# Kripke semantics for the substitution-closed logic of circuits

Medvedev's frames are the nonempty subsets of a finite set, ordered by `⊇`.  For
circuits the points carry an order, time, and there is a second relation for `◯`.

Points: all worlds of all frames on a finite set `𝒱` of atoms, where a waiting
world is never in the last state.  Worlds: the nonempty up-sets `U` of points,
ordered by `⊇`.  `Rm` goes from `U` to `U` and to `core U`, the points of `U` that
can still be met after any bounded time: those above a waiting point of `U`, and
the maximal ones.

`schemValid_iff_frames`: `φ` is in the substitution-closed logic of circuits iff
it is valid in all these models, under every persistent valuation.  The models
are finite.
-/

open PLLFormula

namespace PLLND.Circuits

/-! ## 1. Waiting in the last state is the same as running in it -/

/-- No waiting world is in the last state. -/
def Proper (𝒞 ℰ : Finset (Finset String)) : Prop := ∀ X ∈ ℰ, ∃ Y ∈ 𝒞, X ⊂ Y

open Classical in
theorem tr_proper {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) (φ : PLLFormula) :
    ∀ m, ∀ X ∈ 𝒞, (Tr 𝒞 ℰ φ m X ↔ Tr 𝒞 (ℰ.filter fun X => ∃ Y ∈ 𝒞, X ⊂ Y) φ m X) := by
  have hF' : IsFrame 𝒞 (ℰ.filter fun X => ∃ Y ∈ 𝒞, X ⊂ Y) :=
    ⟨hF.1, (Finset.filter_subset _ _).trans hF.2⟩
  induction φ with
  | prop p => exact fun _ _ _ => Iff.rfl
  | falsePLL => exact fun _ _ _ => Iff.rfl
  | and φ ψ ihφ ihψ => exact fun m X hX => and_congr (ihφ m X hX) (ihψ m X hX)
  | or φ ψ ihφ ihψ => exact fun m X hX => or_congr (ihφ m X hX) (ihψ m X hX)
  | ifThen φ ψ ihφ ihψ =>
      intro m X _
      constructor
      · exact fun h => ⟨fun Y hY hXY hφ => (ihψ _ Y hY).1 (h.1 Y hY hXY ((ihφ _ Y hY).2 hφ)),
          fun hm Y hY hXY hφ =>
            have hY' := (Finset.mem_filter.1 hY).1
            (ihψ _ Y (hF.2 hY')).1 (h.2 hm Y hY' hXY ((ihφ _ Y (hF.2 hY')).2 hφ))⟩
      · refine fun h => ⟨fun Y hY hXY hφ => (ihψ _ Y hY).2 (h.1 Y hY hXY ((ihφ _ Y hY).1 hφ)),
          fun hm Y hY hXY hφ => ?_⟩
        have hY𝒞 := hF.2 hY
        have hφ := (ihφ _ Y hY𝒞).1 hφ
        refine (ihψ _ Y hY𝒞).2 ?_
        by_cases hp : ∃ Z ∈ 𝒞, Y ⊂ Z
        · exact h.2 hm Y (Finset.mem_filter.2 ⟨hY, hp⟩) hXY hφ
        · have hmax : ∀ Z ∈ 𝒞, Y ⊆ Z → Z = Y := fun Z hZ hYZ => by
            by_contra hne
            exact hp ⟨Z, hZ, hYZ.ssubset_of_ne (Ne.symm hne)⟩
          exact (tr_max hF' hY𝒞 hmax ψ).1 (h.1 Y hY𝒞 hXY ((tr_max hF' hY𝒞 hmax φ).2 hφ))
  | somehow φ ih =>
      intro m X hX
      refine or_congr (and_congr_right fun _ => exists_congr fun Y => ?_)
        (and_congr_right fun _ => ih _ X hX)
      exact and_congr_right fun hY => and_congr_right fun _ => ih _ Y hY

theorem frameValid_of_proper {𝒱 : Finset String} {α : PLLFormula}
    (h : ∀ 𝒞 ∈ 𝒱.powerset.powerset, ∀ ℰ ∈ 𝒱.powerset.powerset, IsFrame 𝒞 ℰ → Proper 𝒞 ℰ →
      TrueIn 𝒞 ℰ α) : FrameValid 𝒱 α := by
  classical
  intro 𝒞 h𝒞 ℰ hℰ hF
  let ℰ' := ℰ.filter fun X => ∃ Y ∈ 𝒞, X ⊂ Y
  have hF' : IsFrame 𝒞 ℰ' := ⟨hF.1, (Finset.filter_subset _ _).trans hF.2⟩
  have h := h 𝒞 h𝒞 ℰ' (Finset.mem_powerset.2
    ((Finset.filter_subset _ _).trans (Finset.mem_powerset.1 hℰ))) hF'
    fun X hX => (Finset.mem_filter.1 hX).2
  refine ⟨fun X hX => (tr_proper hF α _ X hX).2 (h.1 X hX), fun X hX => ?_⟩
  refine (tr_proper hF α _ X (hF.2 hX)).2 ?_
  by_cases hp : ∃ Z ∈ 𝒞, X ⊂ Z
  · exact h.2 X (Finset.mem_filter.2 ⟨hX, hp⟩)
  · refine (tr_max hF' (hF.2 hX) (fun Z hZ hXZ => ?_) α).1 (h.1 X (hF.2 hX))
    by_contra hne
    exact hp ⟨Z, hZ, hXZ.ssubset_of_ne (Ne.symm hne)⟩

/-! ## 2. The models -/

/-- The points: worlds of the frames on `𝒱`, waiting only before the last state. -/
abbrev PPt (𝒱 : Finset String) : Type := {k : Pt 𝒱 // Proper k.𝒞.1 k.ℰ.1}

/-- Closed under later points. -/
def IsUp {K : Type} [LE K] (U : Set K) : Prop := ∀ k ∈ U, ∀ l, k ≤ l → l ∈ U

/-- The points of `U` that can still be met after any bounded time. -/
def core {𝒱 : Finset String} (U : Set (PPt 𝒱)) : Set (PPt 𝒱) :=
  {k | k ∈ U ∧ ((∃ l ∈ U, l ≤ k ∧ l.1.run = false) ∨ ∀ y, k ≤ y → y = k)}

theorem core_mono {𝒱 : Finset String} {U V : Set (PPt 𝒱)} (h : U ⊆ V) : core U ⊆ core V :=
  fun _ hk => ⟨h hk.1, hk.2.imp_left fun ⟨l, hl, h'⟩ => ⟨l, h hl, h'⟩⟩

theorem core_core {𝒱 : Finset String} (U : Set (PPt 𝒱)) : core (core U) = core U :=
  Set.Subset.antisymm (fun _ hk => hk.1) fun _ hk =>
    ⟨hk, hk.2.imp_left fun ⟨l, hl, h, hw⟩ => ⟨l, ⟨hl, .inl ⟨l, hl, le_rfl, hw⟩⟩, h, hw⟩⟩

theorem core_up {𝒱 : Finset String} {U : Set (PPt 𝒱)} (hU : IsUp U) : IsUp (core U) := by
  intro k hk l hkl
  refine ⟨hU k hk.1 l hkl, ?_⟩
  rcases hk.2 with ⟨m, hm, h, hw⟩ | h
  · exact .inl ⟨m, hm, h.trans hkl, hw⟩
  · rw [h l hkl]; exact .inr h

theorem PPt.exists_max {𝒱 : Finset String} (k : PPt 𝒱) :
    ∃ m, k ≤ m ∧ ∀ y, m ≤ y → y = m := by
  obtain ⟨m, hkm, hm⟩ := (Set.finite_univ (α := PPt 𝒱)).exists_le_maximal (Set.mem_univ k)
  exact ⟨m, hkm, fun y hy => (hm.le_of_ge trivial hy).antisymm hy⟩

theorem core_nonempty {𝒱 : Finset String} {U : Set (PPt 𝒱)} (hU : IsUp U) (h : U.Nonempty) :
    (core U).Nonempty := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hkm, hm⟩ := k.exists_max
  exact ⟨m, hU k hk m hkm, .inr hm⟩

/-- The model on the nonempty up-sets of points. -/
def upModel (𝒱 : Finset String) (v : String → Set (Set (PPt 𝒱)))
    (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a) : ConstraintModel where
  W := {U : Set (PPt 𝒱) // U.Nonempty ∧ IsUp U}
  Ri U V := V.1 ⊆ U.1
  Rm U V := V = U ∨ V.1 = core U.1
  F := ∅
  V a := {U | U.1 ∈ v a}
  refl_i _ _ h := h
  trans_i h k _ hx := h (k hx)
  refl_m _ := .inl rfl
  trans_m := by
    rintro U V W (rfl | h) (rfl | h')
    · exact .inl rfl
    · exact .inr h'
    · exact .inr h
    · exact .inr (by rw [h', h, core_core])
  sub_mi := by
    rintro U V (rfl | h)
    · exact fun _ h => h
    · exact fun _ hx => (h ▸ hx : _ ∈ core U.1).1
  hered_F _ hw := hw
  hered_V h hw := hv _ _ _ h hw
  full_F hw := hw.elim

instance (𝒱 v hv) : Finite (upModel 𝒱 v hv).W :=
  inferInstanceAs (Finite {U : Set (PPt 𝒱) // U.Nonempty ∧ IsUp U})

/-- What the truth of `∨`-free formulas at points must satisfy. -/
structure IsTruth {𝒱 : Finset String} (T : PLLFormula → PPt 𝒱 → Prop) : Prop where
  mono : ∀ α k l, k ≤ l → T α k → T α l
  bot : ∀ k, ¬ T .falsePLL k
  and : ∀ α β k, T (.and α β) k ↔ T α k ∧ T β k
  imp : ∀ α β k, T (.ifThen α β) k ↔ ∀ l, k ≤ l → T α l → T β l
  circ : ∀ α k, T (.somehow α) k ↔ ∀ l ∈ core {l | k ≤ l}, T α l

namespace IsTruth
variable {𝒱 : Finset String} {T : PLLFormula → PPt 𝒱 → Prop}

theorem circ_up (hT : IsTruth T) {U : Set (PPt 𝒱)} (hU : IsUp U) (α : PLLFormula) :
    (∀ k ∈ U, T (.somehow α) k) ↔ ∀ k ∈ core U, T α k := by
  constructor
  · rintro h k ⟨hk, ⟨l, hl, hlk, hw⟩ | hm⟩
    · exact hT.mono _ _ _ hlk ((hT.circ α l).1 (h l hl) l
        ⟨le_refl l, .inl ⟨l, le_refl l, le_rfl, hw⟩⟩)
    · exact (hT.circ α k).1 (h k hk) k ⟨le_refl k, .inr hm⟩
  · exact fun h k hk => (hT.circ α k).2 fun l hl => h l (core_mono (hU k hk) hl)

/-- Forcing in the model is truth of one disjunct at all points. -/
theorem force_iff (hT : IsTruth T) (σ : String → PLLFormula)
    {v : String → Set (Set (PPt 𝒱))} {hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a}
    (hvσ : ∀ a (U : (upModel 𝒱 v hv).W), U.1 ∈ v a ↔ ∃ α ∈ nf (σ a), ∀ k ∈ U.1, T α k)
    (φ : PLLFormula) : ∀ U : (upModel 𝒱 v hv).W,
      ((upModel 𝒱 v hv).force U φ ↔ ∃ α ∈ nf (subst σ φ), ∀ k ∈ U.1, T α k) := by
  induction φ with
  | prop a => exact hvσ a
  | falsePLL =>
      refine fun U => ⟨fun h => h.elim, fun ⟨α, hα, h⟩ => ?_⟩
      obtain ⟨k, hk⟩ := U.2.1
      exact (hT.bot k (List.mem_singleton.1 hα ▸ h k hk)).elim
  | and φ ψ ihφ ihψ =>
      refine fun U => (and_congr (ihφ U) (ihψ U)).trans ⟨?_, ?_⟩
      · rintro ⟨⟨α, hα, h⟩, β, hβ, h'⟩
        exact ⟨_, List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩,
          fun k hk => (hT.and _ _ k).2 ⟨h k hk, h' k hk⟩⟩
      · rintro ⟨γ, hγ, h⟩
        obtain ⟨α, hα, hγ⟩ := List.mem_flatMap.1 hγ
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
        exact ⟨⟨α, hα, fun k hk => ((hT.and _ _ k).1 (h k hk)).1⟩,
          β, hβ, fun k hk => ((hT.and _ _ k).1 (h k hk)).2⟩
  | or φ ψ ihφ ihψ =>
      refine fun U => (or_congr (ihφ U) (ihψ U)).trans ⟨?_, ?_⟩
      · rintro (⟨α, hα, h⟩ | ⟨α, hα, h⟩)
        · exact ⟨α, List.mem_append_left _ hα, h⟩
        · exact ⟨α, List.mem_append_right _ hα, h⟩
      · rintro ⟨α, hα, h⟩
        exact (List.mem_append.1 hα).imp (fun hα => ⟨α, hα, h⟩) fun hα => ⟨α, hα, h⟩
  | ifThen φ ψ ihφ ihψ =>
      intro U
      constructor
      · intro h
        refine choices_true hT.imp hT.bot hT.and _ fun α hα => ?_
        by_cases hne : {k | k ∈ U.1 ∧ T α k}.Nonempty
        · let U' : (upModel 𝒱 v hv).W := ⟨{k | k ∈ U.1 ∧ T α k}, hne,
            fun k hk l hkl => ⟨U.2.2 k hk.1 l hkl, hT.mono α k l hkl hk.2⟩⟩
          obtain ⟨β, hβ, h'⟩ := (ihψ U').1 (h U' (fun _ h => h.1)
            ((ihφ U').2 ⟨α, hα, fun _ h => h.2⟩))
          exact ⟨β, hβ, fun k hk => (hT.imp _ _ k).2 fun l hl hα' =>
            h' l ⟨U.2.2 k hk l hl, hα'⟩⟩
        · obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (nf_ne (subst σ ψ))
          exact ⟨β, hβ, fun k hk => (hT.imp _ _ k).2 fun l hl hα' =>
            (hne ⟨l, U.2.2 k hk l hl, hα'⟩).elim⟩
      · rintro ⟨γ, hγ, h⟩ U' hU' hφ'
        obtain ⟨α, hα, h₁⟩ := (ihφ U').1 hφ'
        obtain ⟨β, hβ, h₂⟩ := choices_true' hT.and _ γ hγ α hα
        exact (ihψ U').2 ⟨β, hβ, fun k hk =>
          (hT.imp _ _ k).1 (h₂ k (h k (hU' hk))) k le_rfl (h₁ k hk)⟩
  | somehow φ ih =>
      intro U
      let c : (upModel 𝒱 v hv).W → (upModel 𝒱 v hv).W := fun U =>
        ⟨core U.1, core_nonempty U.2.2 U.2.1, core_up U.2.2⟩
      constructor
      · intro h
        have h' : (upModel 𝒱 v hv).force (c U) φ := by
          obtain ⟨V, hV, hφ⟩ := h U ((upModel 𝒱 v hv).refl_i U)
          rcases hV with rfl | hV
          · exact (upModel 𝒱 v hv).force_hered (w := V) (v := c V) (fun _ hk => hk.1) hφ
          · obtain rfl : V = c U := Subtype.ext hV
            exact hφ
        obtain ⟨α, hα, h⟩ := (ih (c U)).1 h'
        exact ⟨_, List.mem_map.2 ⟨α, hα, rfl⟩, (hT.circ_up U.2.2 α).2 h⟩
      · rintro ⟨_, hα', h⟩ U' hU'
        obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hα'
        exact ⟨c U', .inr rfl, (ih (c U')).2 ⟨α, hα, fun k hk =>
          (hT.circ_up U.2.2 α).1 h k (core_mono hU' hk)⟩⟩

/-- The normal form of an `∨`-free formula is equivalent to it. -/
theorem nf_iff (hT : IsTruth T) : ∀ χ, OrFree χ → ∀ α ∈ nf χ, ∀ k, T α k ↔ T χ k
  | .prop _, _, _, h, _ => by rw [List.mem_singleton.1 h]
  | .falsePLL, _, _, h, _ => by rw [List.mem_singleton.1 h]
  | .and φ ψ, hχ, _, h, k => by
      obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 h
      rw [hT.and, hT.and, nf_iff hT φ hχ.1 α hα, nf_iff hT ψ hχ.2 β hβ]
  | .or _ _, hχ, _, _, _ => hχ.elim
  | .ifThen φ ψ, hχ, γ, h, k => by
      constructor
      · intro hγ
        obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (nf_ne φ)
        obtain ⟨β, hβ, h'⟩ := choices_true' hT.and _ γ h α hα
        refine (hT.imp _ _ k).2 fun l hl hφ => (nf_iff hT ψ hχ.2 β hβ l).1
          ((hT.imp _ _ k).1 (h' k hγ) l hl ((nf_iff hT φ hχ.1 α hα l).2 hφ))
      · intro h₀
        have main : ∀ αs : List PLLFormula, (∀ α ∈ αs, α ∈ nf φ) →
            ∀ γ ∈ choices αs (nf ψ), T γ k := by
          intro αs
          induction αs with
          | nil =>
              intro _ γ hγ
              rw [List.mem_singleton.1 hγ]
              exact (hT.imp _ _ k).2 fun l _ h => (hT.bot l h).elim
          | cons α αs ih =>
              intro hαs γ hγ
              obtain ⟨β, hβ, γ', hγ', rfl⟩ := mem_choices.1 hγ
              refine (hT.and _ _ k).2 ⟨(hT.imp _ _ k).2 fun l hl hα => ?_,
                ih (fun α h => hαs α (List.mem_cons_of_mem _ h)) γ' hγ'⟩
              exact (nf_iff hT ψ hχ.2 β hβ l).2 ((hT.imp _ _ k).1 h₀ l hl
                ((nf_iff hT φ hχ.1 α (hαs α (List.mem_cons_self ..)) l).1 hα))
        exact main _ (fun _ h => h) γ h
  | .somehow φ, hχ, _, h, k => by
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 h
      rw [hT.circ, hT.circ]
      exact forall_congr' fun l => imp_congr_right fun _ => nf_iff hT φ hχ α hα l

theorem nf_bigOr (hT : IsTruth T) {U : Set (PPt 𝒱)} (hU : U.Nonempty) :
    ∀ l : List PLLFormula, (∀ χ ∈ l, OrFree χ) →
      ((∃ α ∈ nf (bigOr l), ∀ k ∈ U, T α k) ↔ ∃ χ ∈ l, ∀ k ∈ U, T χ k)
  | [], _ => ⟨fun ⟨α, hα, h⟩ => hU.elim fun k hk =>
      (hT.bot k (List.mem_singleton.1 hα ▸ h k hk)).elim, fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩
  | χ :: l, hl => by
      have ih := nf_bigOr hT hU l fun χ h => hl χ (List.mem_cons_of_mem _ h)
      have hχ := nf_iff hT χ (hl χ (List.mem_cons_self ..))
      constructor
      · rintro ⟨α, hα, h⟩
        rcases List.mem_append.1 hα with hα | hα
        · exact ⟨χ, List.mem_cons_self .., fun k hk => (hχ α hα k).1 (h k hk)⟩
        · obtain ⟨χ', h₁, h₂⟩ := ih.1 ⟨α, hα, h⟩
          exact ⟨χ', List.mem_cons_of_mem _ h₁, h₂⟩
      · rintro ⟨χ', hχ', h⟩
        rcases List.mem_cons.1 hχ' with rfl | hχ'
        · obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (nf_ne χ')
          exact ⟨α, List.mem_append_left _ hα, fun k hk => (hχ α hα k).2 (h k hk)⟩
        · obtain ⟨α, hα, h⟩ := ih.2 ⟨χ', hχ', h⟩
          exact ⟨α, List.mem_append_right _ hα, h⟩

end IsTruth

/-! ## 3. Truth at points, with the states renamed -/

section Enc
variable {𝒱 : Finset String}

/-- A frame on `𝒱`. -/
abbrev Fr (𝒱 : Finset String) : Type :=
  {s // s ∈ 𝒱.powerset.powerset} × {s // s ∈ 𝒱.powerset.powerset}

/-- The frame of a point. -/
def PPt.fr (k : PPt 𝒱) : Fr 𝒱 := (k.1.𝒞, k.1.ℰ)

/-- Truth at `k` when the state `X` of the frame `j` is renamed `e j X`. -/
def TE (e : Fr 𝒱 → Finset String → Finset String) (α : PLLFormula) (k : PPt 𝒱) : Prop :=
  Tr (k.1.𝒞.1.image (e k.fr)) (k.1.ℰ.1.image (e k.fr)) α k.1.run (e k.fr k.1.X.1)

/-- The point of the same frame that runs in state `Y`. -/
def PPt.runAt (k : PPt 𝒱) (Y : Finset String) (hY : Y ∈ k.1.𝒞.1) : PPt 𝒱 :=
  ⟨⟨k.1.𝒞, k.1.ℰ, true, ⟨Y, Finset.mem_powerset.1 k.1.𝒞.2 hY⟩, k.1.frame, hY,
    fun h => Bool.noConfusion h⟩, k.2⟩

/-- The point of the same frame that waits in state `Y`. -/
def PPt.waitAt (k : PPt 𝒱) (Y : Finset String) (hY : Y ∈ k.1.ℰ.1) : PPt 𝒱 :=
  ⟨⟨k.1.𝒞, k.1.ℰ, false, ⟨Y, Finset.mem_powerset.1 k.1.ℰ.2 hY⟩, k.1.frame, k.1.frame.2 hY,
    fun _ => hY⟩, k.2⟩

theorem PPt.fr_eq {k l : PPt 𝒱} (h : k ≤ l) : k.fr = l.fr := Prod.ext h.1 h.2.1

theorem isFrame_image {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ)
    {f : Finset String → Finset String} (hf : ∀ X Y, f X ⊆ f Y ↔ X ⊆ Y) :
    IsFrame (𝒞.image f) (ℰ.image f) := by
  refine ⟨fun _ hX' _ hY' => ?_, Finset.image_subset_image hF.2⟩
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hX'
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
  rw [hf, hf]; exact hF.1 X hX Y hY

variable {e : Fr 𝒱 → Finset String → Finset String}

theorem isTruth_TE (he : ∀ j X Y, e j X ⊆ e j Y ↔ X ⊆ Y) : IsTruth (TE e) := by
  have mono : ∀ α k l, k ≤ l → TE e α k → TE e α l := by
    intro α k l h
    have hfr := PPt.fr_eq h
    have h₁ : k.1.𝒞 = l.1.𝒞 := h.1
    have h₂ : k.1.ℰ = l.1.ℰ := h.2.1
    unfold TE
    rw [hfr, h₁, h₂]
    exact Tr.mono (isFrame_image l.1.frame (he _)) α ((he _ _ _).2 h.2.2.1)
      (Finset.mem_image_of_mem _ l.1.mem) h.2.2.2
  refine ⟨mono, fun _ h => h, fun _ _ _ => Iff.rfl, fun α β k => ?_, fun α k => ?_⟩
  · constructor
    · rintro h ⟨⟨𝒞, ℰ, m, X, hF, hX, hw⟩, hp⟩ ⟨h₁, h₂, h₃, h₄⟩
      obtain rfl : k.1.𝒞 = 𝒞 := h₁
      obtain rfl : k.1.ℰ = ℰ := h₂
      cases m with
      | true => exact h.1 _ (Finset.mem_image_of_mem _ hX) ((he _ _ _).2 h₃)
      | false =>
          refine h.2 ?_ _ (Finset.mem_image_of_mem _ (hw rfl)) ((he _ _ _).2 h₃)
          cases hk : k.1.run with
          | false => rfl
          | true => exact absurd (h₄ hk) Bool.false_ne_true
    · intro h
      refine ⟨fun _ hY' hXY => ?_, fun hk _ hY' hXY => ?_⟩
      · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
        exact h (k.runAt Y hY) ⟨rfl, rfl, (he _ _ _).1 hXY, fun _ => rfl⟩
      · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
        exact h (k.waitAt Y hY) ⟨rfl, rfl, (he _ _ _).1 hXY, fun h => by rw [hk] at h; cases h⟩
  · constructor
    · rintro (⟨hk, _, hY', hXY, h⟩ | ⟨hk, h⟩) l ⟨hkl, hl⟩
      · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
        have hkl : k ≤ l := hkl
        rcases hl with ⟨l', hl', _, hw⟩ | hmax
        · have hl' : k ≤ l' := hl'
          exact absurd (hl'.2.2.2 hk) (by rw [hw]; exact Bool.false_ne_true)
        · have hr : TE e α (k.runAt Y hY) := h
          refine mono α _ l ?_ hr
          have h𝒞 : k.1.𝒞 = l.1.𝒞 := hkl.1
          have hlr := hkl.2.2.2 hk
          rcases l.1.frame.1 Y (h𝒞 ▸ hY) l.1.X.1 l.1.mem with h' | h'
          · exact ⟨hkl.1, hkl.2.1, h', fun _ => hlr⟩
          · exact (hmax (k.runAt Y hY) ⟨hkl.1.symm, hkl.2.1.symm, h', fun _ => rfl⟩).le
      · refine mono α k l hkl ?_
        unfold TE; rw [hk]; exact h
    · intro h
      cases hk : k.1.run with
      | false =>
          have := h k ⟨le_refl k, .inl ⟨k, le_refl k, le_refl k, hk⟩⟩
          unfold TE at this; rw [hk] at this
          exact .inr ⟨hk, this⟩
      | true =>
          obtain ⟨m, hkm, hm⟩ := k.exists_max
          have h := h m ⟨hkm, .inr hm⟩
          have hfr := PPt.fr_eq hkm
          have h₁ : k.1.𝒞 = m.1.𝒞 := hkm.1
          have h₂ : k.1.ℰ = m.1.ℰ := hkm.2.1
          unfold TE at h; rw [hkm.2.2.2 hk, ← hfr, ← h₁, ← h₂] at h
          exact .inl ⟨hk, _, Finset.mem_image_of_mem _ (h₁ ▸ m.1.mem),
            (he _ _ _).2 hkm.2.2.1, h⟩

end Enc

/-! ## 4. Every up-set of points is defined by an `∨`-free formula -/

theorem tr_conj {𝒞 ℰ : Finset (Finset String)} {m X} :
    ∀ l, Tr 𝒞 ℰ (conj l) m X ↔ ∀ p ∈ l, p ∈ X
  | [] => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩⟩
  | q :: l => by
      rw [List.forall_mem_cons, ← tr_conj (𝒞 := 𝒞) (ℰ := ℰ) (m := m) l]; exact Iff.rfl

theorem define_states {𝒞 ℰ : Finset (Finset String)} (hc : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ⊆ Y ∨ Y ⊆ X)
    {A : Set (Finset String)} (hA : ∀ X ∈ A, ∀ Y ∈ 𝒞, X ⊆ Y → Y ∈ A) :
    ∃ θ, OrFree θ ∧ ∀ X ∈ 𝒞, ∀ m, Tr 𝒞 ℰ θ m X ↔ X ∈ A := by
  classical
  by_cases h : (𝒞.filter (· ∈ A)).Nonempty
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ Finset.card h
    obtain ⟨ha𝒞, haA⟩ := Finset.mem_filter.1 ha
    refine ⟨conj a.toList, (flat_conj _).1, fun X hX m => (tr_conj _).trans ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact hA a haA X hX fun p hp => h p (Finset.mem_toList.2 hp)
    · intro p hp
      have hp := Finset.mem_toList.1 hp
      rcases hc a ha𝒞 X hX with h' | h'
      · exact h' hp
      · rw [Finset.eq_of_subset_of_card_le h' (hmin X (Finset.mem_filter.2 ⟨hX, h⟩))]; exact hp
  · exact ⟨.falsePLL, trivial, fun X hX _ => ⟨fun h => h.elim, fun h' =>
      h ⟨X, Finset.mem_filter.2 ⟨hX, h'⟩⟩⟩⟩

theorem define_up {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) (hp : Proper 𝒞 ℰ)
    {A B : Set (Finset String)} (hA : ∀ X ∈ A, ∀ Y ∈ 𝒞, X ⊆ Y → Y ∈ A)
    (hB : ∀ X ∈ B, ∀ Y ∈ ℰ, X ⊆ Y → Y ∈ B) (hBA : B ⊆ A) :
    ∃ ψ, OrFree ψ ∧ (∀ X ∈ 𝒞, Tr 𝒞 ℰ ψ true X ↔ X ∈ A) ∧
      ∀ X ∈ ℰ, Tr 𝒞 ℰ ψ false X ↔ X ∈ B := by
  obtain ⟨θ, hθ, hθA⟩ := define_states (ℰ := ℰ) hF.1 hA
  -- `B'`: above `B`, or the last state
  let B' : Set (Finset String) := {X | (∃ Z ∈ B, Z ⊆ X) ∨ ∀ Y ∈ 𝒞, X ⊆ Y → Y = X}
  obtain ⟨η, hη, hηB⟩ := define_states (ℰ := ℰ) hF.1 (A := B') (by
    rintro X (⟨Z, hZ, h⟩ | h) Y hY hXY
    · exact .inl ⟨Z, hZ, h.trans hXY⟩
    · rw [h Y hY hXY]; exact .inr h)
  have hB' : ∀ X ∈ ℰ, X ∈ B' ↔ X ∈ B := by
    refine fun X hX => ⟨?_, fun h => .inl ⟨X, h, fun _ h => h⟩⟩
    rintro (⟨Z, hZ, h⟩ | h)
    · exact hB Z hZ X hX h
    · obtain ⟨Y, hY, hXY⟩ := hp X hX
      exact absurd (h Y hY hXY.subset) hXY.ne'
  have last : ∀ X ∈ 𝒞, ∃ Y ∈ 𝒞, X ⊆ Y ∧ Tr 𝒞 ℰ η true Y := by
    classical
    intro X hX
    obtain ⟨Y, hY, hmax⟩ := Finset.exists_max_image 𝒞 Finset.card ⟨X, hX⟩
    have hlast : ∀ Z ∈ 𝒞, Z ⊆ Y := fun Z hZ => by
      rcases hF.1 Z hZ Y hY with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmax Z hZ)).symm.subset
    exact ⟨Y, hY, hlast X hX, (hηB Y hY true).2
      (.inr fun Z hZ h => (hlast Z hZ).antisymm h)⟩
  have hrun : ∀ X : Finset String, ∀ Y ∈ 𝒞, X ⊆ Y → Tr 𝒞 ℰ (notPLL (notPLL η)) true Y →
      Tr 𝒞 ℰ (.somehow η) true Y := fun _ Y hY _ _ => .inl ⟨rfl, last Y hY⟩
  refine ⟨.and θ (std η), ⟨hθ, ⟨⟨hη, trivial⟩, trivial⟩, hη⟩, fun X hX => ?_, fun X hX => ?_⟩
  · exact ⟨fun h => (hθA X hX _).1 h.1, fun h => ⟨(hθA X hX _).2 h, hrun X,
      fun h => Bool.noConfusion h⟩⟩
  · constructor
    · rintro ⟨_, _, h⟩
      have hnn : Tr 𝒞 ℰ (notPLL (notPLL η)) false X := by
        have key : ∀ Y ∈ 𝒞, ∀ m, ¬ Tr 𝒞 ℰ (notPLL η) m Y := fun Y hY m h => by
          obtain ⟨Z, hZ, hYZ, hη⟩ := last Y hY
          exact h.1 Z hZ hYZ hη
        exact ⟨fun Y hY _ h => key Y hY _ h, fun _ Y hY _ h => key Y (hF.2 hY) _ h⟩
      rcases h rfl X hX (fun _ h => h) hnn with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact (hB' X hX).1 ((hηB X (hF.2 hX) _).1 h)
    · refine fun h => ⟨(hθA X (hF.2 hX) _).2 (hBA h), hrun X, fun _ Y hY hXY _ =>
        .inr ⟨rfl, (hηB Y (hF.2 hY) _).2 ((hB' Y hY).2 (hB X h Y hY hXY))⟩⟩

section Define
variable {𝒱 : Finset String}

/-- Rename the atoms of `𝒱`, and add an atom for the frame. -/
def tagState (n : Nat) (X : Finset String) : Finset String :=
  insert (atomName "" (n + 1)) (X.image fun a => atomName a 0)

theorem tag_mem {m n : Nat} {X : Finset String} : atomName "" (m + 1) ∈ tagState n X ↔ m = n := by
  rw [tagState, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, _, h⟩)
    · exact Nat.succ.inj (atomName_inj h).2
    · exact absurd (atomName_inj h).2 (Nat.succ_ne_zero m).symm
  · rintro rfl; exact .inl rfl

theorem tag_subset {n : Nat} {X Y : Finset String} : tagState n X ⊆ tagState n Y ↔ X ⊆ Y := by
  constructor
  · intro h a ha
    rcases Finset.mem_insert.1 (h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)))
      with h' | h'
    · exact absurd (atomName_inj h').2 (Nat.succ_ne_zero n).symm
    · obtain ⟨b, hb, h'⟩ := Finset.mem_image.1 h'
      exact (atomName_inj h').1 ▸ hb
  · exact fun h => Finset.insert_subset_insert _ (Finset.image_subset_image h)

theorem tag_inj {n : Nat} {X Y : Finset String} (h : tagState n X = tagState n Y) : X = Y :=
  (tag_subset.1 h.subset).antisymm (tag_subset.1 h.symm.subset)

/-- The conjunction of a list. -/
def bigAnd : List PLLFormula → PLLFormula
  | [] => .ifThen .falsePLL .falsePLL
  | χ :: l => .and χ (bigAnd l)

theorem bigAnd_orFree : ∀ l : List PLLFormula, (∀ χ ∈ l, OrFree χ) → OrFree (bigAnd l)
  | [], _ => ⟨trivial, trivial⟩
  | χ :: l, h => ⟨h χ (List.mem_cons_self ..),
      bigAnd_orFree l fun χ h' => h χ (List.mem_cons_of_mem _ h')⟩

theorem IsTruth.bigAnd {T : PLLFormula → PPt 𝒱 → Prop} (hT : IsTruth T) (k : PPt 𝒱) :
    ∀ l : List PLLFormula, T (bigAnd l) k ↔ ∀ χ ∈ l, T χ k
  | [] => ⟨fun _ _ h => (List.not_mem_nil h).elim,
      fun _ => (hT.imp _ _ k).2 fun _ _ h => h⟩
  | χ :: l => by rw [List.forall_mem_cons, ← hT.bigAnd k l]; exact hT.and _ _ k

theorem define_upset {code : Fr 𝒱 → Nat} (hcode : Function.Injective code)
    {D : Set (PPt 𝒱)} (hD : IsUp D) :
    ∃ χ, OrFree χ ∧ ∀ k, TE (fun j => tagState (code j)) χ k ↔ k ∈ D := by
  classical
  have hT := isTruth_TE (𝒱 := 𝒱) (e := fun j => tagState (code j)) fun _ _ _ => tag_subset
  have one : ∀ j : Fr 𝒱, ∃ ψ, OrFree ψ ∧ ∀ k : PPt 𝒱, k.fr = j →
      (TE (fun j => tagState (code j)) ψ k ↔ k ∈ D) := by
    intro j
    by_cases hj : ∃ k : PPt 𝒱, k.fr = j
    · obtain ⟨k₀, rfl⟩ := hj
      let f := tagState (code k₀.fr)
      have up : ∀ (m : Bool) (k : PPt 𝒱), k.fr = k₀.fr → ∀ (Y : Finset String) (l : PPt 𝒱),
          l.fr = k₀.fr → l.1.X.1 = Y → k.1.X.1 ⊆ Y → (k.1.run = true → l.1.run = true) →
          k ∈ D → l ∈ D := fun _ k hk Y l hl hY hXY hr hkD =>
        hD k hkD l ⟨(Prod.ext_iff.1 (hk.trans hl.symm)).1, (Prod.ext_iff.1 (hk.trans hl.symm)).2,
          by rw [hY]; exact hXY, hr⟩
      obtain ⟨ψ, hψ, h₁, h₂⟩ := define_up (isFrame_image (f := f) k₀.1.frame fun _ _ => tag_subset)
        (by
          intro _ hX'
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hX'
          obtain ⟨Y, hY, hXY⟩ := k₀.2 X hX
          exact ⟨f Y, Finset.mem_image_of_mem _ hY, (tag_subset.2 hXY.subset).ssubset_of_ne
            fun h => hXY.ne (tag_inj h)⟩)
        (A := {Z | ∃ k ∈ D, k.fr = k₀.fr ∧ k.1.run = true ∧ Z = f k.1.X.1})
        (B := {Z | ∃ k ∈ D, k.fr = k₀.fr ∧ k.1.run = false ∧ Z = f k.1.X.1})
        (by
          rintro _ ⟨k, hk, hkj, hr, rfl⟩ _ hY' hXY
          obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
          exact ⟨k₀.runAt Y hY, up true k hkj Y _ rfl rfl (tag_subset.1 hXY) (fun _ => rfl) hk,
            rfl, rfl, rfl⟩)
        (by
          rintro _ ⟨k, hk, hkj, hr, rfl⟩ _ hY' hXY
          obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
          exact ⟨k₀.waitAt Y hY, up true k hkj Y _ rfl rfl (tag_subset.1 hXY)
            (fun h => by rw [hr] at h; cases h) hk, rfl, rfl, rfl⟩)
        (by
          rintro _ ⟨k, hk, hkj, hr, rfl⟩
          have hX : k.1.X.1 ∈ k₀.1.𝒞.1 := by
            have : k.1.𝒞 = k₀.1.𝒞 := (Prod.ext_iff.1 hkj).1
            rw [← this]; exact k.1.mem
          exact ⟨k₀.runAt _ hX, up true k hkj _ _ rfl rfl (fun _ h => h) (fun _ => rfl) hk,
            rfl, rfl, rfl⟩)
      refine ⟨ψ, hψ, ?_⟩
      rintro ⟨⟨𝒞, ℰ, m, X, hF, hX, hw⟩, hp⟩ hk
      obtain ⟨⟨𝒞₀, ℰ₀, m₀, X₀, hF₀, hX₀, hw₀⟩, hp₀⟩ := k₀
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
      have same : ∀ k : PPt 𝒱, k.fr = (𝒞, ℰ) → k.1.run = m → f X.1 = f k.1.X.1 →
          k = ⟨⟨𝒞, ℰ, m, X, hF, hX, hw⟩, hp⟩ := fun k h₁ h₂ h₃ => Subtype.ext
        (Pt.ext' (Prod.ext_iff.1 h₁).1 (Prod.ext_iff.1 h₁).2 h₂ (Subtype.ext (tag_inj h₃).symm))
      cases m with
      | true =>
          refine (h₁ _ (Finset.mem_image_of_mem _ hX)).trans ⟨?_, fun h => ⟨_, h, rfl, rfl, rfl⟩⟩
          rintro ⟨k, hkD, h, hr, hX⟩
          exact same k h hr hX ▸ hkD
      | false =>
          refine (h₂ _ (Finset.mem_image_of_mem _ (hw rfl))).trans
            ⟨?_, fun h => ⟨_, h, rfl, rfl, rfl⟩⟩
          rintro ⟨k, hkD, h, hr, hX⟩
          exact same k h hr hX ▸ hkD
    · exact ⟨.falsePLL, trivial, fun k hk => (hj ⟨k, hk⟩).elim⟩
  choose ψ hψ hψD using one
  refine ⟨bigAnd ((Finset.univ : Finset (Fr 𝒱)).toList.map fun j =>
    .ifThen (.prop (atomName "" (code j + 1))) (ψ j)), bigAnd_orFree _ fun χ hχ => ?_, fun k => ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hχ
    exact ⟨trivial, hψ j⟩
  · rw [hT.bigAnd k]
    constructor
    · intro h
      exact (hψD k.fr k rfl).1 ((hT.imp _ _ k).1 (h _ (List.mem_map.2
        ⟨k.fr, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)) k le_rfl (tag_mem.2 rfl))
    · rintro hk _ hχ
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hχ
      refine (hT.imp _ _ k).2 fun l hl hj => ?_
      obtain rfl : j = l.fr := hcode (tag_mem.1 hj)
      exact (hψD l.fr l rfl).2 (hD k hk l hl)

end Define

/-! ## 5. The characterisation -/

/-- **Kripke semantics.**  A formula is in the substitution-closed logic of
circuits iff it is valid in every model `upModel 𝒱`. -/
theorem schemValid_iff_frames (φ : PLLFormula) :
    SchemValid φ ↔ ∀ (𝒱 : Finset String) (v : String → Set (Set (PPt 𝒱)))
      (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a) (U : (upModel 𝒱 v hv).W),
      (upModel 𝒱 v hv).force U φ := by
  classical
  constructor
  · intro h 𝒱 v hv U
    obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Fr 𝒱)
    have hT := isTruth_TE (𝒱 := 𝒱) (e := fun j => tagState (code j)) fun _ _ _ => tag_subset
    choose χ hχ hχD using fun D : (upModel 𝒱 v hv).W => define_upset hcode D.2.2
    have : Fintype (upModel 𝒱 v hv).W := Fintype.ofFinite _
    let l : String → List PLLFormula := fun a =>
      ((Finset.univ.filter fun D : (upModel 𝒱 v hv).W => D.1 ∈ v a).toList).map χ
    have hl : ∀ a, ∀ ξ ∈ l a, OrFree ξ := fun a ξ hξ => by
      obtain ⟨D, _, rfl⟩ := List.mem_map.1 hξ; exact hχ D
    have hvσ : ∀ a (U : (upModel 𝒱 v hv).W), U.1 ∈ v a ↔
        ∃ α ∈ nf (bigOr (l a)), ∀ k ∈ U.1, TE (fun j => tagState (code j)) α k := by
      intro a U
      rw [hT.nf_bigOr U.2.1 _ (hl a)]
      constructor
      · exact fun h => ⟨χ U, List.mem_map.2 ⟨U, Finset.mem_toList.2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), rfl⟩, fun k hk => (hχD U k).2 hk⟩
      · rintro ⟨_, hξ, h⟩
        obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hξ
        exact hv a D.1 U.1 (fun k hk => (hχD D k).1 (h k hk))
          (Finset.mem_filter.1 (Finset.mem_toList.1 hD)).2
    obtain ⟨α, hα, hα', _⟩ := exists_derivable
      (𝒱 := (atoms (subst (fun a => bigOr (l a)) φ)).toFinset)
      ((unboundedValid_iff _).1 (h fun a => bigOr (l a)) _ pos Set.univ _)
      fun p hp => List.mem_toFinset.2 hp
    refine (hT.force_iff _ hvσ φ U).2 ⟨α, hα, fun k _ => ?_⟩
    have h := hα' _ _ (isFrame_image (f := tagState (code k.fr)) k.1.frame fun _ _ => tag_subset)
    unfold TE
    cases hk : k.1.run with
    | true => exact h.1 _ (Finset.mem_image_of_mem _ k.1.mem)
    | false => exact h.2 _ (Finset.mem_image_of_mem _ (k.1.wait hk))
  · intro h σ
    let 𝒱 := (atoms (subst σ φ)).toFinset
    have hT := isTruth_TE (𝒱 := 𝒱) (e := fun _ X => X) fun _ _ _ => Iff.rfl
    refine (unboundedValid_iff_frames (𝒱 := 𝒱) fun _ hp => List.mem_toFinset.2 hp).2 ?_
    let k₀ : PPt 𝒱 := ⟨⟨⟨{∅}, by simp⟩, ⟨∅, by simp⟩, true, ⟨∅, by simp⟩,
      ⟨by simp, by simp⟩, by simp, fun h => Bool.noConfusion h⟩,
      fun X hX => absurd hX (Finset.notMem_empty X)⟩
    obtain ⟨α, hα, h⟩ := (hT.force_iff σ
      (v := fun a => {U | ∃ α ∈ nf (σ a), ∀ k ∈ U, TE (fun _ X => X) α k})
      (hv := fun _ _ _ hE ⟨α, hα, h⟩ => ⟨α, hα, fun k hk => h k (hE hk)⟩)
      (fun _ _ => Iff.rfl) φ ⟨Set.univ, ⟨k₀, trivial⟩, fun _ _ _ _ => trivial⟩).1 (h _ _ _ _)
    refine ⟨α, hα, frameValid_of_proper fun 𝒞 h𝒞 ℰ hℰ hF hp => ⟨fun X hX => ?_, fun X hX => ?_⟩⟩
    · have := h ⟨⟨⟨𝒞, h𝒞⟩, ⟨ℰ, hℰ⟩, true, ⟨X, Finset.mem_powerset.1 h𝒞 hX⟩, hF, hX,
        fun h => Bool.noConfusion h⟩, hp⟩ trivial
      simpa only [TE, Finset.image_id'] using this
    · have := h ⟨⟨⟨𝒞, h𝒞⟩, ⟨ℰ, hℰ⟩, false, ⟨X, Finset.mem_powerset.1 hℰ hX⟩, hF, hF.2 hX,
        fun _ => hX⟩, hp⟩ trivial
      simpa only [TE, Finset.image_id'] using this

end PLLND.Circuits

#axioms_within PLLND.Circuits.IsTruth.force_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.define_upset [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.schemValid_iff_frames [propext, Classical.choice, Quot.sound]
