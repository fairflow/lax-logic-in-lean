import LaxLogic.PLL.PST.Undecidability.Statements

/-!
# PST, stage 5, task 10: the canonical-formula criterion for ML (proof)

Proves `CanonCriterion` (U1 of `Statements.lean`):

    ¬ KripkeValid (canon P r D)  ↔  Cover P D

following the operator's design in `campaign/brief-5-10.md`.

1. Formula facts: `force_conjAll`, `force_iff'`, `mem_upsets`, `pa_inj`,
   `force_somehow` (`◯` is transparent in a Medvedev model), and
   `force_Delta` (`Δ(P, D)` holds iff each of its clauses does).
2. Transfer along an injective map `g`: `force_image`, with the valuation
   `pullV g v` and the image world `imgW g S`.
3. Validity at the root: not stated separately; its two uses are inlined in
   `canonCriterion` (the subtype of a world's points, and `Finite.equivFin`).
4. From a cover to a countermodel: `canon_refuted_of_cover`, with the
   valuation `coverV f` (`coverV_pa`: `p_a` holds at `D` iff `f[↑D] ⊆ a`) and
   `coverDelta` (every clause of `Δ` holds everywhere; the `∪` clause is
   `union_split`, which uses `ZCDC`).
5. From a countermodel to a cover: `cover_of_refuted`, with `upA` (the set
   `A(D)`), `force_pa_iff` (`p_a` holds at `D` iff `A(D) ⊆ a`, for upsets
   `a`), the back property `upA_back`, and the partial map `domF`
   (`domF_pem`, `domF_onto`, `domF_cofinal`, `domF_zcdc`).
6. U1: `canonCriterion`.
-/

open PLLFormula PLLND.Circuits

namespace PLLND.PST.Undec

/-! ## 1. Formula facts -/

theorem force_conjAll (C : ConstraintModel) (w : C.W) :
    ∀ l : List PLLFormula, C.force w (conjAll l) ↔ ∀ φ ∈ l, C.force w φ
  | [] => ⟨fun _ φ h => (by cases h), fun _ _ _ h => h⟩
  | φ :: l => by
      rw [List.forall_mem_cons, ← force_conjAll C w l]
      exact Iff.rfl

theorem force_iff' (C : ConstraintModel) (w : C.W) (A B : PLLFormula) :
    C.force w (iff' A B) ↔ ∀ u, C.Ri w u → (C.force u A ↔ C.force u B) :=
  ⟨fun h u hu => ⟨h.1 u hu, h.2 u hu⟩,
    fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩⟩

theorem mem_upsets {P : Type} [PartialOrder P] [Finite P] {a : Set P} :
    a ∈ upsets P ↔ IsUpperSet a := by
  simp only [upsets, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, Equiv.symm_apply_apply _ a⟩, h⟩⟩

theorem pa_inj {P : Type} [Finite P] {a b : Set P} (h : pa a = pa b) : a = b := by
  have h1 := (atomName_inj (PLLFormula.prop.inj h)).2
  exact (Finite.equivFin (Set P)).injective (Fin.ext h1)

/-- In a Medvedev model `◯` is transparent. -/
theorem force_somehow {V : Type} {v : String → Set (Set V)}
    {hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a} (D : World V) (φ : PLLFormula) :
    (medvedevModel V v hv).force D (.somehow φ) ↔ (medvedevModel V v hv).force D φ := by
  constructor
  · intro h
    obtain ⟨u, hu, h'⟩ := h D (fun _ hx => hx)
    exact (show u = D from hu) ▸ h'
  · intro h E hE
    exact ⟨E, rfl, (medvedevModel V v hv).force_hered hE h⟩

/-! ## 2. Transfer along an injective map -/

section Transfer

variable {V U : Type}

/-- The valuation pulled back along `g`. -/
def pullV (g : V → U) (v : String → Set (Set U)) : String → Set (Set V) :=
  fun s => {S | g '' S ∈ v s}

theorem pullV_hered (g : V → U) {v : String → Set (Set U)}
    (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a) :
    ∀ a D E, E ⊆ D → D ∈ pullV g v a → E ∈ pullV g v a :=
  fun a _ _ hED hD => hv a _ _ (Set.image_mono hED) hD

/-- The image of a world. -/
def imgW (g : V → U) (S : World V) : World U := ⟨g '' S.1, S.2.image g⟩

theorem imgW_surj {g : V → U} (hg : Function.Injective g) (S : World V) (F : World U)
    (hF : F.1 ⊆ g '' S.1) : ∃ E : World V, E.1 ⊆ S.1 ∧ imgW g E = F := by
  have hne : (g ⁻¹' F.1).Nonempty := by
    obtain ⟨y, hy⟩ := F.2
    obtain ⟨x, -, rfl⟩ := hF hy
    exact ⟨x, hy⟩
  refine ⟨⟨g ⁻¹' F.1, hne⟩, fun x hx => ?_, Subtype.ext ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hF hx
    exact hg hxy ▸ hy
  · exact Set.image_preimage_eq_of_subset (hF.trans (Set.image_subset_range g S.1))

theorem force_image {g : V → U} (hg : Function.Injective g) {v : String → Set (Set U)}
    (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a) (φ : PLLFormula) :
    ∀ S : World V, (medvedevModel V (pullV g v) (pullV_hered g hv)).force S φ ↔
      (medvedevModel U v hv).force (imgW g S) φ := by
  induction φ with
  | prop a => exact fun S => Iff.rfl
  | falsePLL => exact fun S => ⟨fun h => (h : False).elim, fun h => (h : False).elim⟩
  | and φ ψ ihφ ihψ => exact fun S => and_congr (ihφ S) (ihψ S)
  | or φ ψ ihφ ihψ => exact fun S => or_congr (ihφ S) (ihψ S)
  | ifThen φ ψ ihφ ihψ =>
      intro S
      constructor
      · intro h F hF hφ
        obtain ⟨E, hES, rfl⟩ := imgW_surj hg S F hF
        exact (ihψ E).1 (h E hES ((ihφ E).2 hφ))
      · intro h E hES hφ
        exact (ihψ E).2 (h (imgW g E) (Set.image_mono hES) ((ihφ E).1 hφ))
  | somehow φ ih =>
      intro S
      rw [force_somehow, force_somehow]
      exact ih S

end Transfer

/-! ## The clauses of `Δ(P, D)` -/

section Delta

variable {P : Type} [PartialOrder P] [Finite P]

theorem mem_pairClauses (R : Set P → Set P → Prop) (a b : Set P) (φ : PLLFormula) :
    φ ∈ pairClauses R a b ↔ φ = iff' (pa (a ∩ b)) ((pa a).and (pa b)) ∨
      φ = iff' (pa (himp a b)) ((pa a).ifThen (pa b)) ∨
      (R a b ∧ φ = iff' (pa (a ∪ b)) ((pa a).or (pa b))) := by
  unfold pairClauses
  by_cases h : R a b
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

/-- `Δ(P, R)` holds at a world iff each of its clauses does. -/
theorem force_Delta (C : ConstraintModel) (w : C.W) (R : Set P → Set P → Prop) :
    C.force w (Delta P R) ↔
      C.force w (notPLL (pa (∅ : Set P))) ∧ C.force w (pa (Set.univ : Set P)) ∧
      ∀ a b : Set P, IsUpperSet a → IsUpperSet b →
        C.force w (iff' (pa (a ∩ b)) ((pa a).and (pa b))) ∧
        C.force w (iff' (pa (himp a b)) ((pa a).ifThen (pa b))) ∧
        (R a b → C.force w (iff' (pa (a ∪ b)) ((pa a).or (pa b)))) := by
  rw [Delta, force_conjAll]
  constructor
  · intro h
    have hp : ∀ a b, IsUpperSet a → IsUpperSet b → ∀ φ ∈ pairClauses R a b, C.force w φ :=
      fun a b ha hb φ hφ => h φ (List.mem_append.2 (.inr (List.mem_flatMap.2
        ⟨a, mem_upsets.2 ha, List.mem_flatMap.2 ⟨b, mem_upsets.2 hb, hφ⟩⟩)))
    refine ⟨h _ (by simp), h _ (by simp), fun a b ha hb =>
      ⟨hp a b ha hb _ ((mem_pairClauses R a b _).2 (.inl rfl)),
        hp a b ha hb _ ((mem_pairClauses R a b _).2 (.inr (.inl rfl))),
        fun hab => hp a b ha hb _ ((mem_pairClauses R a b _).2 (.inr (.inr ⟨hab, rfl⟩)))⟩⟩
  · rintro ⟨h1, h2, h3⟩ φ hφ
    rcases List.mem_append.1 hφ with hφ | hφ
    · rcases List.mem_cons.1 hφ with rfl | hφ
      · exact h1
      · rcases List.mem_cons.1 hφ with rfl | hφ
        · exact h2
        · cases hφ
    · obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
      obtain ⟨b, hb, hφ⟩ := List.mem_flatMap.1 hφ
      obtain ⟨c1, c2, c3⟩ := h3 a b (mem_upsets.1 ha) (mem_upsets.1 hb)
      rcases (mem_pairClauses R a b φ).1 hφ with rfl | rfl | ⟨hab, rfl⟩
      · exact c1
      · exact c2
      · exact c3 hab

omit [Finite P] in
/-- The Heyting implication of `Up(P)` is an upset. -/
theorem himp_upper (a b : Set P) : IsUpperSet (himp a b) :=
  fun _ _ hle hx q' hq' => hx q' (hle.trans hq')

/-- Below every point of a set lies a minimal point of the set (`P` is finite). -/
theorem exists_minSet_le {A : Set P} {x : P} (hx : x ∈ A) :
    ∃ m, m ≤ x ∧ m ∈ minSet A := by
  obtain ⟨m, hmx, hm⟩ := Finite.exists_le_minimal (p := (· ∈ A)) hx
  exact ⟨m, hmx, hm.1, fun q hq hqm => le_antisymm hqm (hm.2 hq hqm)⟩

omit [Finite P] in
theorem minSet_antichain (A : Set P) : IsAntichain (· ≤ ·) (minSet A) := by
  intro x hx y hy hxy hle
  exact hxy (hy.2 x hx.1 hle)

end Delta

/-! ## 4. From a cover to a countermodel -/

section CoverToModel

variable {V : Type} {P : Type} [PartialOrder P] [Finite P]

/-- The valuation of a cover: `p_a` holds at `S` iff every value of `f` at a
world inside `S` is in `a`. -/
def coverV (f : World V → Option P) : String → Set (Set V) :=
  fun s => {S | ∀ a : Set P, atomName "u" (setIdx a) = s →
    ∀ E : World V, E.1 ⊆ S → ∀ q, f E = some q → q ∈ a}

omit [PartialOrder P] in
theorem coverV_hered (f : World V → Option P) :
    ∀ a D E, E ⊆ D → D ∈ coverV f a → E ∈ coverV f a :=
  fun _ _ _ hED hD a' ha' E hE q hq => hD a' ha' E (hE.trans hED) q hq

omit [PartialOrder P] in
theorem coverV_pa (f : World V → Option P) (D : World V) (a : Set P) :
    (medvedevModel V (coverV f) (coverV_hered f)).force D (pa a) ↔ coneImg f D ⊆ a := by
  constructor
  · rintro h q ⟨E, hE, hq⟩
    exact h a rfl E hE q hq
  · intro h a' ha' E hE q hq
    obtain rfl : a' = a := pa_inj (congrArg PLLFormula.prop ha')
    exact h ⟨E, hE, hq⟩

omit [PartialOrder P] [Finite P] in
theorem coneImg_mono (f : World V → Option P) {D E : World V} (h : E.1 ⊆ D.1) :
    coneImg f E ⊆ coneImg f D :=
  fun _ ⟨F, hF, hq⟩ => ⟨F, hF.trans h, hq⟩

omit [Finite P] in
theorem coneImg_upper {f : World V → Option P} (hf : IsPEM f) (D : World V) :
    IsUpperSet (coneImg f D) := by
  rintro q q' hle ⟨E, hE, hq⟩
  obtain ⟨E', hE', hq'⟩ := hf.pe2 q' hq hle
  exact ⟨E', hE'.trans hE, hq'⟩

omit [PartialOrder P] [Finite P] in
theorem coneImg_nonempty {f : World V → Option P} (hc : Cofinal f) (D : World V) :
    (coneImg f D).Nonempty := by
  obtain ⟨E, hE, p, hp⟩ := hc D
  exact ⟨p, E, hE, hp⟩

omit [Finite P] in
theorem coneImg_of_some {f : World V → Option P} (hf : IsPEM f) {D : World V} {p : P}
    (hp : f D = some p) : coneImg f D = Set.Ici p := by
  ext q
  constructor
  · rintro ⟨E, hE, hq⟩
    exact hf.pe1 hE hp hq
  · intro hq
    exact hf.pe2 q hp hq

omit [PartialOrder P] [Finite P] in
theorem coneImg_root [Nonempty V] {f : World V → Option P} (ho : POnto f) :
    coneImg f ⟨Set.univ, Set.univ_nonempty⟩ = Set.univ :=
  Set.eq_univ_of_forall fun q =>
    let ⟨D, hD⟩ := ho q
    ⟨D, Set.subset_univ _, hD⟩

/-- The `∪` clause: where the cone image is covered by two upsets related by
`R`, it lies in one of them. -/
theorem union_split {R : Set P → Set P → Prop}
    (hR : ∀ U W, R U W → IsUpperSet U ∧ IsUpperSet W) {f : World V → Option P}
    (hf : IsPEM f) (hz : ZCDC f R) {a b : Set P} (hab : R a b) (E : World V)
    (h : coneImg f E ⊆ a ∪ b) : coneImg f E ⊆ a ∨ coneImg f E ⊆ b := by
  obtain ⟨ha, hb⟩ := hR a b hab
  by_cases hd : ∃ p, f E = some p
  · obtain ⟨p, hp⟩ := hd
    rw [coneImg_of_some hf hp] at h ⊢
    rcases h Set.self_mem_Ici with hpa | hpb
    · exact .inl fun q hq => ha hq hpa
    · exact .inr fun q hq => hb hq hpb
  · by_contra hne
    rw [not_or, Set.not_subset, Set.not_subset] at hne
    obtain ⟨⟨x, hxA, hxa⟩, ⟨y, hyA, hyb⟩⟩ := hne
    apply hz E hd
    obtain ⟨m₁, hm₁y, hm₁⟩ := exists_minSet_le hyA
    obtain ⟨m₂, hm₂x, hm₂⟩ := exists_minSet_le hxA
    have hm₁b : m₁ ∉ b := fun h' => hyb (hb hm₁y h')
    have hm₂a : m₂ ∉ a := fun h' => hxa (ha hm₂x h')
    exact ⟨a, b, hab, minSet_antichain _, fun m hm => h hm.1,
      ⟨m₁, hm₁, (h hm₁.1).resolve_right hm₁b, hm₁b⟩,
      ⟨m₂, hm₂, (h hm₂.1).resolve_left hm₂a, hm₂a⟩⟩

/-- Every clause of `Δ` holds at every world of the model of a cover. -/
theorem coverDelta {R : Set P → Set P → Prop}
    (hR : ∀ U W, R U W → IsUpperSet U ∧ IsUpperSet W) {f : World V → Option P}
    (hf : IsPEM f) (hc : Cofinal f) (hz : ZCDC f R) (D : World V) :
    (medvedevModel V (coverV f) (coverV_hered f)).force D (Delta P R) := by
  rw [force_Delta]
  refine ⟨?_, ?_, fun a b ha hb => ⟨?_, ?_, fun hab => ?_⟩⟩
  · intro E _ h
    obtain ⟨q, hq⟩ := coneImg_nonempty hc E
    exact absurd ((coverV_pa f E ∅).1 h hq) (Set.notMem_empty q)
  · exact (coverV_pa f D _).2 (Set.subset_univ _)
  · refine (force_iff' _ _ _ _).2 fun E _ => ?_
    show _ ↔ _ ∧ _
    rw [coverV_pa, coverV_pa, coverV_pa]
    exact Set.subset_inter_iff
  · refine (force_iff' _ _ _ _).2 fun E _ => ?_
    rw [coverV_pa]
    constructor
    · intro h E' hE' h1
      rw [coverV_pa] at h1 ⊢
      intro q hq
      exact h (coneImg_mono f hE' hq) q le_rfl (h1 hq)
    · intro h q hq q' hqq' hq'a
      obtain ⟨E', hE', hfE'⟩ := coneImg_upper hf E hqq' hq
      have hA : coneImg f E' = Set.Ici q' := coneImg_of_some hf hfE'
      have h2 := h E' hE' ((coverV_pa f E' a).2 (by rw [hA]; exact fun x hx => ha hx hq'a))
      rw [coverV_pa, hA] at h2
      exact h2 Set.self_mem_Ici
  · refine (force_iff' _ _ _ _).2 fun E _ => ?_
    show _ ↔ _ ∨ _
    rw [coverV_pa, coverV_pa, coverV_pa]
    exact ⟨union_split hR hf hz hab E, fun h => h.elim
      (fun h => h.trans Set.subset_union_left) (fun h => h.trans Set.subset_union_right)⟩

/-- **Step 4.**  The model of a cover refutes the canonical formula at its
root. -/
theorem canon_refuted_of_cover [Nonempty V] (r : P) {R : Set P → Set P → Prop}
    (hR : ∀ U W, R U W → IsUpperSet U ∧ IsUpperSet W) {f : World V → Option P}
    (hf : IsPEM f) (ho : POnto f) (hc : Cofinal f) (hz : ZCDC f R) :
    ¬ (medvedevModel V (coverV f) (coverV_hered f)).force ⟨Set.univ, Set.univ_nonempty⟩
      (canon P r R) := by
  intro h
  have h1 := h ⟨Set.univ, Set.univ_nonempty⟩ (fun _ hx => hx) (coverDelta hR hf hc hz _)
  rw [coverV_pa, coneImg_root ho] at h1
  exact h1 (Set.mem_univ r) rfl

end CoverToModel

/-! ## 5. From a countermodel to a cover -/

section ModelToCover

variable {P : Type} [PartialOrder P] [Finite P] {R : Set P → Set P → Prop}
  {V : Type} {v : String → Set (Set V)} {hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a}

variable (P v hv) in
/-- `A(D)`: the points that lie in every upset whose atom is forced at `D`. -/
def upA (D : World V) : Set P :=
  {q | ∀ a : Set P, IsUpperSet a → (medvedevModel V v hv).force D (pa a) → q ∈ a}

theorem upA_upper (D : World V) : IsUpperSet (upA P v hv D) :=
  fun _ _ hle hq a ha hfa => ha hle (hq a ha hfa)

theorem upA_anti {D E : World V} (h : E.1 ⊆ D.1) : upA P v hv E ⊆ upA P v hv D :=
  fun _ hq a ha hfa => hq a ha ((medvedevModel V v hv).force_hered h hfa)

section Clauses

variable (hΔ : ∀ D : World V, (medvedevModel V v hv).force D (Delta P R))
include hΔ

theorem cl_empty (D : World V) : ¬ (medvedevModel V v hv).force D (pa (∅ : Set P)) :=
  fun h => ((force_Delta (medvedevModel V v hv) D R).1 (hΔ D)).1 D (fun _ hx => hx) h

theorem cl_univ (D : World V) : (medvedevModel V v hv).force D (pa (Set.univ : Set P)) :=
  ((force_Delta (medvedevModel V v hv) D R).1 (hΔ D)).2.1

theorem cl_pair (D : World V) {a b : Set P} (ha : IsUpperSet a) (hb : IsUpperSet b) :
    (medvedevModel V v hv).force D (iff' (pa (a ∩ b)) ((pa a).and (pa b))) ∧
    (medvedevModel V v hv).force D (iff' (pa (himp a b)) ((pa a).ifThen (pa b))) ∧
    (R a b → (medvedevModel V v hv).force D (iff' (pa (a ∪ b)) ((pa a).or (pa b)))) :=
  ((force_Delta (medvedevModel V v hv) D R).1 (hΔ D)).2.2 a b ha hb

theorem cl_inter (D : World V) {a b : Set P} (ha : IsUpperSet a) (hb : IsUpperSet b) :
    (medvedevModel V v hv).force D (pa (a ∩ b)) ↔
      (medvedevModel V v hv).force D (pa a) ∧ (medvedevModel V v hv).force D (pa b) :=
  (force_iff' (medvedevModel V v hv) D _ _).1 (cl_pair hΔ D ha hb).1 D (fun _ hx => hx)

theorem cl_himp (D : World V) {a b : Set P} (ha : IsUpperSet a) (hb : IsUpperSet b) :
    (medvedevModel V v hv).force D (pa (himp a b)) ↔
      ∀ E : World V, E.1 ⊆ D.1 → (medvedevModel V v hv).force E (pa a) →
        (medvedevModel V v hv).force E (pa b) :=
  (force_iff' (medvedevModel V v hv) D _ _).1 (cl_pair hΔ D ha hb).2.1 D (fun _ hx => hx)

theorem cl_union (hR : ∀ U W, R U W → IsUpperSet U ∧ IsUpperSet W) (D : World V)
    {a b : Set P} (hab : R a b) :
    (medvedevModel V v hv).force D (pa (a ∪ b)) ↔
      (medvedevModel V v hv).force D (pa a) ∨ (medvedevModel V v hv).force D (pa b) :=
  (force_iff' (medvedevModel V v hv) D _ _).1
    ((cl_pair hΔ D (hR a b hab).1 (hR a b hab).2).2.2 hab) D (fun _ hx => hx)

/-- For upsets, `p_a` is forced at `D` iff `A(D) ⊆ a`. -/
theorem force_pa_iff (D : World V) {a : Set P} (ha : IsUpperSet a) :
    (medvedevModel V v hv).force D (pa a) ↔ upA P v hv D ⊆ a := by
  classical
  refine ⟨fun h q hq => hq a ha h, fun hsub => ?_⟩
  -- the intersection of a list of forced upsets is a forced upset (fold of the `∩` clause)
  have key : ∀ l : List (Set P),
      (∀ c ∈ l, IsUpperSet c ∧ (medvedevModel V v hv).force D (pa c)) →
      IsUpperSet {q | ∀ c ∈ l, q ∈ c} ∧
        (medvedevModel V v hv).force D (pa {q | ∀ c ∈ l, q ∈ c}) := by
    intro l
    induction l with
    | nil =>
        intro _
        have e : {q : P | ∀ c ∈ ([] : List (Set P)), q ∈ c} = Set.univ := by ext; simp
        rw [e]
        exact ⟨isUpperSet_univ, cl_univ hΔ D⟩
    | cons c l ih =>
        intro hl
        have e : {q : P | ∀ c' ∈ c :: l, q ∈ c'} = c ∩ {q | ∀ c' ∈ l, q ∈ c'} := by
          ext; simp
        obtain ⟨h1, h2⟩ := ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
        obtain ⟨hc1, hc2⟩ := hl c (by simp)
        rw [e]
        exact ⟨hc1.inter h1, (cl_inter hΔ D hc1 h1).2 ⟨hc2, h2⟩⟩
  let l := (upsets P).filter fun c => decide ((medvedevModel V v hv).force D (pa c))
  have eA : upA P v hv D = {q | ∀ c ∈ l, q ∈ c} := by
    ext q
    simp [l, upA, List.mem_filter, mem_upsets]
  obtain ⟨hA1, hA2⟩ := key l fun c hc => by
    simp [l, List.mem_filter, mem_upsets] at hc
    exact hc
  rw [← eA] at hA1 hA2
  have e2 : upA P v hv D ∩ a = upA P v hv D := Set.inter_eq_left.2 hsub
  have h3 := (cl_inter hΔ D hA1 ha).1 (by rw [e2]; exact hA2)
  exact h3.2

theorem upA_nonempty (D : World V) : (upA P v hv D).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact cl_empty hΔ D ((force_pa_iff hΔ D isUpperSet_empty).2 h.subset)

/-- **The back property**: a point of `A(D)` generates `A(E)` for some `E ⊆ D`. -/
theorem upA_back {D : World V} {q : P} (hq : q ∈ upA P v hv D) :
    ∃ E : World V, E.1 ⊆ D.1 ∧ upA P v hv E = Set.Ici q := by
  by_contra hne
  push Not at hne
  -- `q ∉ ↑q ⇒ ↑q∖{q}`, so `D` does not force `p_{↑q ⇒ ↑q∖{q}}`
  have h1 : ¬ (medvedevModel V v hv).force D (pa (himp (Set.Ici q) (Set.Ioi q))) :=
    fun h => lt_irrefl q ((force_pa_iff hΔ D (himp_upper _ _)).1 h hq q le_rfl Set.self_mem_Ici)
  apply h1
  rw [cl_himp hΔ D (isUpperSet_Ici q) (isUpperSet_Ioi q)]
  intro E hED hEa
  rw [force_pa_iff hΔ E (isUpperSet_Ici q)] at hEa
  rw [force_pa_iff hΔ E (isUpperSet_Ioi q)]
  intro x hx
  rcases (Set.mem_Ici.1 (hEa hx)).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    subst heq
    exact hne E hED
      (Set.Subset.antisymm hEa fun y hy => upA_upper E (Set.mem_Ici.1 hy) hx)

end Clauses

variable (P v hv) in
open Classical in
/-- The partial map: `D` goes to `q` when `A(D) = ↑q`. -/
noncomputable def domF (D : World V) : Option P :=
  if h : ∃ q, upA P v hv D = Set.Ici q then some h.choose else none

theorem domF_eq_some {D : World V} {q : P} :
    domF P v hv D = some q ↔ upA P v hv D = Set.Ici q := by
  unfold domF
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hq
      exact Set.Ici_injective (h.choose_spec.symm.trans hq)
  · constructor
    · intro h'
      cases h'
    · intro hq
      exact absurd ⟨q, hq⟩ h

section Clauses2

variable (hΔ : ∀ D : World V, (medvedevModel V v hv).force D (Delta P R))
include hΔ

theorem coneImg_domF (D : World V) : coneImg (domF P v hv) D = upA P v hv D := by
  ext q
  constructor
  · rintro ⟨E, hED, hE⟩
    rw [domF_eq_some] at hE
    exact upA_anti hED (by rw [hE]; exact Set.self_mem_Ici)
  · intro hq
    obtain ⟨E, hED, hE⟩ := upA_back hΔ hq
    exact ⟨E, hED, domF_eq_some.2 hE⟩

theorem domF_pem : IsPEM (domF P v hv) where
  pe1 := by
    intro D E p q hED hp hq
    rw [domF_eq_some] at hp hq
    have : q ∈ upA P v hv D := upA_anti hED (by rw [hq]; exact Set.self_mem_Ici)
    rw [hp] at this
    exact this
  pe2 := by
    intro D p q hp hpq
    rw [domF_eq_some] at hp
    have : q ∈ upA P v hv D := by rw [hp]; exact hpq
    obtain ⟨E, hED, hE⟩ := upA_back hΔ this
    exact ⟨E, hED, domF_eq_some.2 hE⟩
  pe3 := by
    intro D
    rw [coneImg_domF hΔ]
    simp only [domF_eq_some]

theorem domF_cofinal : Cofinal (domF P v hv) := by
  intro D
  obtain ⟨q, hq⟩ := upA_nonempty hΔ D
  obtain ⟨E, hED, hE⟩ := upA_back hΔ hq
  exact ⟨E, hED, q, domF_eq_some.2 hE⟩

theorem upA_root [Nonempty V] {r : P} (hr : ∀ q, r ≤ q)
    (hp : ¬ (medvedevModel V v hv).force ⟨Set.univ, Set.univ_nonempty⟩ (pa {q : P | q ≠ r})) :
    upA P v hv ⟨Set.univ, Set.univ_nonempty⟩ = Set.univ := by
  by_contra h
  have hr' : r ∉ upA P v hv ⟨Set.univ, Set.univ_nonempty⟩ := fun hr' =>
    h (Set.eq_univ_of_forall fun x => upA_upper _ (hr x) hr')
  have hup : IsUpperSet {q : P | q ≠ r} := fun x y hxy hx hy =>
    hx (le_antisymm (hxy.trans hy.le) (hr x))
  exact hp ((force_pa_iff hΔ _ hup).2 fun q hq (hqr : q = r) => hr' (hqr ▸ hq))

theorem domF_onto [Nonempty V]
    (hroot : upA P v hv ⟨Set.univ, Set.univ_nonempty⟩ = Set.univ) :
    POnto (domF P v hv) := by
  intro q
  have hq : q ∈ upA P v hv ⟨Set.univ, Set.univ_nonempty⟩ := by
    rw [hroot]; exact Set.mem_univ q
  obtain ⟨E, -, hE⟩ := upA_back hΔ hq
  exact ⟨E, domF_eq_some.2 hE⟩

theorem domF_zcdc (hR : ∀ U W, R U W → IsUpperSet U ∧ IsUpperSet W) :
    ZCDC (domF P v hv) R := by
  intro E _ hDD
  rw [coneImg_domF hΔ] at hDD
  obtain ⟨U, W, hUW, -, hsub, ⟨m₁, hm₁, hm₁U, hm₁W⟩, ⟨m₂, hm₂, hm₂W, hm₂U⟩⟩ := hDD
  obtain ⟨hU, hW⟩ := hR U W hUW
  have hAsub : upA P v hv E ⊆ U ∪ W := by
    intro x hx
    obtain ⟨m, hmx, hm⟩ := exists_minSet_le hx
    rcases hsub hm with h | h
    · exact .inl (hU hmx h)
    · exact .inr (hW hmx h)
  rcases (cl_union hΔ hR E hUW).1 ((force_pa_iff hΔ E (hU.union hW)).2 hAsub) with h | h
  · exact hm₂U ((force_pa_iff hΔ E hU).1 h hm₂.1)
  · exact hm₁W ((force_pa_iff hΔ E hW).1 h hm₁.1)

end Clauses2

/-- **Step 5.**  A Medvedev model whose root forces `Δ(P, R)` and not
`p_{P∖{r}}` gives a cover. -/
theorem cover_of_refuted [Finite V] [Nonempty V] {r : P} (hr : ∀ q, r ≤ q)
    (hR : ∀ U W, R U W → IsUpperSet U ∧ IsUpperSet W)
    (hΔ : (medvedevModel V v hv).force ⟨Set.univ, Set.univ_nonempty⟩ (Delta P R))
    (hp : ¬ (medvedevModel V v hv).force ⟨Set.univ, Set.univ_nonempty⟩
      (pa {q : P | q ≠ r})) :
    Cover P R := by
  have hΔ' : ∀ D : World V, (medvedevModel V v hv).force D (Delta P R) :=
    fun D => (medvedevModel V v hv).force_hered (fun x _ => Set.mem_univ x) hΔ
  exact ⟨V, inferInstance, inferInstance, domF P v hv, domF_pem hΔ',
    domF_onto hΔ' (upA_root hΔ' hr hp), domF_cofinal hΔ', domF_zcdc hΔ' hR⟩

end ModelToCover

/-! ## 6. U1 -/

/-- **U1** (Almeida–Knudstorp, Theorem 2.16, for our `KripkeValid`). -/
theorem canonCriterion : CanonCriterion := by
  intro P _ _ r hr R hR
  constructor
  · -- a refuting world `E` of a frame on `Fin n`; cut the frame down to `E`'s points
    intro h
    simp only [KripkeValid, not_forall] at h
    obtain ⟨n, v, hv, D, hD⟩ := h
    have hE : ∃ E : World (Fin n), E.1 ⊆ D.1 ∧
        (medvedevModel (Fin n) v hv).force E (Delta P R) ∧
        ¬ (medvedevModel (Fin n) v hv).force E (pa {q : P | q ≠ r}) := by
      by_contra hne
      push Not at hne
      exact hD fun E hE hΔ => hne E hE hΔ
    obtain ⟨E, -, hEΔ, hEp⟩ := hE
    haveI : Nonempty {x : Fin n // x ∈ E.1} := ⟨⟨E.2.some, E.2.some_mem⟩⟩
    have himg : imgW (Subtype.val : {x : Fin n // x ∈ E.1} → Fin n)
        ⟨Set.univ, Set.univ_nonempty⟩ = E :=
      Subtype.ext (by simp [imgW])
    have t1 := force_image (Subtype.val_injective (p := (· ∈ E.1))) hv (Delta P R)
      ⟨Set.univ, Set.univ_nonempty⟩
    have t2 := force_image (Subtype.val_injective (p := (· ∈ E.1))) hv
      (pa {q : P | q ≠ r}) ⟨Set.univ, Set.univ_nonempty⟩
    rw [himg] at t1 t2
    exact cover_of_refuted hr hR (t1.2 hEΔ) (fun h => hEp (t2.1 h))
  · -- a cover refutes `canon` at the root of its frame; carry that to `Fin n`
    rintro ⟨V, hfin, hne, f, hf, ho, hc, hz⟩ hK
    apply canon_refuted_of_cover r hR hf ho hc hz
    let e := Finite.equivFin V
    have h1 := hK (Nat.card V) (pullV e.symm (coverV f))
      (pullV_hered e.symm (coverV_hered f)) ⟨Set.univ, ⟨e hne.some, Set.mem_univ _⟩⟩
    have t := force_image e.symm.injective (coverV_hered f) (canon P r R)
      ⟨Set.univ, ⟨e hne.some, Set.mem_univ _⟩⟩
    have himg : imgW e.symm ⟨Set.univ, ⟨e hne.some, Set.mem_univ _⟩⟩ =
        (⟨Set.univ, Set.univ_nonempty⟩ : World V) :=
      Subtype.ext (Set.image_univ_of_surjective e.symm.surjective)
    rw [himg] at t
    exact t.1 h1

end PLLND.PST.Undec

#axioms_within PLLND.PST.Undec.canonCriterion [propext, Classical.choice, Quot.sound]
