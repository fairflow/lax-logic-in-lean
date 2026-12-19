import LaxLogic.PLL.PST.CutFreeO.Saturate

/-!
# PST stage 5, task 3: the canonical frame of the underivable leaves

For fixed sets `K` (comparison), `K'` (bound), a list `U` (the closure) and a
predicate `M` (the formulas the truth lemma is about), under the conditions
`Hyp`, and a *root*: a sequent `R ⇒ ◯D₀` saturated in `U`.

* **Nodes** are the saturated sequents `N ⇒ δ` with `R ⊆ N`: *running* when
  `δ` is flat (then every `std c`, `c ∈ K'`, is in `N`), *waiting* when
  `δ = ◯B` (then `◯A ∈ N` gives `A ∈ N`).
* **The frame**: `cC` the atom sets (atoms of `K`) of the nodes, `cE` those of
  the waiting nodes.  *Lin* in the root makes the flat theories of the nodes a
  chain (`flat_chain`) and a monotone function of the atoms (`flat_mono`).
* `cap`, `exists_running`, `exists_waiting`: the analogues of `cap`,
  `exists_running`, `exists_waiting` of `CircuitFrames.lean`; the last uses
  *Delay* in the root on an atom and an atom or `⊥`.
* **Truth lemmas**: `truth_run` (flat members of `K` at running nodes),
  `run_a`, `run_b` (the formulas of `M` at running nodes, through `nn`),
  `truth_wait` (the formulas of `M` at waiting nodes, by induction, with the
  construction of a counter-node for an underivable goal).
* `leaf_counter_abs`: the root's point falsifies `F ⇒ ◯D₀`.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (sub cl₀ mem_sub_self sub_trans sub_orFree sub_flat mem_sub_left
  impChain)

namespace Canon

/-- What the construction needs of the sets. -/
structure Hyp (K K' U : List PLLFormula) (M : PLLFormula → Prop) : Prop where
  uSub : ∀ φ ∈ U, ∀ ψ ∈ sub φ, ψ ∈ U
  kU : ∀ α ∈ K, α ∈ U
  kFlat : ∀ α ∈ K, Flat α
  kSub : ∀ α ∈ K, ∀ ψ ∈ sub α, ψ ∈ K
  linU : ∀ α ∈ K, ∀ β ∈ K, PLLFormula.ifThen α β ∈ U
  delU : ∀ α ∈ K, ∀ β ∈ K, dR α β ∈ U
  stdU : ∀ c ∈ K', OrFree c ∧ std c ∈ U
  botK : PLLFormula.falsePLL ∈ K
  mU : ∀ φ, M φ → φ ∈ U
  mSub : ∀ φ, M φ → ∀ ψ ∈ sub φ, M ψ
  mComp : ∀ φ, M φ → OrFree φ → ∀ s ∈ sub (nn φ), s ∈ K
  mBound : ∀ c, M (.somehow c) → OrFree c → c ∈ K'

/-! ## 1. Atoms, nodes, the frame -/

/-- The name of an atom. -/
def atomOf : PLLFormula → Option String
  | .prop a => some a
  | _ => none

/-- The atoms of `K`. -/
def atomsK (K : List PLLFormula) : Finset String := (K.filterMap atomOf).toFinset

theorem mem_atomsK {K : List PLLFormula} {a : String} : a ∈ atomsK K ↔ PLLFormula.prop a ∈ K := by
  unfold atomsK
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, e⟩
    cases x with
    | prop b => cases e; exact hx
    | falsePLL => cases e
    | and _ _ => cases e
    | or _ _ => cases e
    | ifThen _ _ => cases e
    | somehow _ => cases e
  · exact fun h => ⟨_, h, rfl⟩

/-- The atoms of `K` in `N`. -/
def pts (K N : List PLLFormula) : Finset String := (atomsK K).filter fun a => PLLFormula.prop a ∈ N

theorem mem_pts {K N : List PLLFormula} {a : String} :
    a ∈ pts K N ↔ PLLFormula.prop a ∈ K ∧ PLLFormula.prop a ∈ N := by
  unfold pts
  rw [Finset.mem_filter, mem_atomsK]

theorem pts_mono {K N N' : List PLLFormula} (h : ∀ x ∈ N, x ∈ N') : pts K N ⊆ pts K N' :=
  fun _ ha => mem_pts.2 ⟨(mem_pts.1 ha).1, h _ (mem_pts.1 ha).2⟩

/-- Running node. -/
def Rn (K K' U N : List PLLFormula) : Prop := ∃ δ, Flat δ ∧ Saturated K K' U N δ

/-- Waiting node. -/
def Wt (K K' U N : List PLLFormula) : Prop := ∃ B, OrFree B ∧ Saturated K K' U N (.somehow B)

/-- Node. -/
def Nd (K K' U N : List PLLFormula) : Prop := Rn K K' U N ∨ Wt K K' U N

/-- The root: a saturated `R ⇒ ◯D₀`. -/
def Root (K K' U R : List PLLFormula) : Prop := ∃ D₀, OrFree D₀ ∧ Saturated K K' U R (.somehow D₀)

/-- Above the root. -/
def Above (R N : List PLLFormula) : Prop := ∀ x ∈ R, x ∈ N

open Classical in
/-- The running points: the atom sets of the nodes. -/
noncomputable def cC (K K' U R : List PLLFormula) : Finset (Finset String) :=
  (atomsK K).powerset.filter fun X => ∃ N, Above R N ∧ Nd K K' U N ∧ pts K N = X

open Classical in
/-- The waiting points: the atom sets of the waiting nodes. -/
noncomputable def cE (K K' U R : List PLLFormula) : Finset (Finset String) :=
  (atomsK K).powerset.filter fun X => ∃ N, Above R N ∧ Wt K K' U N ∧ pts K N = X

section Frame
variable {K K' U : List PLLFormula} {M : PLLFormula → Prop} {R : List PLLFormula}

theorem pts_powerset {N : List PLLFormula} : pts K N ∈ (atomsK K).powerset :=
  Finset.mem_powerset.2 (Finset.filter_subset _ _)

theorem mem_cC {X : Finset String} :
    X ∈ cC K K' U R ↔ ∃ N, Above R N ∧ Nd K K' U N ∧ pts K N = X := by
  classical
  unfold cC
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨N, -, -, rfl⟩ := h; exact pts_powerset, h⟩⟩

theorem mem_cE {X : Finset String} :
    X ∈ cE K K' U R ↔ ∃ N, Above R N ∧ Wt K K' U N ∧ pts K N = X := by
  classical
  unfold cE
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨N, -, -, rfl⟩ := h; exact pts_powerset, h⟩⟩

theorem Nd.sat {N : List PLLFormula} : Nd K K' U N → ∃ δ, OrFree δ ∧ Saturated K K' U N δ
  | .inl ⟨δ, hδ, h⟩ => ⟨δ, hδ.1, h⟩
  | .inr ⟨B, hB, h⟩ => ⟨.somehow B, hB, h⟩

theorem Nd.sub {N : List PLLFormula} (hN : Nd K K' U N) : ∀ x ∈ N, x ∈ U := by
  obtain ⟨_, _, h⟩ := hN.sat
  exact h.sub

theorem Nd.bot_not {N : List PLLFormula} (hN : Nd K K' U N) : PLLFormula.falsePLL ∉ N := by
  obtain ⟨_, _, h⟩ := hN.sat
  exact h.bot_not

variable (I : Hyp K K' U M)
include I

theorem Nd.flat_mem {N : List PLLFormula} (hN : Nd K K' U N) {α : PLLFormula} (hα : α ∈ K)
    (d : Dv K K' N α) : α ∈ N := by
  obtain ⟨_, _, h⟩ := hN.sat
  exact h.flat_mem (I.kFlat α hα) (I.kU α hα) d

omit I in
theorem Nd.imp_mem {N : List PLLFormula} (hN : Nd K K' U N) {A B : PLLFormula}
    (h : PLLFormula.ifThen A B ∈ N) (hB : B ∈ U) (dA : Dv K K' N A) : B ∈ N := by
  obtain ⟨_, _, s⟩ := hN.sat
  exact s.imp_mem h hB dA

theorem Nd.and_mem {N : List PLLFormula} (hN : Nd K K' U N) {A B : PLLFormula}
    (h : PLLFormula.and A B ∈ N) : A ∈ N ∧ B ∈ N := by
  obtain ⟨_, _, s⟩ := hN.sat
  have hU := hN.sub _ h
  exact s.and_mem h (I.uSub _ hU A (mem_sub_left).2.2.1) (I.uSub _ hU B (mem_sub_left).2.2.2.1)

theorem dL_mem {α β : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K) : dL α β ∈ U :=
  I.uSub _ (I.delU α hα β hβ) _ (mem_sub_left).1

theorem laxα_mem {α β : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K) : PLLFormula.somehow α ∈ U :=
  I.uSub _ (I.delU α hα β hβ) _ (mem_sub_left).2.1

theorem laxβ_mem {α β : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K) : PLLFormula.somehow β ∈ U :=
  I.uSub _ (dL_mem I hα hβ) _ (mem_sub_left).2.1

variable (hR : Root K K' U R)
include hR

theorem root_lin {α β : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K) :
    PLLFormula.ifThen α β ∈ R ∨ PLLFormula.ifThen β α ∈ R := by
  obtain ⟨D₀, hD₀, h⟩ := hR
  exact h.lin_mem hD₀ hα hβ (I.kFlat α hα) (I.kFlat β hβ) (I.linU α hα β hβ) (I.linU β hβ α hα)

theorem root_delay {α β : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K) : dL α β ∈ R ∨ dR α β ∈ R := by
  obtain ⟨D₀, hD₀, h⟩ := hR
  exact h.delay_mem hD₀ hα hβ (I.kFlat α hα) (I.kFlat β hβ) (dL_mem I hα hβ) (I.delU α hα β hβ)

/-- **The flat theories of the nodes form a chain.** -/
theorem flat_chain {N₁ N₂ : List PLLFormula} (a₁ : Above R N₁) (a₂ : Above R N₂)
    (n₁ : Nd K K' U N₁) (n₂ : Nd K K' U N₂) :
    (∀ α ∈ K, α ∈ N₁ → α ∈ N₂) ∨ (∀ α ∈ K, α ∈ N₂ → α ∈ N₁) := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h₁, h₂⟩ := hc
  push Not at h₁ h₂
  obtain ⟨α, hα, hα₁, hα₂⟩ := h₁
  obtain ⟨β, hβ, hβ₂, hβ₁⟩ := h₂
  rcases root_lin I hR hα hβ with h | h
  · exact hβ₁ (Nd.imp_mem n₁ (a₁ _ h) (I.kU β hβ) (iden α hα₁))
  · exact hα₂ (Nd.imp_mem n₂ (a₂ _ h) (I.kU α hα) (iden β hβ₂))

theorem pts_chain {N₁ N₂ : List PLLFormula} (a₁ : Above R N₁) (a₂ : Above R N₂)
    (n₁ : Nd K K' U N₁) (n₂ : Nd K K' U N₂) : pts K N₁ ⊆ pts K N₂ ∨ pts K N₂ ⊆ pts K N₁ :=
  (flat_chain I hR a₁ a₂ n₁ n₂).imp
    (fun h _ ha => mem_pts.2 ⟨(mem_pts.1 ha).1, h _ (mem_pts.1 ha).1 (mem_pts.1 ha).2⟩)
    (fun h _ ha => mem_pts.2 ⟨(mem_pts.1 ha).1, h _ (mem_pts.1 ha).1 (mem_pts.1 ha).2⟩)

theorem cC_chain {X Y : Finset String} (hX : X ∈ cC K K' U R) (hY : Y ∈ cC K K' U R) :
    X ⊆ Y ∨ Y ⊆ X := by
  obtain ⟨N₁, a₁, n₁, rfl⟩ := mem_cC.1 hX
  obtain ⟨N₂, a₂, n₂, rfl⟩ := mem_cC.1 hY
  exact pts_chain I hR a₁ a₂ n₁ n₂

/-- **The frame.** -/
theorem isFrame : IsFrame (cC K K' U R) (cE K K' U R) :=
  ⟨fun _ hX _ hY => cC_chain I hR hX hY, fun X hX => by
    obtain ⟨N, a, w, rfl⟩ := mem_cE.1 hX
    exact mem_cC.2 ⟨N, a, .inr w, rfl⟩⟩

/-- **The flat theory is a monotone function of the atoms.** -/
theorem flat_mono : ∀ (β : PLLFormula), β ∈ K → ∀ {V W : List PLLFormula}, Above R V →
    Above R W → Nd K K' U V → Nd K K' U W → pts K V ⊆ pts K W → β ∈ V → β ∈ W
  | .prop _, hβ, _, _, _, _, _, _, h, hV => (mem_pts.1 (h (mem_pts.2 ⟨hβ, hV⟩))).2
  | .falsePLL, _, _, _, _, _, nV, _, _, hV => absurd hV nV.bot_not
  | .or _ _, hβ, _, _, _, _, _, _, _, _ => ((I.kFlat _ hβ).1 : False).elim
  | .somehow _, hβ, _, _, _, _, _, _, _, _ => ((I.kFlat _ hβ).2 : False).elim
  | .and A B, hβ, V, W, aV, aW, nV, nW, h, hV => by
      have hA : A ∈ K := I.kSub _ hβ A (mem_sub_left).2.2.1
      have hB : B ∈ K := I.kSub _ hβ B (mem_sub_left).2.2.2.1
      obtain ⟨hAV, hBV⟩ := Nd.and_mem I nV hV
      obtain ⟨dA⟩ := iden (K := K) (K' := K') A (flat_mono A hA aV aW nV nW h hAV)
      obtain ⟨dB⟩ := iden (K := K) (K' := K') B (flat_mono B hB aV aW nV nW h hBV)
      exact Nd.flat_mem I nW hβ ⟨.andR dA dB⟩
  | .ifThen A B, hβ, V, W, aV, aW, nV, nW, h, hV => by
      have hA : A ∈ K := I.kSub _ hβ A (mem_sub_left).1
      have hB : B ∈ K := I.kSub _ hβ B (mem_sub_left).2.1
      by_contra hW
      have nd : ¬ Dv K K' (A :: W) B := fun ⟨d⟩ => hW (Nd.flat_mem I nW hβ ⟨.impR d⟩)
      have hsub : ∀ x ∈ A :: W, x ∈ U := fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact I.kU _ hA
        · exact nW.sub x hx
      obtain ⟨W', hW', sW'⟩ := exists_sat hsub nd
      have nW' : Nd K K' U W' := .inl ⟨B, I.kFlat B hB, sW'⟩
      have aW' : Above R W' := fun x hx => hW' x (List.mem_cons_of_mem _ (aW x hx))
      have hAW' : A ∈ W' := hW' A (List.mem_cons_self ..)
      have hBW' : B ∉ W' := fun hb => sW'.nd (iden B hb)
      rcases flat_chain I hR aW' aV nW' nV with ht | ht
      · have hBV := Nd.imp_mem nV hV (I.kU B hB) (iden A (ht A hA hAW'))
        exact hBW' (flat_mono B hB aV aW' nV nW'
          (h.trans (pts_mono fun x hx => hW' x (List.mem_cons_of_mem _ hx))) hBV)
      · exact hBW' (Nd.imp_mem nW' (ht _ hβ hV) (I.kU B hB) (iden A hAW'))

/-- **The cap of a node**: a member of `K` it lacks, whose absence keeps a node
at or below its level. -/
theorem cap {N : List PLLFormula} (aN : Above R N) (nN : Nd K K' U N) :
    ∃ β ∈ K, β ∉ N ∧ ∀ N', Above R N' → Nd K K' U N' → β ∉ N' → pts K N' ⊆ pts K N := by
  classical
  by_cases hne : ((cC K K' U R).filter fun Y => pts K N ⊂ Y).Nonempty
  · obtain ⟨Y, hYS, hYmin⟩ := Finset.exists_min_image _ Finset.card hne
    obtain ⟨hYC, hNY⟩ := Finset.mem_filter.1 hYS
    obtain ⟨a, haY, haN⟩ := Finset.exists_of_ssubset hNY
    have haK : PLLFormula.prop a ∈ K := by
      obtain ⟨N₁, -, -, rfl⟩ := mem_cC.1 hYC
      exact (mem_pts.1 haY).1
    refine ⟨.prop a, haK, fun h => haN (mem_pts.2 ⟨haK, h⟩), fun N' a' n' h' => ?_⟩
    have hN'C : pts K N' ∈ cC K K' U R := mem_cC.2 ⟨N', a', n', rfl⟩
    rcases pts_chain I hR a' aN n' nN with h1 | h1
    · exact h1
    · by_contra h2
      have hss : pts K N ⊂ pts K N' :=
        Finset.ssubset_iff_subset_ne.2 ⟨h1, fun e => h2 (subset_of_eq e.symm)⟩
      have hN'S : pts K N' ∈ (cC K K' U R).filter fun Y => pts K N ⊂ Y :=
        Finset.mem_filter.2 ⟨hN'C, hss⟩
      rcases cC_chain I hR hN'C hYC with h3 | h3
      · have hlt : (pts K N').card < Y.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨h3, fun e => h' (mem_pts.1 (e ▸ haY)).2⟩)
        exact absurd (hYmin _ hN'S) (not_le.2 hlt)
      · exact h' (mem_pts.1 (h3 haY)).2
  · refine ⟨.falsePLL, I.botK, nN.bot_not, fun N' a' n' _ => ?_⟩
    rcases pts_chain I hR a' aN n' nN with h1 | h1
    · exact h1
    · by_contra h2
      exact hne ⟨pts K N', Finset.mem_filter.2 ⟨mem_cC.2 ⟨N', a', n', rfl⟩,
        Finset.ssubset_iff_subset_ne.2 ⟨h1, fun e => h2 (subset_of_eq e.symm)⟩⟩⟩

/-- **Every node has a running node above it with the same atoms.** -/
theorem exists_running {N : List PLLFormula} (aN : Above R N) (nN : Nd K K' U N) :
    ∃ N', Above R N' ∧ Rn K K' U N' ∧ (∀ x ∈ N, x ∈ N') ∧ pts K N' = pts K N := by
  obtain ⟨β, hβ, hβN, hcap⟩ := cap I hR aN nN
  have fβ := I.kFlat β hβ
  have h1 : ¬ Dv K K' N β := fun d => hβN (Nd.flat_mem I nN hβ d)
  have h2 : ¬ Dv K K' (K'.map std ++ N) β := fun d =>
    h1 (bounded_all fβ K' N (fun c hc => ⟨hc, (I.stdU c hc).1⟩) d)
  have hsub : ∀ x ∈ K'.map std ++ N, x ∈ U := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact (I.stdU c hc).2
    · exact nN.sub x hx
  obtain ⟨N', hN', sN'⟩ := exists_sat hsub h2
  have aN' : Above R N' := fun x hx => hN' x (List.mem_append_right _ (aN x hx))
  have hNN' : ∀ x ∈ N, x ∈ N' := fun x hx => hN' x (List.mem_append_right _ hx)
  exact ⟨N', aN', ⟨β, fβ, sN'⟩, hNN',
    (hcap N' aN' (.inl ⟨β, fβ, sN'⟩) fun h => sN'.nd (iden β h)).antisymm (pts_mono hNN')⟩

/-- **A waiting node moves up to any higher waiting level.**  *Delay* in the
root, on `ρ` (an atom that starts the level) and `β` (the cap of the level). -/
theorem exists_waiting {N M₁ : List PLLFormula} (aN : Above R N) (wN : Wt K K' U N)
    (aM : Above R M₁) (wM : Wt K K' U M₁) (h : pts K N ⊆ pts K M₁) :
    ∃ M', Above R M' ∧ Wt K K' U M' ∧ (∀ x ∈ N, x ∈ M') ∧ pts K M' = pts K M₁ := by
  classical
  by_cases heq : pts K N = pts K M₁
  · exact ⟨N, aN, wN, fun _ h => h, heq⟩
  have hlt : pts K N ⊂ pts K M₁ := Finset.ssubset_iff_subset_ne.2 ⟨h, heq⟩
  have hNT : pts K N ∈ (cC K K' U R).filter fun Y => Y ⊂ pts K M₁ :=
    Finset.mem_filter.2 ⟨mem_cC.2 ⟨N, aN, .inr wN, rfl⟩, hlt⟩
  obtain ⟨Y₀, hY₀T, hY₀max⟩ := Finset.exists_max_image _ Finset.card ⟨_, hNT⟩
  obtain ⟨hY₀C, hY₀M⟩ := Finset.mem_filter.1 hY₀T
  obtain ⟨a, haM, haY₀⟩ := Finset.exists_of_ssubset hY₀M
  have haK : PLLFormula.prop a ∈ K := (mem_pts.1 haM).1
  -- `ρ = a`: a node that holds `a` is at the level of `M₁` or above
  have hρ : ∀ M'', Above R M'' → Nd K K' U M'' → PLLFormula.prop a ∈ M'' →
      pts K M₁ ⊆ pts K M'' := by
    intro M'' a'' n'' ha''
    have haM'' : a ∈ pts K M'' := mem_pts.2 ⟨haK, ha''⟩
    rcases pts_chain I hR a'' aM n'' (.inr wM) with h1 | h1
    · by_contra h2
      have hss : pts K M'' ⊂ pts K M₁ :=
        Finset.ssubset_iff_subset_ne.2 ⟨h1, fun e => h2 (subset_of_eq e.symm)⟩
      have hC'' : pts K M'' ∈ cC K K' U R := mem_cC.2 ⟨M'', a'', n'', rfl⟩
      rcases cC_chain I hR hC'' hY₀C with h3 | h3
      · exact haY₀ (h3 haM'')
      · have hlt' : Y₀.card < (pts K M'').card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨h3, fun e => haY₀ (e ▸ haM'')⟩)
        exact absurd (hY₀max _ (Finset.mem_filter.2 ⟨hC'', hss⟩)) (not_le.2 hlt')
    · exact h1
  -- `β`: the cap of `M₁`
  obtain ⟨β, hβ, hβM, hcap⟩ := cap I hR aM (.inr wM)
  obtain ⟨B₁, _, sM⟩ := wM
  obtain ⟨B₂, hB₂, sN⟩ := wN
  have hρM : PLLFormula.prop a ∈ M₁ := (mem_pts.1 haM).2
  have hρU : PLLFormula.prop a ∈ U := I.kU _ haK
  have hβU : β ∈ U := I.kU _ hβ
  have hnd : ¬ Dv K K' N (dL (.prop a) β) := by
    intro d
    rcases root_delay I hR haK hβ with h1 | h1
    · have hO : PLLFormula.somehow β ∈ M₁ := sM.imp_mem (aM _ h1) (laxβ_mem I haK hβ)
        (by obtain ⟨e⟩ := iden (K := K) (K' := K') (.prop a) hρM; exact ⟨.laxR e⟩)
      exact hβM (sM.lax_mem rfl hO hβU)
    · have hO : PLLFormula.somehow (.prop a) ∈ N := sN.imp_mem (aN _ h1) (laxα_mem I haK hβ) d
      have hρN : PLLFormula.prop a ∈ N := sN.lax_mem rfl hO hρU
      exact heq (h.antisymm (hρ N aN (.inr ⟨B₂, hB₂, sN⟩) hρN))
  have hnd' : ¬ Dv K K' (.somehow (.prop a) :: N) (.somehow β) := fun ⟨d⟩ => hnd ⟨.impR d⟩
  have hsub : ∀ x ∈ PLLFormula.somehow (.prop a) :: N, x ∈ U := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact laxα_mem I haK hβ
    · exact sN.sub x hx
  obtain ⟨M', hM', sM'⟩ := exists_sat hsub hnd'
  have aM' : Above R M' := fun x hx => hM' x (List.mem_cons_of_mem _ (aN x hx))
  have wM' : Wt K K' U M' := ⟨β, (I.kFlat β hβ).1, sM'⟩
  have hρM' : PLLFormula.prop a ∈ M' := sM'.lax_mem rfl (hM' _ (List.mem_cons_self ..)) hρU
  have hβM' : β ∉ M' := fun hb => sM'.nd
    (by obtain ⟨e⟩ := iden (K := K) (K' := K') β hb; exact ⟨.laxR e⟩)
  exact ⟨M', aM', wM', fun x hx => hM' x (List.mem_cons_of_mem _ hx),
    (hcap M' aM' (.inr wM') hβM').antisymm (hρ M' aM' (.inr wM') hρM')⟩

/-- **Truth lemma for the flat members of `K` at running nodes.** -/
theorem truth_run : ∀ (α : PLLFormula), α ∈ K → ∀ {N : List PLLFormula}, Above R N →
    Rn K K' U N → (α ∈ N ↔ Tr (cC K K' U R) (cE K K' U R) α true (pts K N))
  | .prop _, hα, _, _, _ => ⟨fun h => mem_pts.2 ⟨hα, h⟩, fun h => (mem_pts.1 h).2⟩
  | .falsePLL, _, _, _, rN => ⟨fun h => absurd h (Nd.bot_not (.inl rN)), fun h => h.elim⟩
  | .or _ _, hα, _, _, _ => ((I.kFlat _ hα).1 : False).elim
  | .somehow _, hα, _, _, _ => ((I.kFlat _ hα).2 : False).elim
  | .and A B, hα, N, aN, rN => by
      have hA : A ∈ K := I.kSub _ hα A (mem_sub_left).2.2.1
      have hB : B ∈ K := I.kSub _ hα B (mem_sub_left).2.2.2.1
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Nd.and_mem I (.inl rN) h
        exact ⟨(truth_run A hA aN rN).1 h1, (truth_run B hB aN rN).1 h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨dA⟩ := iden (K := K) (K' := K') A ((truth_run A hA aN rN).2 h1)
        obtain ⟨dB⟩ := iden (K := K) (K' := K') B ((truth_run B hB aN rN).2 h2)
        exact Nd.flat_mem I (.inl rN) hα ⟨.andR dA dB⟩
  | .ifThen A B, hα, N, aN, rN => by
      have hA : A ∈ K := I.kSub _ hα A (mem_sub_left).1
      have hB : B ∈ K := I.kSub _ hα B (mem_sub_left).2.1
      constructor
      · intro h
        refine ⟨fun Y hY hNY hA' => ?_, fun e => Bool.noConfusion e⟩
        obtain ⟨M₁, aM, nM, rfl⟩ := mem_cC.1 hY
        obtain ⟨M₂, aM₂, rM₂, -, e⟩ := exists_running I hR aM nM
        rw [← e] at hNY hA' ⊢
        have h' := flat_mono I hR _ hα aN aM₂ (.inl rN) (.inl rM₂) hNY h
        have hAM := (truth_run A hA aM₂ rM₂).2 hA'
        exact (truth_run B hB aM₂ rM₂).1
          (Nd.imp_mem (.inl rM₂) h' (I.kU B hB) (iden A hAM))
      · intro h
        by_contra hN
        have nd : ¬ Dv K K' (A :: N) B := fun ⟨d⟩ => hN (Nd.flat_mem I (.inl rN) hα ⟨.impR d⟩)
        have hsub : ∀ x ∈ A :: N, x ∈ U := fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact I.kU _ hA
          · exact Nd.sub (.inl rN) x hx
        obtain ⟨N', hN', sN'⟩ := exists_sat hsub nd
        have aN' : Above R N' := fun x hx => hN' x (List.mem_cons_of_mem _ (aN x hx))
        have rN' : Rn K K' U N' := ⟨B, I.kFlat B hB, sN'⟩
        have hA' := (truth_run A hA aN' rN').1 (hN' A (List.mem_cons_self ..))
        have hB' : ¬ Tr (cC K K' U R) (cE K K' U R) B true (pts K N') := fun hb =>
          sN'.nd (iden B ((truth_run B hB aN' rN').2 hb))
        exact hB' (h.1 _ (mem_cC.2 ⟨N', aN', .inl rN', rfl⟩)
          (pts_mono fun x hx => hN' x (List.mem_cons_of_mem _ hx)) hA')

end Frame

/-! ## 2. Running truth is truth of the `nn`-image -/

theorem tr_true_indep {𝒞 ℰ ℰ' : Finset (Finset String)} : ∀ (φ : PLLFormula) {X : Finset String},
    Tr 𝒞 ℰ φ true X ↔ Tr 𝒞 ℰ' φ true X
  | .prop _, _ => Iff.rfl
  | .falsePLL, _ => Iff.rfl
  | .and φ ψ, _ => and_congr (tr_true_indep φ) (tr_true_indep ψ)
  | .or φ ψ, _ => or_congr (tr_true_indep φ) (tr_true_indep ψ)
  | .ifThen φ ψ, _ =>
      ⟨fun h => ⟨fun Y hY hXY hφ => (tr_true_indep ψ).1 (h.1 Y hY hXY ((tr_true_indep φ).2 hφ)),
          fun e => Bool.noConfusion e⟩,
        fun h => ⟨fun Y hY hXY hφ => (tr_true_indep ψ).2 (h.1 Y hY hXY ((tr_true_indep φ).1 hφ)),
          fun e => Bool.noConfusion e⟩⟩
  | .somehow φ, _ =>
      ⟨fun h => h.imp (fun ⟨e, Y, hY, hXY, h⟩ => ⟨e, Y, hY, hXY, (tr_true_indep φ).1 h⟩)
          (fun ⟨e, _⟩ => Bool.noConfusion e),
        fun h => h.imp (fun ⟨e, Y, hY, hXY, h⟩ => ⟨e, Y, hY, hXY, (tr_true_indep φ).2 h⟩)
          (fun ⟨e, _⟩ => Bool.noConfusion e)⟩

/-- In any frame, a formula and its `nn`-image are true at the same running
points. -/
theorem tr_nn_gen {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) (φ : PLLFormula)
    {X : Finset String} (hX : X ∈ 𝒞) : Tr 𝒞 ℰ φ true X ↔ Tr 𝒞 ℰ (nn φ) true X :=
  (tr_true_indep (ℰ' := ∅) φ).trans ((tr_nn ⟨hF.1, Finset.empty_subset _⟩ φ hX).trans
    (tr_true_indep (nn φ)))

/-- Modus ponens along `impChain` at a waiting point. -/
theorem tr_impChain_false {𝒞 ℰ : Finset (Finset String)} {X : Finset String} (hX : X ∈ ℰ) :
    ∀ (F : List PLLFormula) {C : PLLFormula}, Tr 𝒞 ℰ (impChain F C) false X →
      (∀ f ∈ F, Tr 𝒞 ℰ f false X) → Tr 𝒞 ℰ C false X
  | [], _, h, _ => h
  | f :: F, _, h, hF => tr_impChain_false hX F
      (h.2 rfl X hX (subset_refl _) (hF f (List.mem_cons_self ..)))
      (fun g hg => hF g (List.mem_cons_of_mem _ hg))

/-! ## 3. The formulas of `M` -/

section Truth
variable {K K' U : List PLLFormula} {M : PLLFormula → Prop} {R : List PLLFormula}
  (I : Hyp K K' U M) (hR : Root K K' U R)
include I

theorem bodies_K' {φ : PLLFormula} (hM : M φ) (hφ : OrFree φ) :
    ∀ c, .somehow c ∈ sub φ → c ∈ K' := fun c hc =>
  I.mBound c (I.mSub φ hM _ hc) (sub_orFree hφ hc : OrFree (.somehow c))

theorem nn_K {φ : PLLFormula} (hM : M φ) (hφ : OrFree φ) : nn φ ∈ K :=
  I.mComp φ hM hφ _ (mem_sub_self _)

/-- `φ ∈ N` gives `nn φ ∈ N`, at every node. -/
theorem nn_mem {N : List PLLFormula} (nN : Nd K K' U N) {φ : PLLFormula} (hM : M φ)
    (hφ : OrFree φ) (h : φ ∈ N) : nn φ ∈ N :=
  Nd.flat_mem I nN (nn_K I hM hφ) (nn_of_mem hφ (bodies_K' I hM hφ) h)

include hR

/-- **Running nodes, (a)**: a member is true. -/
theorem run_a {N : List PLLFormula} (aN : Above R N) (rN : Rn K K' U N) {φ : PLLFormula}
    (hM : M φ) (hφ : OrFree φ) (h : φ ∈ N) : Tr (cC K K' U R) (cE K K' U R) φ true (pts K N) :=
  (tr_nn_gen (isFrame I hR) φ (mem_cC.2 ⟨N, aN, .inl rN, rfl⟩)).2
    ((truth_run I hR _ (nn_K I hM hφ) aN rN).1 (nn_mem I (.inl rN) hM hφ h))

/-- **Running nodes, (b)**: an underivable goal is false. -/
theorem run_b {N : List PLLFormula} (aN : Above R N) (rN : Rn K K' U N) {φ : PLLFormula}
    (hM : M φ) (hφ : OrFree φ) (h : ¬ Dv K K' N φ) :
    ¬ Tr (cC K K' U R) (cE K K' U R) φ true (pts K N) := fun ht => h (by
  have hnn := (truth_run I hR _ (nn_K I hM hφ) aN rN).2
    ((tr_nn_gen (isFrame I hR) φ (mem_cC.2 ⟨N, aN, .inl rN, rfl⟩)).1 ht)
  obtain ⟨δ, hδ, sN⟩ := rN
  exact (nn_conv φ hφ fun c hc => sN.std_mem hδ (bodies_K' I hM hφ c hc)
    (I.stdU _ (bodies_K' I hM hφ c hc)).1 (I.stdU _ (bodies_K' I hM hφ c hc)).2).2 hnn)

/-- The two halves of the truth lemma at waiting nodes, for one formula. -/
def AB (K K' U R : List PLLFormula) (φ : PLLFormula) : Prop :=
  ∀ {N : List PLLFormula}, Above R N → Wt K K' U N →
    (φ ∈ N → Tr (cC K K' U R) (cE K K' U R) φ false (pts K N)) ∧
    (¬ Dv K K' N φ → ¬ Tr (cC K K' U R) (cE K K' U R) φ false (pts K N))

/-- A node above `Γ` where `φ` is false. -/
def Counter (K K' U R : List PLLFormula) (φ : PLLFormula) : Prop :=
  ∀ {Γ : List PLLFormula}, Above R Γ → (∀ x ∈ Γ, x ∈ U) → ¬ Dv K K' Γ φ →
    ∃ N', Above R N' ∧ (∀ x ∈ Γ, x ∈ N') ∧
      ((Rn K K' U N' ∧ ¬ Tr (cC K K' U R) (cE K K' U R) φ true (pts K N')) ∨
       (Wt K K' U N' ∧ ¬ Tr (cC K K' U R) (cE K K' U R) φ false (pts K N')))

theorem counter_flat {φ : PLLFormula} (hM : M φ) (hφ : Flat φ) : Counter K K' U R φ := by
  intro Γ aΓ hΓ nd
  obtain ⟨N', h, s⟩ := exists_sat hΓ nd
  have rN' : Rn K K' U N' := ⟨φ, hφ, s⟩
  have aN' : Above R N' := fun x hx => h x (aΓ x hx)
  exact ⟨N', aN', h, .inl ⟨rN', run_b I hR aN' rN' hM hφ.1 s.nd⟩⟩

/-- (a) at a node of either kind. -/
theorem mem_true {φ : PLLFormula} (hM : M φ) (hφ : OrFree φ) (hab : AB K K' U R φ)
    {N : List PLLFormula} (aN : Above R N) (h : φ ∈ N) :
    (Rn K K' U N → Tr (cC K K' U R) (cE K K' U R) φ true (pts K N)) ∧
    (Wt K K' U N → Tr (cC K K' U R) (cE K K' U R) φ false (pts K N)) :=
  ⟨fun rN => run_a I hR aN rN hM hφ h, fun wN => (hab aN wN).1 h⟩

/-- **Truth lemma at waiting nodes**, with the counter-nodes. -/
theorem truth_wait : ∀ (φ : PLLFormula), M φ → OrFree φ →
    AB K K' U R φ ∧ Counter K K' U R φ
  | .prop a, hM, hφ => by
      have haK : PLLFormula.prop a ∈ K := nn_K I hM hφ
      refine ⟨fun _ _ => ⟨fun h => mem_pts.2 ⟨haK, h⟩, fun hd ht => hd (iden _ (mem_pts.1 ht).2)⟩,
        counter_flat I hR hM ⟨trivial, trivial⟩⟩
  | .falsePLL, hM, _ =>
      ⟨fun _ wN => ⟨fun h => absurd h (Nd.bot_not (.inr wN)), fun _ ht => ht⟩,
        counter_flat I hR hM ⟨trivial, trivial⟩⟩
  | .or _ _, _, hφ => (hφ : False).elim
  | .and A B, hM, hφ => by
      have hMA := I.mSub _ hM A (mem_sub_left).2.2.1
      have hMB := I.mSub _ hM B (mem_sub_left).2.2.2.1
      obtain ⟨abA, cA⟩ := truth_wait A hMA hφ.1
      obtain ⟨abB, cB⟩ := truth_wait B hMB hφ.2
      refine ⟨fun {N} aN wN => ⟨fun h => ?_, fun hd ht => ?_⟩, fun {Γ} aΓ hΓ nd => ?_⟩
      · obtain ⟨h1, h2⟩ := Nd.and_mem I (.inr wN) h
        exact ⟨(abA aN wN).1 h1, (abB aN wN).1 h2⟩
      · by_cases dA : Dv K K' N A
        · by_cases dB : Dv K K' N B
          · obtain ⟨e₁⟩ := dA
            obtain ⟨e₂⟩ := dB
            exact hd ⟨.andR e₁ e₂⟩
          · exact (abB aN wN).2 dB ht.2
        · exact (abA aN wN).2 dA ht.1
      · by_cases dA : Dv K K' Γ A
        · have dB : ¬ Dv K K' Γ B := fun dB => by
            obtain ⟨e₁⟩ := dA
            obtain ⟨e₂⟩ := dB
            exact nd ⟨.andR e₁ e₂⟩
          obtain ⟨N', aN', hN', h⟩ := cB aΓ hΓ dB
          exact ⟨N', aN', hN', h.imp (fun h => ⟨h.1, fun ht => h.2 ht.2⟩)
            (fun h => ⟨h.1, fun ht => h.2 ht.2⟩)⟩
        · obtain ⟨N', aN', hN', h⟩ := cA aΓ hΓ dA
          exact ⟨N', aN', hN', h.imp (fun h => ⟨h.1, fun ht => h.2 ht.1⟩)
            (fun h => ⟨h.1, fun ht => h.2 ht.1⟩)⟩
  | .somehow A, hM, hφ => by
      have hMA := I.mSub _ hM A (mem_sub_lax)
      obtain ⟨abA, -⟩ := truth_wait A hMA hφ
      have ab : AB K K' U R (.somehow A) := by
        intro N aN wN
        refine ⟨fun h => ?_, fun hd ht => ?_⟩
        · obtain ⟨B, _, sN⟩ := wN
          exact .inr ⟨rfl, (abA aN ⟨B, ‹_›, sN⟩).1 (sN.lax_mem rfl h (I.mU A hMA))⟩
        · have nd : ¬ Dv K K' N A := fun ⟨d⟩ => hd ⟨.laxR d⟩
          rcases ht with ⟨e, -⟩ | ⟨-, ht⟩
          · cases e
          · exact (abA aN wN).2 nd ht
      refine ⟨ab, fun aΓ hΓ nd => ?_⟩
      obtain ⟨N', h, s⟩ := exists_sat hΓ nd
      have wN' : Wt K K' U N' := ⟨A, hφ, s⟩
      have aN' : Above R N' := fun x hx => h x (aΓ x hx)
      exact ⟨N', aN', h, .inr ⟨wN', (ab aN' wN').2 s.nd⟩⟩
  | .ifThen A B, hM, hφ => by
      have hMA := I.mSub _ hM A (mem_sub_left).1
      have hMB := I.mSub _ hM B (mem_sub_left).2.1
      obtain ⟨abA, -⟩ := truth_wait A hMA hφ.1
      obtain ⟨abB, cB⟩ := truth_wait B hMB hφ.2
      -- an underivable `A ↠ B` above `Γ`: a node with `A` true and `B` false
      have dec : ∀ {Γ : List PLLFormula}, Above R Γ → (∀ x ∈ Γ, x ∈ U) →
          ¬ Dv K K' Γ (.ifThen A B) →
          ∃ N', Above R N' ∧ (∀ x ∈ Γ, x ∈ N') ∧
            ((Rn K K' U N' ∧ Tr (cC K K' U R) (cE K K' U R) A true (pts K N') ∧
                ¬ Tr (cC K K' U R) (cE K K' U R) B true (pts K N')) ∨
             (Wt K K' U N' ∧ Tr (cC K K' U R) (cE K K' U R) A false (pts K N') ∧
                ¬ Tr (cC K K' U R) (cE K K' U R) B false (pts K N'))) := by
        intro Γ aΓ hΓ nd
        have nd' : ¬ Dv K K' (A :: Γ) B := fun ⟨d⟩ => nd ⟨.impR d⟩
        have hΓ' : ∀ x ∈ A :: Γ, x ∈ U := fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact I.mU _ hMA
          · exact hΓ x hx
        obtain ⟨N', aN', hN', h⟩ := cB (fun x hx => List.mem_cons_of_mem _ (aΓ x hx)) hΓ' nd'
        have hAN' : A ∈ N' := hN' A (List.mem_cons_self ..)
        have hAt := mem_true I hR hMA hφ.1 abA aN' hAN'
        refine ⟨N', aN', fun x hx => hN' x (List.mem_cons_of_mem _ hx), ?_⟩
        exact h.imp (fun h => ⟨h.1, hAt.1 h.1, h.2⟩) (fun h => ⟨h.1, hAt.2 h.1, h.2⟩)
      refine ⟨fun {N} aN wN => ⟨fun h => ?_, fun hd ht => ?_⟩, fun {Γ} aΓ hΓ nd => ?_⟩
      · -- (a)
        refine ⟨fun Y hY hNY hA' => ?_, fun _ Y hY hNY hA' => ?_⟩
        · obtain ⟨M₁, aM, nM, rfl⟩ := mem_cC.1 hY
          obtain ⟨M₂, aM₂, rM₂, -, e⟩ := exists_running I hR aM nM
          rw [← e] at hNY hA' ⊢
          have hnn := flat_mono I hR _ (nn_K I hM hφ) aN aM₂ (.inr wN) (.inl rM₂) hNY
            (nn_mem I (.inr wN) hM hφ h)
          have ht := (tr_nn_gen (isFrame I hR) (.ifThen A B)
            (mem_cC.2 ⟨M₂, aM₂, .inl rM₂, rfl⟩)).2
            ((truth_run I hR _ (nn_K I hM hφ) aM₂ rM₂).1 hnn)
          exact ht.1 _ (mem_cC.2 ⟨M₂, aM₂, .inl rM₂, rfl⟩) (subset_refl _) hA'
        · obtain ⟨M₁, aM, wM, rfl⟩ := mem_cE.1 hY
          obtain ⟨M', aM', wM', hNM', e⟩ := exists_waiting I hR aN wN aM wM hNY
          rw [← e] at hA' ⊢
          have dA : Dv K K' M' A := by
            by_contra nd
            exact (abA aM' wM').2 nd hA'
          obtain ⟨B', _, sM'⟩ := wM'
          exact (abB aM' ⟨B', ‹_›, sM'⟩).1 (sM'.imp_mem (hNM' _ h) (I.mU B hMB) dA)
      · -- (b)
        obtain ⟨N', aN', hN', h⟩ := dec aN (Nd.sub (.inr wN)) hd
        rcases h with ⟨rN', hA', hB'⟩ | ⟨wN', hA', hB'⟩
        · exact hB' (ht.1 _ (mem_cC.2 ⟨N', aN', .inl rN', rfl⟩) (pts_mono hN') hA')
        · exact hB' (ht.2 rfl _ (mem_cE.2 ⟨N', aN', wN', rfl⟩) (pts_mono hN') hA')
      · -- (c)
        obtain ⟨N', aN', hN', h⟩ := dec aΓ hΓ nd
        refine ⟨N', aN', hN', ?_⟩
        rcases h with ⟨rN', hA', hB'⟩ | ⟨wN', hA', hB'⟩
        · exact .inl ⟨rN', fun ht => hB'
            (ht.1 _ (mem_cC.2 ⟨N', aN', .inl rN', rfl⟩) (subset_refl _) hA')⟩
        · exact .inr ⟨wN', fun ht => hB'
            (ht.2 rfl _ (mem_cE.2 ⟨N', aN', wN', rfl⟩) (subset_refl _) hA')⟩

end Truth

/-! ## 4. The countermodel of an underivable leaf -/

theorem leaf_counter_abs {K K' U : List PLLFormula} {M : PLLFormula → Prop} (I : Hyp K K' U M)
    {D₀ : PLLFormula} (hD₀ : OrFree D₀) (hM : M (.somehow D₀)) {F : List PLLFormula}
    (hF : ∀ f ∈ F, M f ∧ OrFree f) (nd : ¬ Dv K K' F (.somehow D₀)) :
    ∃ 𝒞 ℰ : Finset (Finset String), IsFrame 𝒞 ℰ ∧
      ∃ X ∈ ℰ, (∀ f ∈ F, Tr 𝒞 ℰ f false X) ∧ ¬ Tr 𝒞 ℰ (.somehow D₀) false X := by
  obtain ⟨R, hFR, sR⟩ := exists_sat (fun x hx => I.mU x (hF x hx).1) nd
  have hR : Root K K' U R := ⟨D₀, hD₀, sR⟩
  have wR : Wt K K' U R := ⟨D₀, hD₀, sR⟩
  have aR : Above R R := fun _ h => h
  refine ⟨cC K K' U R, cE K K' U R, isFrame I hR, pts K R, mem_cE.2 ⟨R, aR, wR, rfl⟩,
    fun f hf => ?_, ?_⟩
  · exact ((truth_wait I hR f (hF f hf).1 (hF f hf).2).1 aR wR).1 (hFR f hf)
  · exact ((truth_wait I hR _ hM hD₀).1 aR wR).2 sR.nd

end Canon

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Classical.choice, Quot.sound]
