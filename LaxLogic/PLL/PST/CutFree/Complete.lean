import LaxLogic.PLL.PST.CutFree.Sound
import LaxLogic.PLL.Sequent.Sequent

/-!
# PST stage 5, task 1: completeness of the cut-free calculus (C2)

A `◯`-free sequent derivable in `IpcD IAx` is derivable in `G`, with the
comparison set `linSet Γ C` of the end sequent.  The derivation is built in
three stages, each a lemma below.

* **The left stage** (`left_stage`): every context formula with `∨` is split by
  *Split*; one branch for each member of its normal form `dnf`, which is
  flat.  The flat formulas gathered so far form a list `F`, and the invariant
  is `IpcD IAx F ⊢ C`.
* **The right stage** (`right_stage`), by induction on `C`: `∧R`; `∨R`, the
  disjunct chosen by the disjunction property of flat contexts (`dp_flat`);
  `↠R`, followed by *Split* on the antecedent if it has a `∨`.
* **The flat stage** (`flat_stage`): `F` and `C` flat.  *Lin* on every pair of
  subformulas of `F ⇒ C`; at each leaf the comparisons `Θ` order those
  subformulas totally, and `IPC ⊢ Θ, F ⇒ C` by a canonical chain
  (`chain_complete`): the levels are the subformulas, ordered by derivable
  implication, and a level makes true the atoms it implies.  If `F ⇒ C` holds
  in every chain frame (`CirD`, the semantics of `CircuitFrames.lean`), it
  holds at the top level.  Cut elimination for G3iLL (`cutElimination`) then
  gives a cut-free derivation of the leaf, which is a derivation of `G`.
-/

open PLLFormula

namespace PLLND.PST.CutFree
open PLLND.Circuits PLLND.PST.Fragment

/-! ## 1. Subformulas -/

theorem mem_sub_self : ∀ φ : PLLFormula, φ ∈ sub φ
  | .prop _ => List.mem_singleton_self _
  | .falsePLL => List.mem_singleton_self _
  | .and _ _ => List.mem_cons_self ..
  | .or _ _ => List.mem_cons_self ..
  | .ifThen _ _ => List.mem_cons_self ..
  | .somehow _ => List.mem_cons_self ..

theorem sub_trans : ∀ {φ ψ χ : PLLFormula}, ψ ∈ sub φ → χ ∈ sub ψ → χ ∈ sub φ
  | .prop _, _, _, h, h' => by rw [List.mem_singleton.1 h] at h'; exact h'
  | .falsePLL, _, _, h, h' => by rw [List.mem_singleton.1 h] at h'; exact h'
  | .and a b, ψ, χ, h, h' => by
      simp only [sub, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [sub] using h'
      · exact .inr (.inl (sub_trans h h'))
      · exact .inr (.inr (sub_trans h h'))
  | .or a b, ψ, χ, h, h' => by
      simp only [sub, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [sub] using h'
      · exact .inr (.inl (sub_trans h h'))
      · exact .inr (.inr (sub_trans h h'))
  | .ifThen a b, ψ, χ, h, h' => by
      simp only [sub, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [sub] using h'
      · exact .inr (.inl (sub_trans h h'))
      · exact .inr (.inr (sub_trans h h'))
  | .somehow a, ψ, χ, h, h' => by
      simp only [sub, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [sub] using h'
      · exact .inr (sub_trans h h')

theorem sub_isIPL : ∀ {φ ψ : PLLFormula}, isIPL φ → ψ ∈ sub φ → isIPL ψ
  | .prop _, _, hi, h => by rw [List.mem_singleton.1 h]; exact hi
  | .falsePLL, _, hi, h => by rw [List.mem_singleton.1 h]; exact hi
  | .and a b, _, hi, h => by
      simp only [sub, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hi
      · exact sub_isIPL hi.1 h
      · exact sub_isIPL hi.2 h
  | .or a b, _, hi, h => by
      simp only [sub, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hi
      · exact sub_isIPL hi.1 h
      · exact sub_isIPL hi.2 h
  | .ifThen a b, _, hi, h => by
      simp only [sub, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hi
      · exact sub_isIPL hi.1 h
      · exact sub_isIPL hi.2 h
  | .somehow _, _, hi, _ => hi.elim

theorem sub_orFree : ∀ {φ ψ : PLLFormula}, OrFree φ → ψ ∈ sub φ → OrFree ψ
  | .prop _, _, hi, h => by rw [List.mem_singleton.1 h]; exact hi
  | .falsePLL, _, hi, h => by rw [List.mem_singleton.1 h]; exact hi
  | .and a b, _, hi, h => by
      simp only [sub, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hi
      · exact sub_orFree hi.1 h
      · exact sub_orFree hi.2 h
  | .or _ _, _, hi, _ => hi.elim
  | .ifThen a b, _, hi, h => by
      simp only [sub, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hi
      · exact sub_orFree hi.1 h
      · exact sub_orFree hi.2 h
  | .somehow a, _, hi, h => by
      simp only [sub, List.mem_cons] at h
      rcases h with rfl | h
      · exact hi
      · exact sub_orFree (φ := a) hi h

theorem sub_flat {φ ψ : PLLFormula} (hφ : Flat φ) (h : ψ ∈ sub φ) : Flat ψ :=
  ⟨sub_orFree hφ.1 h, sub_isIPL hφ.2 h⟩

/-! ## 2. The closure `cl₀` -/

section Closure
variable {Γ₀ : List PLLFormula} {C₀ : PLLFormula}

theorem mem_cl₀_sub {φ ψ : PLLFormula} (h : φ ∈ cl₀ Γ₀ C₀) (h' : ψ ∈ sub φ) :
    ψ ∈ cl₀ Γ₀ C₀ := by
  unfold cl₀ at h ⊢
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hx, sub_trans h h'⟩)
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx,
      List.mem_flatMap.2 ⟨α, hα, sub_trans h h'⟩⟩)

theorem mem_cl₀_dnf {φ α : PLLFormula} (h : φ ∈ cl₀ Γ₀ C₀) (hφ : ¬ OrFree φ)
    (hα : α ∈ dnf φ) : α ∈ cl₀ Γ₀ C₀ := by
  unfold cl₀ at h ⊢
  rcases List.mem_append.1 h with h | h
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨φ, ?_,
      List.mem_flatMap.2 ⟨α, hα, mem_sub_self α⟩⟩)
    refine List.mem_filter.2 ⟨h, ?_⟩
    cases e : orFreeB φ
    · rfl
    · exact (hφ ((orFreeB_iff φ).1 e)).elim
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨β, hβ, h⟩ := List.mem_flatMap.1 h
    exact (hφ (sub_orFree (dnf_orFree x β hβ) h)).elim

theorem mem_linSet {φ : PLLFormula} (h : φ ∈ cl₀ Γ₀ C₀) (hφ : Flat φ) : φ ∈ linSet Γ₀ C₀ :=
  List.mem_filter.2 ⟨h, (flatB_iff φ).2 hφ⟩

theorem mem_cl₀_root {φ : PLLFormula} (h : φ ∈ C₀ :: Γ₀) : φ ∈ cl₀ Γ₀ C₀ :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨φ, h, mem_sub_self φ⟩)

end Closure

/-! ## 3. IPC with lists of hypotheses -/

/-- `γ₁ ↠ … ↠ γₙ ↠ C`. -/
def impChain : List PLLFormula → PLLFormula → PLLFormula
  | [], C => C
  | γ :: Γ, C => .ifThen γ (impChain Γ C)

/-- `γ₁ ∧ … ∧ γₙ ∧ ⊤`, with `⊤ := ⊥ ↠ ⊥`. -/
def conjL : List PLLFormula → PLLFormula
  | [] => .ifThen .falsePLL .falsePLL
  | γ :: Γ => .and γ (conjL Γ)

section IPC
variable {Ax : PLLFormula → Prop}

theorem id_close : ∀ (F : List PLLFormula) {S : Set PLLFormula} {C : PLLFormula},
    ID Ax (S ∪ {x | x ∈ F}) C → ID Ax S (impChain F C)
  | [], S, _, h => h.mono fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact absurd hx List.not_mem_nil
  | γ :: F, S, _, h => ID.ded (id_close F (h.mono fun x hx => by
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢
      tauto))

theorem id_open : ∀ (F : List PLLFormula) {S : Set PLLFormula} {C : PLLFormula},
    ID Ax S (impChain F C) → (∀ f ∈ F, ID Ax S f) → ID Ax S C
  | [], _, _, h, _ => h
  | γ :: F, _, _, h, hf => id_open F (h.mp (hf γ (List.mem_cons_self ..)))
      fun f h' => hf f (List.mem_cons_of_mem _ h')

theorem id_subst {F : List PLLFormula} {S : Set PLLFormula} {C : PLLFormula}
    (h : ID Ax {x | x ∈ F} C) (hf : ∀ f ∈ F, ID Ax S f) : ID Ax S C :=
  id_open F ((id_close F (h.mono Set.subset_union_right)).mono (Set.empty_subset _)) hf

theorem id_conjL : ∀ (F : List PLLFormula), ID Ax {x | x ∈ F} (conjL F)
  | [] => ID.ded ID.self
  | _ :: F => ID.and_intro (ID.hyp (List.mem_cons_self ..))
      ((id_conjL F).mono fun _ hx => List.mem_cons_of_mem _ hx)

theorem id_conjL_proj : ∀ {F : List PLLFormula} {S : Set PLLFormula} {f : PLLFormula},
    ID Ax S (conjL F) → f ∈ F → ID Ax S f
  | [], _, _, _, hf => absurd hf List.not_mem_nil
  | γ :: F, _, _, h, hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.and_left
      · exact id_conjL_proj (F := F) h.and_right hf

end IPC

theorem conjL_flat : ∀ {F : List PLLFormula}, (∀ f ∈ F, Flat f) → Flat (conjL F)
  | [], _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | γ :: F, h => by
      have hγ := h γ (List.mem_cons_self ..)
      have hF := conjL_flat (F := F) fun f hf => h f (List.mem_cons_of_mem _ hf)
      exact ⟨⟨hγ.1, hF.1⟩, ⟨hγ.2, hF.2⟩⟩

theorem impChain_orFree : ∀ {F : List PLLFormula} {C : PLLFormula}, (∀ f ∈ F, OrFree f) →
    OrFree C → OrFree (impChain F C)
  | [], _, _, hC => hC
  | γ :: _, _, h, hC => ⟨h γ (List.mem_cons_self ..),
      impChain_orFree (fun f hf => h f (List.mem_cons_of_mem _ hf)) hC⟩

theorem cons_ipl {a : PLLFormula} {Γ : List PLLFormula} (ha : isIPL a)
    (hΓ : ∀ x ∈ Γ, isIPL x) : ∀ x ∈ a :: Γ, isIPL x := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ha
  · exact hΓ x hx

/-! ## 4. The semantic facts used -/

/-- **The disjunction property of flat contexts.** -/
theorem dp_flat {F : List PLLFormula} (hF : ∀ f ∈ F, Flat f) {C₁ C₂ : PLLFormula}
    (h₁ : isIPL C₁) (h₂ : isIPL C₂) (h : ID IAx {x | x ∈ F} (.or C₁ C₂)) :
    ID IAx {x | x ∈ F} C₁ ∨ ID IAx {x | x ∈ F} C₂ := by
  have hc : ID IAx ∅ (.ifThen (conjL F) (.or C₁ C₂)) :=
    ID.ded (id_subst h fun f hf => id_conjL_proj ID.self hf)
  have hs : ID IAx ∅ (.or (.ifThen (conjL F) C₁) (.ifThen (conjL F) C₂)) :=
    (ID.ax (IAx.split (conjL_flat hF) h₁ h₂)).mp hc
  have hv := (cirD_iff _).1 (toCirD (fun _ => iax_cirD) hs)
  have hi : isIPL (conjL F) := (conjL_flat hF).2
  have back : ∀ {D : PLLFormula}, isIPL D → UnboundedValid (.ifThen (conjL F) D) →
      ID IAx {x | x ∈ F} D := fun {D} hD hv => by
    have : ID IAx ∅ (.ifThen (conjL F) D) :=
      (conservative_iff (Γ := ∅) (fun _ h => absurd h (Set.notMem_empty _))
        (φ := .ifThen (conjL F) D) ⟨hi, hD⟩).1 ((cirD_iff _).2 hv)
    exact (ID.mono (Set.empty_subset _) this).mp (id_conjL F)
  rcases PLLND.Circuits.disjunction_property hv with hv | hv
  · exact .inl (back h₁ hv)
  · exact .inr (back h₂ hv)

/-- A flat sequent derivable in `IpcD IAx` holds in every frame. -/
theorem frames_of_ID {F : List PLLFormula} {C : PLLFormula} (hF : ∀ f ∈ F, OrFree f)
    (hC : OrFree C) (h : ID IAx {x | x ∈ F} C) {𝒞 ℰ : Finset (Finset String)}
    (hFr : IsFrame 𝒞 ℰ) : TrueIn 𝒞 ℰ (impChain F C) :=
  trueIn_of_force (impChain_orFree hF hC)
    (cirD_force (toCirD (fun _ => iax_cirD) (id_close F (h.mono Set.subset_union_right))) _
      fun χ hχ => absurd hχ (Set.notMem_empty χ)) hFr

theorem tr_impChain {𝒞 ℰ : Finset (Finset String)} {X : Finset String} (hX : X ∈ 𝒞) :
    ∀ {F : List PLLFormula} {C : PLLFormula}, Tr 𝒞 ℰ (impChain F C) true X →
      (∀ f ∈ F, Tr 𝒞 ℰ f true X) → Tr 𝒞 ℰ C true X
  | [], _, h, _ => h
  | γ :: F, _, h, hf => tr_impChain hX (F := F) (h.1 X hX (subset_refl _)
      (hf γ (List.mem_cons_self ..))) fun f h' => hf f (List.mem_cons_of_mem _ h')

/-! ## 5. The canonical chain -/

section Chain
open Classical

variable (Λ : List PLLFormula)

/-- Derivable implication from `Λ`, in IPC. -/
def Le (a b : PLLFormula) : Prop := ID (fun _ => False) {x | x ∈ Λ} (.ifThen a b)

/-- `⊤ := ⊥ ↠ ⊥`. -/
def topF : PLLFormula := .ifThen .falsePLL .falsePLL

def atomsL (S : List PLLFormula) : List String :=
  S.filterMap fun φ => match φ with
    | .prop a => some a
    | _ => none

/-- The state of a level: the atoms it implies. -/
noncomputable def lev (S : List PLLFormula) (ψ : PLLFormula) : Finset String :=
  ((atomsL S).filter fun a => decide (Le Λ ψ (.prop a))).toFinset

/-- The levels: `⊤` and the members of `S` that do not imply `⊥`. -/
noncomputable def levels (S : List PLLFormula) : List PLLFormula :=
  (topF :: S).filter fun ψ => decide (¬ Le Λ ψ .falsePLL)

/-- The chain frame of the levels. -/
noncomputable def frame (S : List PLLFormula) : Finset (Finset String) :=
  ((levels Λ S).map (lev Λ S)).toFinset

variable {Λ}

theorem le_refl' (a : PLLFormula) : Le Λ a a := ID.ded ID.self

theorem le_trans' {a b c : PLLFormula} (h₁ : Le Λ a b) (h₂ : Le Λ b c) : Le Λ a c :=
  ID.ded (h₂.wk.mp (h₁.wk.mp ID.self))

theorem le_top (a : PLLFormula) : Le Λ a topF := ID.ded (ID.ded ID.self)

theorem le_bot {a b : PLLFormula} (h : Le Λ a .falsePLL) : Le Λ a b :=
  ID.ded (ID.exfalso (h.wk.mp ID.self))

theorem le_and {ψ a b : PLLFormula} : Le Λ ψ (.and a b) ↔ Le Λ ψ a ∧ Le Λ ψ b :=
  ⟨fun h => ⟨ID.ded (h.wk.mp ID.self).and_left, ID.ded (h.wk.mp ID.self).and_right⟩,
    fun h => ID.ded (ID.and_intro (h.1.wk.mp ID.self) (h.2.wk.mp ID.self))⟩

theorem le_mp {χ a b : PLLFormula} (h : Le Λ χ (.ifThen a b)) (h' : Le Λ χ a) : Le Λ χ b :=
  ID.ded ((h.wk.mp ID.self).mp (h'.wk.mp ID.self))

theorem le_imp_of {ψ a b : PLLFormula} (h : Le Λ a b) : Le Λ ψ (.ifThen a b) := ID.ded h.wk

theorem le_imp_of' {ψ a b : PLLFormula} (h : Le Λ ψ b) : Le Λ ψ (.ifThen a b) :=
  ID.ded (ID.ded (h.wk.wk.mp ID.self.wk))

theorem le_hyp {f : PLLFormula} (hf : f ∈ Λ) : Le Λ topF f :=
  ID.ded (ID.hyp (Set.mem_insert_of_mem _ hf))

theorem of_le_top {C : PLLFormula} (h : Le Λ topF C) : ID (fun _ => False) {x | x ∈ Λ} C :=
  h.mp (ID.ded ID.self)

variable {S : List PLLFormula}

theorem mem_lev {ψ : PLLFormula} {a : String} :
    a ∈ lev Λ S ψ ↔ a ∈ atomsL S ∧ Le Λ ψ (.prop a) := by
  simp [lev]

theorem prop_mem_atomsL {a : String} (h : PLLFormula.prop a ∈ S) : a ∈ atomsL S :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem mem_levels {ψ : PLLFormula} : ψ ∈ levels Λ S ↔ ψ ∈ topF :: S ∧ ¬ Le Λ ψ .falsePLL := by
  simp only [levels, List.mem_filter, decide_eq_true_eq]

theorem mem_frame {Y : Finset String} : Y ∈ frame Λ S ↔ ∃ χ ∈ levels Λ S, lev Λ S χ = Y := by
  simp [frame]

theorem lev_anti {ψ χ : PLLFormula} (h : Le Λ ψ χ) : lev Λ S χ ⊆ lev Λ S ψ := fun _ ha =>
  mem_lev.2 ⟨(mem_lev.1 ha).1, le_trans' h (mem_lev.1 ha).2⟩

variable (htot : ∀ a ∈ S, ∀ b ∈ S, Le Λ a b ∨ Le Λ b a)
include htot

theorem tot' {a b : PLLFormula} (ha : a ∈ topF :: S) (hb : b ∈ topF :: S) :
    Le Λ a b ∨ Le Λ b a := by
  rcases List.mem_cons.1 ha with rfl | ha
  · exact .inr (le_top _)
  rcases List.mem_cons.1 hb with rfl | hb
  · exact .inl (le_top _)
  exact htot a ha b hb

theorem frame_isFrame : IsFrame (frame Λ S) ∅ := by
  refine ⟨fun X hX Y hY => ?_, Finset.empty_subset _⟩
  obtain ⟨χ₁, h₁, rfl⟩ := mem_frame.1 hX
  obtain ⟨χ₂, h₂, rfl⟩ := mem_frame.1 hY
  rcases tot' htot (mem_levels.1 h₁).1 (mem_levels.1 h₂).1 with h | h
  · exact .inr (lev_anti h)
  · exact .inl (lev_anti h)

variable (hSflat : ∀ s ∈ S, Flat s) (hSsub : ∀ s ∈ S, ∀ t ∈ sub s, t ∈ S)
include hSflat hSsub

/-- **The truth lemma** of the canonical chain. -/
theorem truth : ∀ φ : PLLFormula, φ ∈ S → ∀ ψ ∈ levels Λ S,
    (Tr (frame Λ S) ∅ φ true (lev Λ S ψ) ↔ Le Λ ψ φ) := by
  intro φ
  induction φ with
  | prop a =>
      intro hφ ψ _
      show a ∈ lev Λ S ψ ↔ _
      rw [mem_lev]
      exact ⟨fun h => h.2, fun h => ⟨prop_mem_atomsL hφ, h⟩⟩
  | falsePLL =>
      intro _ ψ hψ
      exact ⟨False.elim, fun h => ((mem_levels.1 hψ).2 h).elim⟩
  | and a b iha ihb =>
      intro hφ ψ hψ
      have ha := hSsub _ hφ a (by simp [sub, mem_sub_self])
      have hb := hSsub _ hφ b (by simp [sub, mem_sub_self])
      show Tr _ _ a true _ ∧ Tr _ _ b true _ ↔ _
      rw [iha ha ψ hψ, ihb hb ψ hψ, le_and]
  | or a b _ _ =>
      intro hφ
      exact ((hSflat _ hφ).1).elim
  | ifThen a b iha ihb =>
      intro hφ ψ hψ
      have ha := hSsub _ hφ a (by simp [sub, mem_sub_self])
      have hb := hSsub _ hφ b (by simp [sub, mem_sub_self])
      have hψ' := (mem_levels.1 hψ).1
      show (∀ Y ∈ frame Λ S, lev Λ S ψ ⊆ Y → Tr _ _ a true Y → Tr _ _ b true Y) ∧
        (true = false → _) ↔ _
      constructor
      · rintro ⟨H, -⟩
        by_cases hab : Le Λ a b
        · exact le_imp_of hab
        have haL : a ∈ levels Λ S :=
          mem_levels.2 ⟨List.mem_cons_of_mem _ ha, fun h => hab (le_bot h)⟩
        rcases tot' htot hψ' (List.mem_cons_of_mem _ ha) with h | h
        · have hψF : lev Λ S ψ ∈ frame Λ S := mem_frame.2 ⟨ψ, hψ, rfl⟩
          exact le_imp_of' ((ihb hb ψ hψ).1 (H _ hψF (subset_refl _) ((iha ha ψ hψ).2 h)))
        · exact (hab ((ihb hb a haL).1 (H _ (mem_frame.2 ⟨a, haL, rfl⟩) (lev_anti h)
            ((iha ha a haL).2 (le_refl' a))))).elim
      · intro h
        refine ⟨fun Y hY hsub hTa => ?_, fun e => by cases e⟩
        obtain ⟨χ, hχ, rfl⟩ := mem_frame.1 hY
        rcases tot' htot (mem_levels.1 hχ).1 hψ' with h' | h'
        · exact (ihb hb χ hχ).2 (le_mp (le_trans' h' h) ((iha ha χ hχ).1 hTa))
        · have e : lev Λ S χ = lev Λ S ψ := Finset.Subset.antisymm (lev_anti h') hsub
          rw [e] at hTa ⊢
          exact (ihb hb ψ hψ).2 (le_mp h ((iha ha ψ hψ).1 hTa))
  | somehow a _ =>
      intro hφ
      exact ((hSflat _ hφ).2).elim

/-- **The canonical chain**: a flat sequent `F ⇒ C`, true in the chain frame
of `Λ ⊇ F` over a subformula-closed `S` that `Λ` orders totally, is derivable
in IPC from `Λ`. -/
theorem chain_complete {F : List PLLFormula} {C : PLLFormula} (hFS : ∀ f ∈ F, f ∈ S)
    (hFΛ : ∀ f ∈ F, f ∈ Λ) (hC : C ∈ S) (hval : TrueIn (frame Λ S) ∅ (impChain F C)) :
    ID (fun _ => False) {x | x ∈ Λ} C := by
  by_cases h : Le Λ topF .falsePLL
  · exact ID.exfalso (of_le_top h)
  have htL : topF ∈ levels Λ S := mem_levels.2 ⟨List.mem_cons_self .., h⟩
  have hX : lev Λ S topF ∈ frame Λ S := mem_frame.2 ⟨_, htL, rfl⟩
  have := tr_impChain hX (hval.1 _ hX) fun f hf =>
    (truth htot hSflat hSsub f (hFS f hf) topF htL).2 (le_hyp (hFΛ f hf))
  exact of_le_top ((truth htot hSflat hSsub C hC topF htL).1 this)

end Chain

/-! ## 6. From G3iLL to the calculus -/

/-- A cut-free G3iLL derivation of a `◯`-free sequent is a derivation of the
calculus (it uses no *Split* and no *Lin*). -/
theorem sc_to_der {K : List PLLFormula} {n : Nat} {Γ : List PLLFormula} {C : PLLFormula}
    (d : SCh n Γ C) : (∀ x ∈ Γ, isIPL x) → isIPL C → Nonempty (Der K Γ C) := by
  induction d with
  | init h => exact fun _ _ => ⟨.ax h⟩
  | botL h => exact fun _ _ => ⟨.botL h⟩
  | andR _ _ ih₁ ih₂ =>
      intro hΓ hC
      obtain ⟨d₁⟩ := ih₁ hΓ hC.1
      obtain ⟨d₂⟩ := ih₂ hΓ hC.2
      exact ⟨.andR d₁ d₂⟩
  | andL h _ ih =>
      intro hΓ hC
      have hab := hΓ _ h
      obtain ⟨d⟩ := ih (cons_ipl hab.1 (cons_ipl hab.2 hΓ)) hC
      exact ⟨.andL h d⟩
  | orR1 _ ih =>
      intro hΓ hC
      obtain ⟨d⟩ := ih hΓ hC.1
      exact ⟨.orR₁ d⟩
  | orR2 _ ih =>
      intro hΓ hC
      obtain ⟨d⟩ := ih hΓ hC.2
      exact ⟨.orR₂ d⟩
  | orL h _ _ ih₁ ih₂ =>
      intro hΓ hC
      have hab := hΓ _ h
      obtain ⟨d₁⟩ := ih₁ (cons_ipl hab.1 hΓ) hC
      obtain ⟨d₂⟩ := ih₂ (cons_ipl hab.2 hΓ) hC
      exact ⟨.orL h d₁ d₂⟩
  | impR _ ih =>
      intro hΓ hC
      obtain ⟨d⟩ := ih (cons_ipl hC.1 hΓ) hC.2
      exact ⟨.impR d⟩
  | impL h _ _ ih₁ ih₂ =>
      intro hΓ hC
      have hab := hΓ _ h
      obtain ⟨d₁⟩ := ih₁ hΓ hab.1
      obtain ⟨d₂⟩ := ih₂ (cons_ipl hab.2 hΓ) hC
      exact ⟨.impL h d₁ d₂⟩
  | laxR _ _ => exact fun _ hC => hC.elim
  | laxL h _ _ => exact fun hΓ _ => (hΓ _ h).elim

/-! ## 7. The flat stage -/

/-- *Lin* on every pair of a list: it suffices to derive `C` from each
choice `Θ` of one comparison per pair. -/
theorem lin_all {K : List PLLFormula} {C : PLLFormula} (hC : Flat C) :
    ∀ (ps : List (PLLFormula × PLLFormula)),
      (∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K ∧ Flat p.1 ∧ Flat p.2) → ∀ Δ : List PLLFormula,
      (∀ Θ : List PLLFormula, (∀ x ∈ Θ, Flat x) →
        (∀ p ∈ ps, PLLFormula.ifThen p.1 p.2 ∈ Θ ∨ PLLFormula.ifThen p.2 p.1 ∈ Θ) →
        Nonempty (Der K (Θ ++ Δ) C)) →
      Nonempty (Der K Δ C)
  | [], _, _, h => h [] (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil)
  | p :: ps, hps, Δ, h => by
      obtain ⟨hα, hβ, hα', hβ'⟩ := hps p (List.mem_cons_self ..)
      have hps' := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      have side : ∀ x, Flat x →
          (x = PLLFormula.ifThen p.1 p.2 ∨ x = PLLFormula.ifThen p.2 p.1) →
          Nonempty (Der K (x :: Δ) C) := fun x hx hxe =>
        lin_all hC ps hps' (x :: Δ) fun Θ hΘ hor => by
          have := h (Θ ++ [x]) (by
              intro y hy
              rcases List.mem_append.1 hy with hy | hy
              · exact hΘ y hy
              · rw [List.mem_singleton.1 hy]; exact hx) (by
              intro q hq
              rcases List.mem_cons.1 hq with rfl | hq
              · rcases hxe with rfl | rfl
                · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
                · exact .inr (List.mem_append_right _ (List.mem_singleton_self _))
              · exact (hor q hq).imp (List.mem_append_left _) (List.mem_append_left _))
          rwa [List.append_assoc, List.singleton_append] at this
      obtain ⟨d₁⟩ := side (.ifThen p.1 p.2) ⟨⟨hα'.1, hβ'.1⟩, ⟨hα'.2, hβ'.2⟩⟩ (.inl rfl)
      obtain ⟨d₂⟩ := side (.ifThen p.2 p.1) ⟨⟨hβ'.1, hα'.1⟩, ⟨hβ'.2, hα'.2⟩⟩ (.inr rfl)
      exact ⟨.lin hα hβ hα' hβ' hC d₁ d₂⟩

/-- **The flat stage.**  A flat sequent `F ⇒ C` derivable in `IpcD IAx`, whose
subformulas lie in `K`, is derivable in the calculus from any context
`Δ ⊇ F` of `◯`-free formulas. -/
theorem flat_stage {K F : List PLLFormula} {C : PLLFormula} (hF : ∀ f ∈ F, Flat f)
    (hC : Flat C) (hK : ∀ s ∈ (C :: F).flatMap sub, s ∈ K) (h : ID IAx {x | x ∈ F} C)
    (Δ : List PLLFormula) (hFΔ : ∀ f ∈ F, f ∈ Δ) (hΔ : ∀ x ∈ Δ, isIPL x) :
    Nonempty (Der K Δ C) := by
  have hflat : ∀ x ∈ C :: F, Flat x := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hC
    · exact hF x hx
  have hSflat : ∀ s ∈ (C :: F).flatMap sub, Flat s := fun s hs => by
    obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
    exact sub_flat (hflat x hx) hs
  have hSsub : ∀ s ∈ (C :: F).flatMap sub, ∀ t ∈ sub s, t ∈ (C :: F).flatMap sub :=
    fun s hs t ht => by
      obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
      exact List.mem_flatMap.2 ⟨x, hx, sub_trans hs ht⟩
  refine lin_all hC (((C :: F).flatMap sub).flatMap fun a =>
      ((C :: F).flatMap sub).map fun b => (a, b)) ?_ Δ fun Θ hΘ hor => ?_
  · intro p hp
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    exact ⟨hK a ha, hK b hb, hSflat a ha, hSflat b hb⟩
  have htot : ∀ a ∈ (C :: F).flatMap sub, ∀ b ∈ (C :: F).flatMap sub,
      Le (Θ ++ F) a b ∨ Le (Θ ++ F) b a := fun a ha b hb =>
    (hor (a, b) (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩)).imp
      (fun h => ID.hyp (List.mem_append_left _ h)) (fun h => ID.hyp (List.mem_append_left _ h))
  have hval := frames_of_ID (fun f hf => (hF f hf).1) hC.1 h (frame_isFrame htot)
  have hd := chain_complete htot hSflat hSsub
    (fun f hf => List.mem_flatMap.2 ⟨f, List.mem_cons_of_mem _ hf, mem_sub_self f⟩)
    (fun f hf => List.mem_append_right _ hf)
    (List.mem_flatMap.2 ⟨C, List.mem_cons_self .., mem_sub_self C⟩) hval
  obtain ⟨Δ', hΔ', p⟩ := hd
  have p' := ipl_rename p (Θ ++ Δ) fun ψ hψ => (hΔ' ψ hψ).elim (fun h => by
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hFΔ _ h)) False.elim
  obtain ⟨n, d⟩ := cutElimination.mp (ipl_to_lax p')
  refine sc_to_der d (fun x hx => ?_) hC.2
  rcases List.mem_append.1 hx with hx | hx
  · exact (hΘ x hx).2
  · exact hΔ x hx

/-! ## 8. The right and left stages -/

/-- What the stages need of the formulas they meet: closure under
subformulas and normal forms, the flat ones in the comparison set. -/
structure Inv (K : List PLLFormula) (M : PLLFormula → Prop) : Prop where
  hsub : ∀ φ, M φ → ∀ ψ ∈ sub φ, M ψ
  hdnf : ∀ φ, M φ → ¬ OrFree φ → ∀ α ∈ dnf φ, M α
  hlin : ∀ φ, M φ → Flat φ → φ ∈ K
  hipl : ∀ φ, M φ → isIPL φ

theorem mem_sub_left {a b : PLLFormula} : a ∈ sub (.ifThen a b) ∧ b ∈ sub (.ifThen a b) ∧
    a ∈ sub (.and a b) ∧ b ∈ sub (.and a b) ∧ a ∈ sub (.or a b) ∧ b ∈ sub (.or a b) := by
  simp [sub, mem_sub_self]

section Stages
variable {K : List PLLFormula} {M : PLLFormula → Prop} (I : Inv K M)
include I

theorem flat_case {C : PLLFormula} (hC : M C) (hfl : OrFree C) {F Δ : List PLLFormula}
    (hF : ∀ f ∈ F, Flat f ∧ M f) (hFΔ : ∀ f ∈ F, f ∈ Δ) (hΔ : ∀ x ∈ Δ, isIPL x)
    (h : ID IAx {x | x ∈ F} C) : Nonempty (Der K Δ C) := by
  have hflat : ∀ x ∈ C :: F, Flat x ∧ M x := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨⟨hfl, I.hipl _ hC⟩, hC⟩
    · exact hF x hx
  refine flat_stage (fun f hf => (hF f hf).1) ⟨hfl, I.hipl _ hC⟩ (fun s hs => ?_) h Δ hFΔ hΔ
  obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
  exact I.hlin s (I.hsub x (hflat x hx).2 s hs) (sub_flat (hflat x hx).1 hs)

/-- **The right stage**, by induction on the conclusion. -/
theorem right_stage : ∀ (C : PLLFormula), M C → ∀ (F Δ : List PLLFormula),
    (∀ f ∈ F, Flat f ∧ M f) → (∀ f ∈ F, f ∈ Δ) → (∀ x ∈ Δ, isIPL x) →
    ID IAx {x | x ∈ F} C → Nonempty (Der K Δ C) := by
  intro C
  induction C with
  | prop _ => exact fun hC F Δ hF hFΔ hΔ h => flat_case I hC trivial hF hFΔ hΔ h
  | falsePLL => exact fun hC F Δ hF hFΔ hΔ h => flat_case I hC trivial hF hFΔ hΔ h
  | and a b iha ihb =>
      intro hC F Δ hF hFΔ hΔ h
      have ha := I.hsub _ hC a (mem_sub_left (a := a) (b := b)).2.2.1
      have hb := I.hsub _ hC b (mem_sub_left (a := a) (b := b)).2.2.2.1
      obtain ⟨d₁⟩ := iha ha F Δ hF hFΔ hΔ h.and_left
      obtain ⟨d₂⟩ := ihb hb F Δ hF hFΔ hΔ h.and_right
      exact ⟨.andR d₁ d₂⟩
  | or a b iha ihb =>
      intro hC F Δ hF hFΔ hΔ h
      have ha := I.hsub _ hC a (mem_sub_left (a := a) (b := b)).2.2.2.2.1
      have hb := I.hsub _ hC b (mem_sub_left (a := a) (b := b)).2.2.2.2.2
      rcases dp_flat (fun f hf => (hF f hf).1) (I.hipl a ha) (I.hipl b hb) h with h | h
      · obtain ⟨d⟩ := iha ha F Δ hF hFΔ hΔ h
        exact ⟨.orR₁ d⟩
      · obtain ⟨d⟩ := ihb hb F Δ hF hFΔ hΔ h
        exact ⟨.orR₂ d⟩
  | ifThen a b _ ihb =>
      intro hC F Δ hF hFΔ hΔ h
      have ha := I.hsub _ hC a (mem_sub_left (a := a) (b := b)).1
      have hb := I.hsub _ hC b (mem_sub_left (a := a) (b := b)).2.1
      by_cases hA : OrFree a
      · obtain ⟨d⟩ := ihb hb (a :: F) (a :: Δ)
          (fun f hf => by
            rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨⟨hA, I.hipl _ ha⟩, ha⟩
            · exact hF f hf)
          (fun f hf => by
            rcases List.mem_cons.1 hf with rfl | hf
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hFΔ f hf))
          (cons_ipl (I.hipl _ ha) hΔ)
          (by rw [set_cons]; exact h.wk.mp ID.self)
        exact ⟨.impR d⟩
      · have hd : ∀ α ∈ dnf a, Nonempty (Der K (α :: a :: Δ) b) := fun α hα =>
          ihb hb (α :: F) (α :: a :: Δ)
            (fun f hf => by
              rcases List.mem_cons.1 hf with rfl | hf
              · exact ⟨dnf_flat (I.hipl _ ha) hα, I.hdnf _ ha hA f hα⟩
              · exact hF f hf)
            (fun f hf => by
              rcases List.mem_cons.1 hf with rfl | hf
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hFΔ f hf)))
            (cons_ipl (dnf_isIPL a (I.hipl _ ha) α hα) (cons_ipl (I.hipl _ ha) hΔ))
            (by rw [set_cons]; exact h.wk.mp ((dnf_equiv a (I.hipl _ ha) _).2 α hα ID.self))
        exact ⟨.impR (.split (List.mem_cons_self ..) hA (I.hipl _ ha)
          fun α hα => (hd α hα).some)⟩
  | somehow _ _ => exact fun hC => (I.hipl _ hC).elim

/-- **The left stage**: the formulas of `L` still to be split. -/
theorem left_stage {C : PLLFormula} (hC : M C) : ∀ (L F Δ : List PLLFormula),
    (∀ x ∈ L, M x ∧ x ∈ Δ) → (∀ f ∈ F, Flat f ∧ M f) → (∀ f ∈ F, f ∈ Δ) →
    (∀ x ∈ Δ, isIPL x) → ID IAx {x | x ∈ L ++ F} C → Nonempty (Der K Δ C)
  | [], F, Δ, _, hF, hFΔ, hΔ, h => right_stage I C hC F Δ hF hFΔ hΔ h
  | γ :: L, F, Δ, hL, hF, hFΔ, hΔ, h => by
      have hγ := hL γ (List.mem_cons_self ..)
      have hL' : ∀ x ∈ L, M x ∧ x ∈ Δ := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      by_cases hor : OrFree γ
      · refine left_stage hC L (γ :: F) Δ hL' (fun f hf => ?_) (fun f hf => ?_) hΔ
          (h.mono fun x hx => ?_)
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨⟨hor, I.hipl _ hγ.1⟩, hγ.1⟩
          · exact hF f hf
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact hγ.2
          · exact hFΔ f hf
        · simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_append] at hx ⊢
          tauto
      · have hd : ∀ α ∈ dnf γ, Nonempty (Der K (α :: Δ) C) := fun α hα => by
          refine left_stage hC L (α :: F) (α :: Δ)
            (fun x hx => ⟨(hL' x hx).1, List.mem_cons_of_mem _ (hL' x hx).2⟩)
            (fun f hf => ?_) (fun f hf => ?_)
            (cons_ipl (dnf_isIPL γ (I.hipl _ hγ.1) α hα) hΔ) ?_
          · rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨dnf_flat (I.hipl _ hγ.1) hα, I.hdnf _ hγ.1 hor f hα⟩
            · exact hF f hf
          · rcases List.mem_cons.1 hf with rfl | hf
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hFΔ f hf)
          · have hγd : ID IAx {x | x ∈ L ++ α :: F} γ :=
              (dnf_equiv γ (I.hipl _ hγ.1) _).2 α hα
                (ID.hyp (List.mem_append_right _ (List.mem_cons_self ..)))
            refine ID.cut hγd (h.mono fun x hx => ?_)
            simp only [Set.mem_setOf_eq, Set.mem_insert_iff, List.mem_cons,
              List.mem_append] at hx ⊢
            tauto
        exact ⟨.split hγ.2 hor (I.hipl _ hγ.1) fun α hα => (hd α hα).some⟩

end Stages

/-! ## 9. Completeness -/

theorem inv_cl₀ (Γ : List PLLFormula) (C : PLLFormula) :
    Inv (linSet Γ C) fun φ => isIPL φ ∧ φ ∈ cl₀ Γ C where
  hsub := fun _ hφ _ hψ => ⟨sub_isIPL hφ.1 hψ, mem_cl₀_sub hφ.2 hψ⟩
  hdnf := fun φ hφ hor _ hα => ⟨dnf_isIPL φ hφ.1 _ hα, mem_cl₀_dnf hφ.2 hor hα⟩
  hlin := fun _ hφ hfl => mem_linSet hφ.2 hfl
  hipl := fun _ hφ => hφ.1

/-- **C2.** -/
theorem c2 : C2 := by
  intro Γ C hΓ hC h
  refine left_stage (inv_cl₀ Γ C) ⟨hC, mem_cl₀_root (List.mem_cons_self ..)⟩ Γ [] Γ
    (fun x hx => ⟨⟨hΓ x hx, mem_cl₀_root (List.mem_cons_of_mem _ hx)⟩, hx⟩)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) hΓ ?_
  rw [List.append_nil]
  exact h

end PLLND.PST.CutFree

#axioms_within_file [propext, Classical.choice, Quot.sound]
