import LaxLogic.PLL.Semantics.CircuitComplete
import Mathlib.Order.Preorder.Finite

/-!
# The substitution-closed part of the logic of circuits

`UnboundedValid` is not closed under substitution (`not_substitution_closed`):
its atoms are statements `a = i` about one signal.  `SchemValid φ` says that
every substitution instance of `φ` is valid in all circuits.

* `schemValid_iff_finiteProblem`: for `◯`-free `φ`, `SchemValid φ` iff `φ` is in
  Medvedev's logic `ML`.
* `erase_axiomatises`: from axiom schemas for `SchemValid` over PLL, erasing `◯`
  gives axiom schemas for `ML` over IPC.  So a finite list for the first would give
  a finite list for the second (`schemValid_not_finitely_axiomatised`; that `ML`
  has none is Maksimova, Skvortsov and Shehtman 1979, taken as a hypothesis).
* `not_schemValid_iff`: `φ ∉ SchemValid` iff some instance fails, which is
  decidable instance by instance; so `SchemValid` is co-r.e.

The map from sets of points to up-sets in §1 is the usual passage between
Medvedev's frames of nonempty subsets and finite distributive lattices.  (An
earlier version of this comment attributed a theorem about those lattices to
a paper of 2022 from memory; the attribution was not confirmed, and is
withdrawn.)
-/

open PLLFormula

namespace PLLND.Circuits

/-- Every substitution instance is valid in all circuits. -/
def SchemValid (φ : PLLFormula) : Prop := ∀ σ : String → PLLFormula, UnboundedValid (subst σ φ)

/-! ## 1. Sets of points and up-sets -/

section Team
variable {K : Type} [PartialOrder K]

/-- The up-set of a set `S` of points: the points all of whose successors are in
`S`, and a chosen maximal point `c x` above each `x ∈ S`. -/
def img (c : K → K) (S : Set K) : Set K := {k | (∀ y, k ≤ y → y ∈ S) ∨ ∃ x ∈ S, c x = k}

variable {c : K → K}

theorem img_mono {S S' : Set K} (h : S ⊆ S') : img c S ⊆ img c S' := fun _ hk =>
  hk.imp (fun hk y hy => h (hk y hy)) fun ⟨x, hx, e⟩ => ⟨x, h hx, e⟩

theorem img_up (hm : ∀ x y, c x ≤ y → y = c x) {S : Set K} {k y : K} (hk : k ∈ img c S)
    (hy : k ≤ y) : y ∈ img c S := by
  rcases hk with hk | ⟨x, hx, rfl⟩
  · exact .inl fun z hz => hk z (hy.trans hz)
  · exact .inr ⟨x, hx, (hm x y hy).symm⟩

theorem img_nonempty {S : Set K} (h : S.Nonempty) : (img c S).Nonempty :=
  h.elim fun x hx => ⟨c x, .inr ⟨x, hx, rfl⟩⟩

/-- Every up-set inside `img c S` is `img c S'` for some `S' ⊆ S`. -/
theorem img_back (hc : ∀ x, x ≤ c x) (hm : ∀ x y, c x ≤ y → y = c x) {S U : Set K}
    (hUS : U ⊆ img c S) (hU : ∀ k ∈ U, ∀ y, k ≤ y → y ∈ U) : ∃ S' ⊆ S, img c S' = U := by
  classical
  have tok : ∀ m : K, ∃ x, (m ∈ U ∧ m ∉ S) → x ∈ S ∧ c x = m := by
    intro m
    by_cases h : m ∈ U ∧ m ∉ S
    · rcases hUS h.1 with h' | ⟨x, hx, e⟩
      · exact (h.2 (h' m le_rfl)).elim
      · exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨m, fun h' => (h h').elim⟩
  choose t ht using tok
  let S' : Set K := {x | (x ∈ U ∧ ∀ y, x ≤ y → y ∈ S) ∨ ∃ m, (m ∈ U ∧ m ∉ S) ∧ t m = x}
  have hS' : S' ⊆ S := by
    rintro x (⟨_, h⟩ | ⟨m, h, rfl⟩)
    · exact h x le_rfl
    · exact (ht m h).1
  refine ⟨S', hS', Set.Subset.antisymm ?_ ?_⟩
  · rintro k (hk | ⟨x, hx, rfl⟩)
    · rcases hk k le_rfl with h | ⟨m, h, rfl⟩
      · exact h.1
      · exact (h.2 ((ht m h).2 ▸ hS' (hk _ (hc _)))).elim
    · rcases hx with h | ⟨m, h, rfl⟩
      · exact hU x h.1 _ (hc x)
      · rw [(ht m h).2]; exact h.1
  · intro k hk
    by_cases h : ∀ y, k ≤ y → y ∈ S
    · exact .inl fun y hy => .inl ⟨hU k hk y hy, fun z hz => h z (hy.trans hz)⟩
    · rcases hUS hk with h' | ⟨x, hx, rfl⟩
      · exact (h h').elim
      · have hn : c x ∉ S := fun h' => h fun y hy => hm x y hy ▸ h'
        exact .inr ⟨t (c x), .inr ⟨c x, ⟨hk, hn⟩, rfl⟩, (ht _ ⟨hk, hn⟩).2⟩

variable {T : PLLFormula → K → Prop}

theorem choices_true (himp : ∀ α β k, T (.ifThen α β) k ↔ ∀ y, k ≤ y → T α y → T β y)
    (hbot : ∀ k, ¬ T .falsePLL k) (hand : ∀ α β k, T (.and α β) k ↔ T α k ∧ T β k)
    {βs : List PLLFormula} {U : Set K} : ∀ αs : List PLLFormula,
    (∀ α ∈ αs, ∃ β ∈ βs, ∀ k ∈ U, T (.ifThen α β) k) → ∃ γ ∈ choices αs βs, ∀ k ∈ U, T γ k
  | [], _ => ⟨_, List.mem_singleton.2 rfl, fun k _ => (himp _ _ k).2 fun y _ h => (hbot y h).elim⟩
  | α :: αs, h => by
      obtain ⟨β, hβ, h₁⟩ := h α (List.mem_cons_self ..)
      obtain ⟨γ, hγ, h₂⟩ := choices_true himp hbot hand αs
        fun α hα => h α (List.mem_cons_of_mem _ hα)
      exact ⟨_, mem_choices.2 ⟨β, hβ, γ, hγ, rfl⟩, fun k hk => (hand _ _ k).2 ⟨h₁ k hk, h₂ k hk⟩⟩

omit [PartialOrder K] in
theorem choices_true' (hand : ∀ α β k, T (.and α β) k ↔ T α k ∧ T β k)
    {βs : List PLLFormula} : ∀ αs : List PLLFormula, ∀ γ ∈ choices αs βs,
    ∀ α ∈ αs, ∃ β ∈ βs, ∀ k, T γ k → T (.ifThen α β) k
  | α' :: αs, _, h, α, hα => by
      obtain ⟨β, hβ, γ', hγ', rfl⟩ := mem_choices.1 h
      rcases List.mem_cons.1 hα with rfl | hα
      · exact ⟨β, hβ, fun k h => ((hand _ _ k).1 h).1⟩
      · obtain ⟨β', hβ', h'⟩ := choices_true' hand αs γ' hγ' α hα
        exact ⟨β', hβ', fun k h => h' k ((hand _ _ k).1 h).2⟩

/-- Let an atom `p` hold at `S` when some disjunct of `σ p` is true on `img c S`.
Then the same is true of every `◯`-free formula. -/
theorem team_iff (hc : ∀ x, x ≤ c x) (hm : ∀ x y, c x ≤ y → y = c x)
    (hmono : ∀ α, OrFree α → ∀ k y, k ≤ y → T α k → T α y)
    (himp : ∀ α β k, T (.ifThen α β) k ↔ ∀ y, k ≤ y → T α y → T β y)
    (hbot : ∀ k, ¬ T .falsePLL k) (hand : ∀ α β k, T (.and α β) k ↔ T α k ∧ T β k)
    (σ : String → PLLFormula) {v : String → Set (Set K)}
    {hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a}
    (hvσ : ∀ a S, S ∈ v a ↔ ∃ α ∈ nf (σ a), ∀ k ∈ img c S, T α k) (φ : PLLFormula) :
    isIPL φ → ∀ S : {S : Set K // S.Nonempty},
      ((medvedevModel K v hv).force S φ ↔ ∃ α ∈ nf (subst σ φ), ∀ k ∈ img c S.1, T α k) := by
  induction φ with
  | prop a => exact fun _ S => hvσ a S.1
  | falsePLL =>
      refine fun _ S => ⟨fun h => h.elim, fun ⟨α, hα, h⟩ => ?_⟩
      obtain ⟨k, hk⟩ := img_nonempty (c := c) S.2
      exact (hbot k (List.mem_singleton.1 hα ▸ h k hk)).elim
  | and φ ψ ihφ ihψ =>
      refine fun hφ S => (and_congr (ihφ hφ.1 S) (ihψ hφ.2 S)).trans ⟨?_, ?_⟩
      · rintro ⟨⟨α, hα, h⟩, β, hβ, h'⟩
        exact ⟨_, List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩,
          fun k hk => (hand _ _ k).2 ⟨h k hk, h' k hk⟩⟩
      · rintro ⟨γ, hγ, h⟩
        obtain ⟨α, hα, hγ⟩ := List.mem_flatMap.1 hγ
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
        exact ⟨⟨α, hα, fun k hk => ((hand _ _ k).1 (h k hk)).1⟩,
          β, hβ, fun k hk => ((hand _ _ k).1 (h k hk)).2⟩
  | or φ ψ ihφ ihψ =>
      refine fun hφ S => (or_congr (ihφ hφ.1 S) (ihψ hφ.2 S)).trans ⟨?_, ?_⟩
      · rintro (⟨α, hα, h⟩ | ⟨α, hα, h⟩)
        · exact ⟨α, List.mem_append_left _ hα, h⟩
        · exact ⟨α, List.mem_append_right _ hα, h⟩
      · rintro ⟨α, hα, h⟩
        exact (List.mem_append.1 hα).imp (fun hα => ⟨α, hα, h⟩) fun hα => ⟨α, hα, h⟩
  | ifThen φ ψ ihφ ihψ =>
      intro hφ S
      constructor
      · intro h
        refine choices_true himp hbot hand _ fun α hα => ?_
        by_cases hne : {k | k ∈ img c S.1 ∧ T α k}.Nonempty
        · obtain ⟨S', hS', e⟩ := img_back (S := S.1) hc hm
            (U := {k | k ∈ img c S.1 ∧ T α k}) (fun _ h => h.1)
            fun k hk y hy => ⟨img_up hm hk.1 hy, hmono α (nf_orFree _ α hα) k y hy hk.2⟩
          have hne' : S'.Nonempty := by
            by_contra h0
            rw [Set.not_nonempty_iff_eq_empty] at h0
            obtain ⟨k, hk⟩ := hne
            rw [← e, h0] at hk
            rcases hk with hk | ⟨_, hx, _⟩
            · exact hk k le_rfl
            · exact hx
          obtain ⟨β, hβ, h'⟩ := (ihψ hφ.2 ⟨S', hne'⟩).1 (h ⟨S', hne'⟩ hS'
            ((ihφ hφ.1 ⟨S', hne'⟩).2 ⟨α, hα, fun k hk => by
              have hk : k ∈ img c S' := hk
              rw [e] at hk; exact hk.2⟩))
          refine ⟨β, hβ, fun k hk => (himp _ _ k).2 fun y hy hα' => h' y ?_⟩
          show y ∈ img c S'
          rw [e]; exact ⟨img_up hm hk hy, hα'⟩
        · obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (nf_ne (subst σ ψ))
          exact ⟨β, hβ, fun k hk => (himp _ _ k).2 fun y hy hα' =>
            (hne ⟨y, img_up hm hk hy, hα'⟩).elim⟩
      · rintro ⟨γ, hγ, h⟩ S' hS' hφ'
        obtain ⟨α, hα, h₁⟩ := (ihφ hφ.1 S').1 hφ'
        obtain ⟨β, hβ, h₂⟩ := choices_true' hand _ γ hγ α hα
        exact (ihψ hφ.2 S').2 ⟨β, hβ, fun k hk =>
          (himp _ _ k).1 (h₂ k (h k (img_mono hS' hk))) k le_rfl (h₁ k hk)⟩
  | somehow φ => exact fun hφ => hφ.elim

end Team

/-- `ML` is sound for the nonempty subsets of any finite set. -/
theorem FiniteProblemValid.force {φ : PLLFormula} (h : FiniteProblemValid φ) {P : Type}
    [Finite P] (v : String → Set (Set P)) (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a)
    (D : {D : Set P // D.Nonempty}) : (medvedevModel P v hv).force D φ := by
  obtain ⟨d, hd⟩ := h (fun _ => {E : Set P // E.Nonempty}) (fun _ => inferInstance)
    (fun _ => ⟨D⟩)
  refine (medvedev_force_iff (fun _ => ⟨D⟩) (fun x a => {E | x ∈ E.1 ∧ E.1 ∈ v a})
    (fun a E hE => ⟨fun hEa => ⟨⟨E, hE⟩, fun x hx => ⟨hx, hEa⟩⟩, ?_⟩) φ D).2
    ⟨d, fun x _ => hd _⟩
  rintro ⟨u, hu⟩
  obtain ⟨x, hx⟩ := hE
  exact hv a u.1 E (fun y hy => (hu y hy).1) (hu x hx).2

/-! ## 2. The points: all worlds of all frames on `𝒱` -/

/-- A frame on `𝒱` with one of its worlds. -/
structure Pt (𝒱 : Finset String) where
  𝒞 : {s // s ∈ 𝒱.powerset.powerset}
  ℰ : {s // s ∈ 𝒱.powerset.powerset}
  run : Bool
  X : {s // s ∈ 𝒱.powerset}
  frame : IsFrame 𝒞.1 ℰ.1
  mem : X.1 ∈ 𝒞.1
  wait : run = false → X.1 ∈ ℰ.1

namespace Pt
variable {𝒱 : Finset String}

theorem ext' {k l : Pt 𝒱} (h₁ : k.𝒞 = l.𝒞) (h₂ : k.ℰ = l.ℰ) (h₃ : k.run = l.run)
    (h₄ : k.X = l.X) : k = l := by
  cases k; cases l; cases h₁; cases h₂; cases h₃; cases h₄; rfl

instance : Finite (Pt 𝒱) :=
  Finite.of_injective (β := {s // s ∈ 𝒱.powerset.powerset} × {s // s ∈ 𝒱.powerset.powerset} ×
    Bool × {s // s ∈ 𝒱.powerset}) (fun k => (k.𝒞, k.ℰ, k.run, k.X)) fun k l h => by
      simp only [Prod.mk.injEq] at h
      exact ext' h.1 h.2.1 h.2.2.1 h.2.2.2

instance : PartialOrder (Pt 𝒱) where
  le k l := k.𝒞 = l.𝒞 ∧ k.ℰ = l.ℰ ∧ k.X.1 ⊆ l.X.1 ∧ (k.run = true → l.run = true)
  le_refl _ := ⟨rfl, rfl, fun _ h => h, id⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1,
    h'.2.2.2 ∘ h.2.2.2⟩
  le_antisymm k l h h' := ext' h.1 h.2.1 (Bool.eq_iff_iff.2 ⟨h.2.2.2, h'.2.2.2⟩)
    (Subtype.ext (h.2.2.1.antisymm h'.2.2.1))

/-- Truth at a point. -/
def T (α : PLLFormula) (k : Pt 𝒱) : Prop := Tr k.𝒞.1 k.ℰ.1 α k.run k.X.1

theorem T_mono (α : PLLFormula) (k l : Pt 𝒱) (h : k ≤ l) : T α k → T α l := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold T
  rw [h₁, h₂]
  exact Tr.mono l.frame α h₃ l.mem h₄

theorem T_imp (α β : PLLFormula) (k : Pt 𝒱) :
    T (.ifThen α β) k ↔ ∀ l, k ≤ l → T α l → T β l := by
  constructor
  · rintro h ⟨𝒞, ℰ, m, X, hF, hX, hw⟩ ⟨h₁, h₂, h₃, h₄⟩
    obtain rfl : k.𝒞 = 𝒞 := h₁
    obtain rfl : k.ℰ = ℰ := h₂
    cases m with
    | true => exact h.1 X.1 hX h₃
    | false =>
        refine h.2 ?_ X.1 (hw rfl) h₃
        cases e : k.run with
        | false => rfl
        | true => exact absurd (h₄ e) Bool.false_ne_true
  · intro h
    refine ⟨fun Y hY hXY => ?_, fun hk Y hY hXY => ?_⟩
    · exact h ⟨k.𝒞, k.ℰ, true, ⟨Y, Finset.mem_powerset.1 k.𝒞.2 hY⟩, k.frame, hY,
        fun h => Bool.noConfusion h⟩ ⟨rfl, rfl, hXY, fun _ => rfl⟩
    · exact h ⟨k.𝒞, k.ℰ, false, ⟨Y, Finset.mem_powerset.1 k.ℰ.2 hY⟩, k.frame, k.frame.2 hY,
        fun _ => hY⟩ ⟨rfl, rfl, hXY, fun h => by rw [hk] at h; cases h⟩

theorem exists_max (k : Pt 𝒱) : ∃ m, k ≤ m ∧ ∀ y, m ≤ y → y = m := by
  obtain ⟨m, hkm, hm⟩ := (Set.finite_univ (α := Pt 𝒱)).exists_le_maximal (Set.mem_univ k)
  exact ⟨m, hkm, fun y hy => (hm.le_of_ge trivial hy).antisymm hy⟩

end Pt

/-! ## 3. The `◯`-free part is Medvedev's logic -/

theorem finiteProblem_of_schemValid {φ : PLLFormula} (h : SchemValid φ) :
    FiniteProblemValid φ :=
  (finiteProblem_iff_schematic φ).2 fun σ => (singleton_erase _).1
    ((constantCircuits_iff_singleton_pos _).1 fun C _ =>
      (unboundedValid_iff _).1 (h σ) _ pos C)

theorem atoms_subst (σ : String → PLLFormula) (φ : PLLFormula) :
    ∀ p ∈ atoms (subst σ φ), ∃ a ∈ atoms φ, p ∈ atoms (σ a) := by
  induction φ with
  | prop a => exact fun p hp => ⟨a, List.mem_singleton.2 rfl, hp⟩
  | falsePLL => exact fun p hp => (List.not_mem_nil hp).elim
  | somehow φ ih => exact ih
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | ifThen φ ψ ihφ ihψ =>
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact (ihφ p hp).imp fun a h => ⟨List.mem_append_left _ h.1, h.2⟩
      · exact (ihψ p hp).imp fun a h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem schemValid_of_finiteProblem {φ : PLLFormula} (hφ : isIPL φ)
    (h : FiniteProblemValid φ) : SchemValid φ := by
  intro σ
  let 𝒱 := (atoms (subst σ φ)).toFinset
  refine (unboundedValid_iff_frames (𝒱 := 𝒱) fun _ hp => List.mem_toFinset.2 hp).2 ?_
  choose c hc hm using Pt.exists_max (𝒱 := 𝒱)
  have hv : ∀ (a : String) (D E : Set (Pt 𝒱)), E ⊆ D →
      D ∈ {S | ∃ α ∈ nf (σ a), ∀ k ∈ img c S, Pt.T α k} →
      E ∈ {S | ∃ α ∈ nf (σ a), ∀ k ∈ img c S, Pt.T α k} := fun _ _ _ hE ⟨α, hα, h⟩ =>
    ⟨α, hα, fun k hk => h k (img_mono hE hk)⟩
  let k₀ : Pt 𝒱 := ⟨⟨{∅}, by simp⟩, ⟨∅, by simp⟩, true, ⟨∅, by simp⟩,
    ⟨by simp, by simp⟩, by simp, fun h => Bool.noConfusion h⟩
  obtain ⟨α, hα, h'⟩ := (team_iff (T := Pt.T) hc hm (fun α _ => Pt.T_mono α) Pt.T_imp
    (fun _ h => h) (fun _ _ _ => Iff.rfl) σ (hv := hv) (fun _ _ => Iff.rfl) φ hφ
    ⟨Set.univ, ⟨k₀, trivial⟩⟩).1 (h.force _ _ _)
  refine ⟨α, hα, fun 𝒞 h𝒞 ℰ hℰ hF => ⟨fun X hX => ?_, fun X hX => ?_⟩⟩
  · exact h' ⟨⟨𝒞, h𝒞⟩, ⟨ℰ, hℰ⟩, true, ⟨X, Finset.mem_powerset.1 h𝒞 hX⟩, hF, hX,
      fun h => Bool.noConfusion h⟩ (.inl fun _ _ => trivial)
  · exact h' ⟨⟨𝒞, h𝒞⟩, ⟨ℰ, hℰ⟩, false, ⟨X, Finset.mem_powerset.1 hℰ hX⟩, hF, hF.2 hX,
      fun _ => hX⟩ (.inl fun _ _ => trivial)

/-- **The `◯`-free part of the substitution-closed logic of circuits is `ML`.** -/
theorem schemValid_iff_finiteProblem {φ : PLLFormula} (hφ : isIPL φ) :
    SchemValid φ ↔ FiniteProblemValid φ :=
  ⟨finiteProblem_of_schemValid, schemValid_of_finiteProblem hφ⟩

/-- A formula is outside the substitution-closed part iff some instance is not
valid, and validity of an instance is decidable. -/
theorem not_schemValid_iff (φ : PLLFormula) :
    ¬ SchemValid φ ↔ ∃ σ, decide (UnboundedValid (subst σ φ)) = false := by
  simp only [SchemValid, not_forall, decide_eq_false_iff_not]

/-! ## 4. Axiom schemas -/

/-- Derivable in PLL from substitution instances of `𝒜`. -/
def Derives (𝒜 : Set PLLFormula) (φ : PLLFormula) : Prop :=
  ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, ∃ A ∈ 𝒜, ∃ σ, χ = subst σ A) ∧ Nonempty (LaxND Δ φ)

/-- Derivable in IPC from `◯`-free substitution instances of `𝒜`. -/
def DerivesIPC (𝒜 : Set PLLFormula) (φ : PLLFormula) : Prop :=
  ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, ∃ A ∈ 𝒜, ∃ σ : String → PLLFormula,
    (∀ a, isIPL (σ a)) ∧ χ = subst σ A) ∧ IPLND Δ φ

theorem erase_subst (σ : String → PLLFormula) (φ : PLLFormula) :
    erase (subst σ φ) = subst (fun a => erase (σ a)) (erase φ) := by
  induction φ with
  | prop a => rfl
  | falsePLL => rfl
  | somehow φ ih => exact ih
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | ifThen φ ψ ihφ ihψ =>
      simp only [subst, erase, ihφ, ihψ]

theorem subst_subst (σ τ : String → PLLFormula) (φ : PLLFormula) :
    subst τ (subst σ φ) = subst (fun a => subst τ (σ a)) φ := by
  induction φ with
  | prop a => rfl
  | falsePLL => rfl
  | somehow φ ih => simp only [subst, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | ifThen φ ψ ihφ ihψ => simp only [subst, ihφ, ihψ]

theorem subst_id (φ : PLLFormula) : subst .prop φ = φ := by
  induction φ with
  | prop a => rfl
  | falsePLL => rfl
  | somehow φ ih => simp only [subst, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | ifThen φ ψ ihφ ihψ => simp only [subst, ihφ, ihψ]

/-- An IPC derivation is a PLL derivation. -/
theorem ipl_to_lax {Γ : List PLLFormula} {φ : PLLFormula} (p : IPLND Γ φ) :
    Nonempty (LaxND Γ φ) := by
  induction p with
  | iden h => exact ⟨.iden h⟩
  | falsoElim φ _ ih => exact ih.elim fun p => ⟨.falsoElim φ p⟩
  | impIntro _ ih => exact ih.elim fun p => ⟨.impIntro p⟩
  | impElim _ _ ih₁ ih₂ => exact ih₁.elim fun p => ih₂.elim fun q => ⟨.impElim p q⟩
  | andIntro _ _ ih₁ ih₂ => exact ih₁.elim fun p => ih₂.elim fun q => ⟨.andIntro p q⟩
  | andElim1 _ ih => exact ih.elim fun p => ⟨.andElim1 p⟩
  | andElim2 _ ih => exact ih.elim fun p => ⟨.andElim2 p⟩
  | orIntro1 _ ih => exact ih.elim fun p => ⟨.orIntro1 p⟩
  | orIntro2 _ ih => exact ih.elim fun p => ⟨.orIntro2 p⟩
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      exact ih₀.elim fun p => ih₁.elim fun q => ih₂.elim fun r => ⟨.orElim p q r⟩

theorem finiteProblem_erase {φ : PLLFormula} (h : FiniteProblemValid φ) :
    FiniteProblemValid (erase φ) := fun F hF hN => by
  obtain ⟨g, _, H⟩ := uniform_erase φ F
  exact (h F hF hN).elim fun d hd => ⟨g d, fun X => (H X).1 d (hd X)⟩

theorem finiteProblem_subst {φ : PLLFormula} (h : FiniteProblemValid φ)
    (σ : String → PLLFormula) : FiniteProblemValid (subst σ φ) :=
  (finiteProblem_iff_schematic _).2 fun τ => by
    rw [subst_subst]; exact (finiteProblem_iff_schematic φ).1 h _

theorem finiteProblem_mp {Δ : List PLLFormula} {φ : PLLFormula} (p : LaxND Δ φ)
    (h : ∀ χ ∈ Δ, FiniteProblemValid χ) : FiniteProblemValid φ :=
  (finiteProblem_iff_kripke φ).2 fun n v hv D => soundness p (medvedevModel (Fin n) v hv) D
    fun χ hχ => (finiteProblem_iff_kripke χ).1 (h χ hχ) n v hv D

/-- **Erasing `◯` from axiom schemas for the substitution-closed logic of circuits
gives axiom schemas for `ML`.** -/
theorem erase_axiomatises {𝒜 : Set PLLFormula} (h : ∀ φ, SchemValid φ ↔ Derives 𝒜 φ)
    {φ : PLLFormula} (hφ : isIPL φ) :
    FiniteProblemValid φ ↔ DerivesIPC (erase '' 𝒜) φ := by
  constructor
  · intro hM
    obtain ⟨Δ, hΔ, ⟨p⟩⟩ := (h φ).1 (schemValid_of_finiteProblem hφ hM)
    refine ⟨Δ.map erase, fun χ hχ => ?_, ?_⟩
    · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.1 hχ
      obtain ⟨A, hA, σ, rfl⟩ := hΔ χ' hχ'
      exact ⟨erase A, ⟨A, hA, rfl⟩, _, fun a => isIPL_erase (σ a), erase_subst σ A⟩
    · exact erase_eq_self_of_isIPL φ hφ ▸ conservativity_prop p
  · rintro ⟨Δ, hΔ, p⟩
    have h𝒜 : ∀ A ∈ 𝒜, FiniteProblemValid A := fun A hA =>
      finiteProblem_of_schemValid ((h A).2 ⟨[A], fun χ hχ => ⟨A, hA, .prop, by
        rw [List.mem_singleton.1 hχ]
        exact (subst_id A).symm⟩, ⟨.iden (List.mem_singleton.2 rfl)⟩⟩)
    obtain ⟨q⟩ : Nonempty (LaxND Δ φ) := ipl_to_lax p
    refine finiteProblem_mp q fun χ hχ => ?_
    obtain ⟨_, ⟨A, hA, rfl⟩, σ, _, rfl⟩ := hΔ χ hχ
    exact finiteProblem_subst (finiteProblem_erase (h𝒜 A hA)) σ

/-- **No finite list of axiom schemas** gives the substitution-closed logic of
circuits over PLL, given the theorem of Maksimova, Skvortsov and Shehtman (1979)
that no finite list gives `ML` over IPC. -/
theorem schemValid_not_finitely_axiomatised
    (mss : ∀ 𝒜 : Set PLLFormula, 𝒜.Finite → (∀ A ∈ 𝒜, isIPL A) →
      ¬ ∀ φ, isIPL φ → (FiniteProblemValid φ ↔ DerivesIPC 𝒜 φ))
    (𝒜 : Set PLLFormula) (hfin : 𝒜.Finite) : ¬ ∀ φ, SchemValid φ ↔ Derives 𝒜 φ := fun h =>
  mss _ (hfin.image erase) (by rintro _ ⟨A, _, rfl⟩; exact isIPL_erase A)
    fun _ hφ => erase_axiomatises h hφ

/-! ## 5. The whole logic is not closed under substitution -/

/-- `(p ⊃ q ∨ r) ⊃ (p ⊃ q) ∨ (p ⊃ r)`. -/
def splitForm (A B C : PLLFormula) : PLLFormula :=
  .ifThen (.ifThen A (.or B C)) (.or (.ifThen A B) (.ifThen A C))

/-- `splitForm p q r` is valid in all circuits; its instance `p := q ∨ r` is not. -/
theorem not_substitution_closed :
    UnboundedValid (splitForm (.prop "p") (.prop "q") (.prop "r")) ∧
    ¬ SchemValid (splitForm (.prop "p") (.prop "q") (.prop "r")) := by
  refine ⟨cirD_sound (.ax (.split _ _ trivial)), fun h => ?_⟩
  have h := (finiteProblem_iff_kripke _).1 (finiteProblem_of_schemValid h) 2
    (fun a => if a = "p" then {D | D ⊆ {0} ∨ D ⊆ {1}} else if a = "q" then {D | D ⊆ {0}}
      else {D | D ⊆ {1}}) (by
      intro a D E hE hD
      by_cases hp : a = "p"
      · rw [if_pos hp] at hD ⊢; exact hD.imp hE.trans hE.trans
      · rw [if_neg hp] at hD ⊢
        by_cases hq : a = "q"
        · rw [if_pos hq] at hD ⊢; exact hE.trans hD
        · rw [if_neg hq] at hD ⊢; exact hE.trans hD) ⟨Set.univ, ⟨0, trivial⟩⟩
  rcases h ⟨Set.univ, ⟨0, trivial⟩⟩ (fun _ h => h) (fun E _ hE => hE) with h | h
  · have h' : ({1} : Set (Fin 2)) ⊆ {0} :=
      h ⟨{1}, ⟨1, rfl⟩⟩ (fun _ _ => trivial) (.inr fun _ h => h)
    exact absurd (h' rfl) (by decide)
  · have h' : ({0} : Set (Fin 2)) ⊆ {1} :=
      h ⟨{0}, ⟨0, rfl⟩⟩ (fun _ _ => trivial) (.inl fun _ h => h)
    exact absurd (h' rfl) (by decide)

/-- Substitution in a derivation. -/
theorem laxND_subst (σ : String → PLLFormula) {Γ : List PLLFormula} {φ : PLLFormula}
    (p : LaxND Γ φ) : Nonempty (LaxND (Γ.map (subst σ)) (subst σ φ)) := by
  induction p with
  | iden h => exact ⟨.iden (List.mem_map.2 ⟨_, h, rfl⟩)⟩
  | falsoElim φ _ ih => exact ih.elim fun p => ⟨.falsoElim _ p⟩
  | impIntro _ ih => exact ih.elim fun p => ⟨.impIntro p⟩
  | impElim _ _ ih₁ ih₂ => exact ih₁.elim fun p => ih₂.elim fun q => ⟨.impElim p q⟩
  | andIntro _ _ ih₁ ih₂ => exact ih₁.elim fun p => ih₂.elim fun q => ⟨.andIntro p q⟩
  | andElim1 _ ih => exact ih.elim fun p => ⟨.andElim1 p⟩
  | andElim2 _ ih => exact ih.elim fun p => ⟨.andElim2 p⟩
  | orIntro1 _ ih => exact ih.elim fun p => ⟨.orIntro1 p⟩
  | orIntro2 _ ih => exact ih.elim fun p => ⟨.orIntro2 p⟩
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      exact ih₀.elim fun p => ih₁.elim fun q => ih₂.elim fun r => ⟨.orElim p q r⟩
  | laxIntro _ ih => exact ih.elim fun p => ⟨.laxIntro p⟩
  | laxElim _ _ ih₁ ih₂ => exact ih₁.elim fun p => ih₂.elim fun q => ⟨.laxElim p q⟩

theorem orFree_subst {σ : String → PLLFormula} (hσ : ∀ a, Flat (σ a)) :
    ∀ {φ}, OrFree φ → OrFree (subst σ φ)
  | .prop a, _ => (hσ a).1
  | .falsePLL, _ => trivial
  | .and _ _, h => ⟨orFree_subst hσ h.1, orFree_subst hσ h.2⟩
  | .or _ _, h => h.elim
  | .ifThen _ _, h => ⟨orFree_subst hσ h.1, orFree_subst hσ h.2⟩
  | .somehow φ, h => orFree_subst (φ := φ) hσ h

theorem flat_subst {σ : String → PLLFormula} (hσ : ∀ a, Flat (σ a)) :
    ∀ {φ}, Flat φ → Flat (subst σ φ)
  | .prop a, _ => hσ a
  | .falsePLL, _ => ⟨trivial, trivial⟩
  | .and _ _, h =>
      have h₁ := flat_subst hσ ⟨h.1.1, h.2.1⟩; have h₂ := flat_subst hσ ⟨h.1.2, h.2.2⟩
      ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
  | .or _ _, h => h.1.elim
  | .ifThen _ _, h =>
      have h₁ := flat_subst hσ ⟨h.1.1, h.2.1⟩; have h₂ := flat_subst hσ ⟨h.1.2, h.2.2⟩
      ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
  | .somehow _, h => h.2.elim

theorem cax_subst {σ : String → PLLFormula} (hσ : ∀ a, Flat (σ a)) {φ : PLLFormula} :
    CAx φ → CAx (subst σ φ)
  | .noFail => .noFail
  | .orDist _ _ => .orDist _ _
  | .split _ _ hA => .split _ _ (orFree_subst hσ hA)
  | .linear hα hβ hD => .linear (flat_subst hσ hα) (flat_subst hσ hβ) (orFree_subst hσ hD)
  | .delay hα hβ hD => .delay (flat_subst hσ hα) (flat_subst hσ hβ) (orFree_subst hσ hD)
  | .wait hA hC hD => .wait (orFree_subst hσ hA) (orFree_subst hσ hC) (orFree_subst hσ hD)
  | .bounded hα hC => .bounded (flat_subst hσ hα) (orFree_subst hσ hC)

/-- **Closure under flat substitution.**  Formulas without `∨` and `◯` may be put
for the atoms. -/
theorem unboundedValid_subst {σ : String → PLLFormula} (hσ : ∀ a, Flat (σ a))
    {φ : PLLFormula} (h : UnboundedValid φ) : UnboundedValid (subst σ φ) := by
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := (cirD_iff φ).2 h
  refine cirD_sound ⟨Δ.map (subst σ), fun χ hχ => ?_, laxND_subst σ p⟩
  obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 hχ
  exact .inr (cax_subst hσ ((hΔ ξ hξ).resolve_left id))

/-- `◯` may not: `(std p ⊃ q) ⊃ q` is valid, its instance `q := std p` is not. -/
theorem not_somehow_substitution :
    UnboundedValid (.ifThen (.ifThen (std (.prop "p")) (.prop "q")) (.prop "q")) ∧
    ¬ UnboundedValid (.ifThen (.ifThen (std (.prop "p")) (std (.prop "p"))) (std (.prop "p"))) := by
  refine ⟨cirD_sound (.ax (.bounded ⟨trivial, trivial⟩ trivial)), fun h => ?_⟩
  have h := cirD_sound (((cirD_iff _).2 h).mp (.ded .self))
  -- a frame that waits before `p`
  have hF : IsFrame {∅, {"p"}} {∅} := by decide
  exact absurd (trueIn_of_force (A := std (.prop "p")) ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
    ((unboundedValid_iff _).1 h _ pos Set.univ _) hF) (by decide)

/-- `¬◯⊥` and `◯(φ ∨ ψ) ⊃ ◯φ ∨ ◯ψ` hold with no side condition. -/
theorem schemValid_noFail : SchemValid (notPLL (.somehow .falsePLL)) :=
  fun _ => cirD_sound (.ax .noFail)

theorem schemValid_orDist (φ ψ : PLLFormula) :
    SchemValid (.ifThen (.somehow (.or φ ψ)) (.or (.somehow φ) (.somehow ψ))) :=
  fun _ => cirD_sound (.ax (.orDist _ _))

end PLLND.Circuits

#axioms_within PLLND.Circuits.team_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.schemValid_iff_finiteProblem [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.not_schemValid_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.erase_axiomatises [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.schemValid_not_finitely_axiomatised [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.not_substitution_closed [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.schemValid_noFail [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.schemValid_orDist [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.unboundedValid_subst [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.not_somehow_substitution [propext, Classical.choice, Quot.sound]
