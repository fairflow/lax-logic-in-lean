import LaxLogic.PLL.PST.StatementsStandard
import LaxLogic.PLL.PST.Results.Exclusion

/-!
# PST: the standard part of the `◯`-free fragment is Medvedev's logic

2026-12-18.  The goal `MendlerStandard` of
`LaxLogic/PLL/PST/StatementsStandard.lean`: Mendler's Theorem 4.10 (Logic J.
IGPL 8(6), 2000, §4.3), `S(PST-I) = MV`.

    ManySignals lit  ⟹  ◯-free φ  ⟹  (StandardFor lit φ  ⟺  FiniteProblemValid φ)

Notation: `⊨ φ` is `UnboundedValid φ` (valid in all circuits), `⊨_lit φ` is
`ValidFor lit φ`, `φ[σ]` is `subst σ φ`, and `ψ[ρ]`, for `ρ : String → String`,
is `ψ` with each atom `q` renamed `ρ q`.

Throughout, `ρ` is a map such that `lit` reads the constants `ρ q` as
statements about pairwise different signals: `q ↦ (lit (ρ q)).1` is injective.
This is the first half of `ManySignals lit`.  The second half, that the
constants `ρ q` have the value 1, is not used.

* `mendlerStandard`: the goal.
* `standardFor_iff_finiteProblem`: the same from the first half of
  `ManySignals lit`.  It is the composition of the next two.
* `standardFor_iff`: the standard part does not depend on the reading,

      StandardFor lit φ  ⟺  ∀ σ ◯-free, ⊨ φ[σ].

* `instances_iff_finiteProblem`: the `◯`-free instances are enough in
  `schemValid_iff_finiteProblem`,

      ◯-free φ  ⟹  ((∀ σ ◯-free, ⊨ φ[σ])  ⟺  FiniteProblemValid φ).

* `validFor_rename_iff`: `⊨_lit ψ[ρ]  ⟺  ⊨ ψ`.
* `standardFor_of_finiteProblem`, `finiteProblem_of_standardFor`: the two
  directions of the goal, each with the hypothesis it uses.  Right to left
  holds for every reading; left to right for every formula, with `◯` or
  without (`FiniteProblemValid` reads `◯` as the identity).
* `manySignals_pos`: the reading `pos`, each atom a signal of its own, has
  infinitely many signals, so the hypothesis of the goal can be met.

`validFor_rename_iff`, left to right, in two steps.

1. `validFor_iff_unboundedValid`: for `χ` whose atoms are constants `ρ q`,
   `⊨_lit χ → ⊨ χ`.  By the reduction of `Exclusion.lean`, `⊨_lit χ` gives
   `⊨ bigAnd (hyps lit (atoms χ)) ↠ χ`.  The constants `ρ q` are about
   different signals, so on them the reading contributes no exclusion, and of
   the hypotheses `p ↠ q` only `p ↠ p`.
2. `unboundedValid_rename`: `ρ` is injective, so `ψ[ρ][ρ⁻¹] = ψ` for a left
   inverse `ρ⁻¹`, and validity in all circuits is closed under substitution
   of flat formulas (`unboundedValid_subst`).  So `⊨ ψ[ρ] ⟺ ⊨ ψ`.

`standardFor_iff`, left to right: for `σ` `◯`-free, `φ[σ][ρ]` is the instance
of `φ` by the `◯`-free formulas `(σ a)[ρ]`; so `⊨_lit φ[σ][ρ]`, and `⊨ φ[σ]`.

`instances_iff_finiteProblem`, left to right (`finiteProblem_of_instances`):
the proof of `finiteProblem_iff_schematic`, right to left, uses its
hypothesis only at the substitutions `a ↦ disj (atomName a) (k a)`, for
`k : String → Nat`, which are `◯`-free (`finiteProblem_of_disj`); and what is
valid in all circuits is in the singleton logic
(`singleton_of_unboundedValid`, the chain of `finiteProblem_of_schemValid`).
Right to left is `schemValid_of_finiteProblem`.

The transfer `⊨_lit ψ[ρ] → ⊨_pos ψ` of the brief (`campaign/brief-2-2.md`) is
`validFor_rename_iff`.  It is proved here through validity in all circuits,
by 1 and 2: no execution is built, and no map between the solutions of `ψ[ρ]`
and of `ψ` is needed.
-/

open PLLFormula

namespace PLLND.PST.Standard
open PLLND.Circuits

/-! ## 1. Renaming the atoms -/

theorem isIPL_subst {σ : String → PLLFormula} (hσ : ∀ a, isIPL (σ a)) :
    ∀ {φ : PLLFormula}, isIPL φ → isIPL (subst σ φ)
  | .prop a, _ => hσ a
  | .falsePLL, _ => trivial
  | .and _ _, h => ⟨isIPL_subst hσ h.1, isIPL_subst hσ h.2⟩
  | .or _ _, h => ⟨isIPL_subst hσ h.1, isIPL_subst hσ h.2⟩
  | .ifThen _ _, h => ⟨isIPL_subst hσ h.1, isIPL_subst hσ h.2⟩
  | .somehow _, h => h.elim

/-- The atoms of `ψ[ρ]` are among the `ρ q`. -/
theorem atoms_rename (ρ : String → String) (ψ : PLLFormula) :
    ∀ p ∈ atoms (subst (fun q => .prop (ρ q)) ψ), ∃ q, p = ρ q := by
  intro p hp
  obtain ⟨a, _, hp⟩ := atoms_subst _ ψ p hp
  exact ⟨a, List.mem_singleton.1 hp⟩

/-- `ψ[ρ][ρ⁻¹] = ψ`, for `ρ` injective and `ρ⁻¹ := Function.invFun ρ`. -/
theorem subst_rename_back {ρ : String → String} (hρ : Function.Injective ρ)
    (ψ : PLLFormula) :
    subst (fun q => .prop (Function.invFun ρ q)) (subst (fun q => .prop (ρ q)) ψ) = ψ := by
  induction ψ with
  | prop a => exact congrArg PLLFormula.prop (Function.leftInverse_invFun hρ a)
  | falsePLL => rfl
  | somehow φ ih => simp only [subst, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | ifThen φ ψ ihφ ihψ => simp only [subst, ihφ, ihψ]

/-- Validity in all circuits does not depend on the names of the atoms:

    ρ injective  ⟹  (⊨ ψ[ρ]  ⟺  ⊨ ψ)

Both directions are closure under substitution of flat formulas. -/
theorem unboundedValid_rename {ρ : String → String} (hρ : Function.Injective ρ)
    (ψ : PLLFormula) :
    UnboundedValid (subst (fun q => .prop (ρ q)) ψ) ↔ UnboundedValid ψ := by
  constructor
  · intro h
    have h' := unboundedValid_subst (σ := fun q => .prop (Function.invFun ρ q))
      (fun _ => ⟨trivial, trivial⟩) h
    rwa [subst_rename_back hρ] at h'
  · exact fun h => unboundedValid_subst (σ := fun q => .prop (ρ q))
      (fun _ => ⟨trivial, trivial⟩) h

/-! ## 2. Constants about pairwise different signals -/

/-- On constants that the reading takes to pairwise different signals,
validity under the reading is validity in all circuits:

    (∀ p ∈ atoms χ, ∃ q, p = ρ q)  ⟹  (⊨_lit χ  ⟺  ⊨ χ)

Left to right: the hypotheses of the reading on such atoms are the formulas
`p ↠ p`. -/
theorem validFor_iff_unboundedValid {S : Type} {lit : Reading S} {ρ : String → String}
    (hinj : Function.Injective fun q => (lit (ρ q)).1)
    {χ : PLLFormula} (hat : ∀ p ∈ atoms χ, ∃ q, p = ρ q) :
    ValidFor lit χ ↔ UnboundedValid χ := by
  classical
  refine ⟨fun h => ?_, fun h => h S lit⟩
  have h₁ := Exclusion.unboundedValid_of_validFor lit h
  refine (cirD_iff χ).1 (((cirD_iff _).2 h₁).mp (Exclusion.cirD_bigAnd _ fun ξ hξ => ?_))
  obtain ⟨p, hp, hξ⟩ := List.mem_flatMap.1 hξ
  obtain ⟨q, hq, hξ⟩ := List.mem_flatMap.1 hξ
  obtain ⟨a, rfl⟩ := hat p hp
  obtain ⟨b, rfl⟩ := hat q hq
  rcases List.mem_append.1 hξ with hξ | hξ
  · -- no exclusion: one signal, so one constant
    by_cases hc : (lit (ρ a)).1 = (lit (ρ b)).1 ∧ (lit (ρ a)).2 ≠ (lit (ρ b)).2
    · obtain rfl : a = b := hinj hc.1
      exact (hc.2 rfl).elim
    · rw [if_neg hc] at hξ
      exact (List.not_mem_nil hξ).elim
  · -- read alike: one constant, and `p ↠ p` is derivable
    by_cases hc : lit (ρ a) = lit (ρ b)
    · rw [if_pos hc] at hξ
      obtain rfl : a = b := hinj (congrArg Prod.fst hc)
      rw [List.mem_singleton.1 hξ]
      exact CirD.ded CirD.self
    · rw [if_neg hc] at hξ
      exact (List.not_mem_nil hξ).elim

/-- Under a reading that takes the constants `ρ q` to pairwise different
signals, the formulas in these constants that are valid under the reading are
the formulas valid in all circuits, renamed:

    ⊨_lit ψ[ρ]  ⟺  ⊨ ψ
-/
theorem validFor_rename_iff {S : Type} {lit : Reading S} {ρ : String → String}
    (hinj : Function.Injective fun q => (lit (ρ q)).1) (ψ : PLLFormula) :
    ValidFor lit (subst (fun q => .prop (ρ q)) ψ) ↔ UnboundedValid ψ :=
  (validFor_iff_unboundedValid hinj (atoms_rename ρ ψ)).trans
    (unboundedValid_rename (fun _ _ hab => hinj (congrArg (fun p => (lit p).1) hab)) ψ)

/-! ## 3. The standard part does not depend on the reading -/

/-- Under a reading with constants about infinitely many signals, the standard
part is the set of the formulas all of whose `◯`-free instances are valid in
all circuits:

    StandardFor lit φ  ⟺  ∀ σ ◯-free, ⊨ φ[σ]
-/
theorem standardFor_iff {S : Type} {lit : Reading S} {ρ : String → String}
    (hinj : Function.Injective fun q => (lit (ρ q)).1) (φ : PLLFormula) :
    StandardFor lit φ ↔
      ∀ σ : String → PLLFormula, (∀ a, isIPL (σ a)) → UnboundedValid (subst σ φ) := by
  refine ⟨fun h σ hσ => ?_, fun h σ hσ => h σ hσ S lit⟩
  -- `φ[σ][ρ]` is the instance of `φ` by the `◯`-free formulas `(σ a)[ρ]`
  have h₁ : ValidFor lit (subst (fun q => .prop (ρ q)) (subst σ φ)) := by
    rw [subst_subst]
    exact h (fun a => subst (fun q => .prop (ρ q)) (σ a)) fun a =>
      isIPL_subst (σ := fun q => .prop (ρ q)) (fun _ => trivial) (hσ a)
  exact (validFor_rename_iff hinj _).1 h₁

/-! ## 4. `ML` from the `◯`-free instances -/

/-- `ML` from the singleton logic of the instances by disjunctions of atoms:

    (∀ k, SingletonValid (φ[a ↦ disj (atomName a) (k a)])) → FiniteProblemValid φ

The proof of `finiteProblem_iff_schematic`, right to left: it uses its
hypothesis at these substitutions only. -/
theorem finiteProblem_of_disj (φ : PLLFormula)
    (h : ∀ k : String → Nat, SingletonValid (subst (fun a => disj (atomName a) (k a)) φ)) :
    FiniteProblemValid φ := by
  classical
  intro F hF hN
  have enum : ∀ a, ∃ (k : Nat) (t : Nat → F a), ∀ x, ∃ i ≤ k, t i = x := by
    intro a
    obtain ⟨n, ⟨e⟩⟩ := (hF a).exists_equiv_fin
    obtain ⟨x₀⟩ := hN a
    refine ⟨n, fun i => if h : i < n then e.symm ⟨i, h⟩ else x₀, fun x =>
      ⟨(e x).1, Nat.le_of_lt (e x).2, ?_⟩⟩
    simp
  choose k t ht using enum
  choose g s H using fun a => disj_maps (atomName a) (t a) (k a)
  choose ix hix using ht
  obtain ⟨e, he⟩ := h k
  refine ⟨bwd g (fun a x => s a (ix a x)) φ e, fun X => ?_⟩
  let Y : String → Set Unit := fun q => {_u | ∃ a i, q = atomName a i ∧ t a i ∈ X a}
  have hY : ∀ a i, () ∈ Y (atomName a i) ↔ t a i ∈ X a := by
    intro a i
    constructor
    · rintro ⟨b, j, hq, hX⟩
      obtain ⟨rfl, rfl⟩ := atomName_inj hq
      exact hX
    · exact fun hX => ⟨a, i, rfl, hX⟩
  refine (transfer g _ (X := X) (Y := Y) (fun a => (H a Y (X a) (hY a)).1)
    (fun a x hx => (H a Y (X a) (hY a)).2 _ (hix a x).1 ?_) φ).2 e (he Y)
  rw [(hix a x).2]; exact hx

theorem isIPL_disj (p : Nat → String) (k : Nat) : isIPL (disj p k) := by
  induction k with
  | zero => exact trivial
  | succ k ih => exact ⟨ih, trivial⟩

/-- What is valid in all circuits is in the singleton logic: the chain of
`finiteProblem_of_schemValid`. -/
theorem singleton_of_unboundedValid {ψ : PLLFormula} (h : UnboundedValid ψ) :
    SingletonValid ψ :=
  (singleton_erase ψ).1 ((constantCircuits_iff_singleton_pos ψ).1 fun C _ =>
    (unboundedValid_iff ψ).1 h _ pos C)

/-- A formula all of whose `◯`-free instances are valid in all circuits is in
`ML`:

    (∀ σ ◯-free, ⊨ φ[σ]) → FiniteProblemValid φ

`finiteProblem_of_schemValid`, with the instances narrowed to the `◯`-free
ones. -/
theorem finiteProblem_of_instances {φ : PLLFormula}
    (h : ∀ σ : String → PLLFormula, (∀ a, isIPL (σ a)) → UnboundedValid (subst σ φ)) :
    FiniteProblemValid φ :=
  finiteProblem_of_disj φ fun k => singleton_of_unboundedValid
    (h (fun a => disj (atomName a) (k a)) fun a => isIPL_disj (atomName a) (k a))

/-- The `◯`-free instances are enough in `schemValid_iff_finiteProblem`:

    ◯-free φ  ⟹  ((∀ σ ◯-free, ⊨ φ[σ])  ⟺  FiniteProblemValid φ)
-/
theorem instances_iff_finiteProblem {φ : PLLFormula} (hφ : isIPL φ) :
    (∀ σ : String → PLLFormula, (∀ a, isIPL (σ a)) → UnboundedValid (subst σ φ)) ↔
      FiniteProblemValid φ :=
  ⟨finiteProblem_of_instances, fun h σ _ => schemValid_of_finiteProblem hφ h σ⟩

/-! ## 5. The goal -/

/-- Right to left, under any reading: every instance of a `◯`-free formula of
`ML` is valid. -/
theorem standardFor_of_finiteProblem {S : Type} (lit : Reading S) {φ : PLLFormula}
    (hφ : isIPL φ) (h : FiniteProblemValid φ) : StandardFor lit φ :=
  fun σ _ => schemValid_of_finiteProblem hφ h σ S lit

/-- Left to right, for any formula: under a reading with constants about
infinitely many signals, a formula all of whose `◯`-free instances are valid
is in `ML`. -/
theorem finiteProblem_of_standardFor {S : Type} {lit : Reading S} {ρ : String → String}
    (hinj : Function.Injective fun q => (lit (ρ q)).1) {φ : PLLFormula}
    (h : StandardFor lit φ) : FiniteProblemValid φ :=
  finiteProblem_of_instances ((standardFor_iff hinj φ).1 h)

/-- The goal from the first half of `ManySignals lit`: the constants `ρ q` are
about pairwise different signals, whatever their values.

    ◯-free φ  ⟹  (StandardFor lit φ  ⟺  FiniteProblemValid φ)
-/
theorem standardFor_iff_finiteProblem {S : Type} {lit : Reading S} {ρ : String → String}
    (hinj : Function.Injective fun q => (lit (ρ q)).1) {φ : PLLFormula} (hφ : isIPL φ) :
    StandardFor lit φ ↔ FiniteProblemValid φ :=
  (standardFor_iff hinj φ).trans (instances_iff_finiteProblem hφ)

/-- **Mendler's Theorem 4.10**, `S(PST-I) = MV`: under a reading with
infinitely many signals, the standard part of the `◯`-free fragment is
Medvedev's logic of finite problems.

    ManySignals lit  ⟹  ◯-free φ  ⟹  (StandardFor lit φ  ⟺  FiniteProblemValid φ)
-/
theorem mendlerStandard : MendlerStandard := by
  rintro S lit ⟨ρ, hinj, -⟩ φ hφ
  exact standardFor_iff_finiteProblem hinj hφ

/-- The hypothesis can be met: the reading `pos`, each atom a signal of its
own with the value 1, has infinitely many signals. -/
theorem manySignals_pos : ManySignals pos := ⟨id, fun _ _ h => h, fun _ => rfl⟩

end PLLND.PST.Standard

#axioms_within PLLND.PST.Standard.validFor_rename_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Standard.standardFor_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Standard.instances_iff_finiteProblem [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Standard.standardFor_iff_finiteProblem [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Standard.manySignals_pos []
#axioms_within PLLND.PST.Standard.mendlerStandard [propext, Classical.choice, Quot.sound]
