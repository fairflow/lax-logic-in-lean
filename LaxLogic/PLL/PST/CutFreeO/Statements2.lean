import LaxLogic.PLL.PST.CutFreeO.Statements
import LaxLogic.PLL.Semantics.CircuitFrames
import ProofTools.Audit.FileBound

/-!
# A cut-free calculus for St, second attempt at completeness: the statements

2026-12-19.  Stage 5, task 3 of the campaign `LaxLogic/PLL/PST/campaign/`
(brief `brief-5-3.md`).  Nothing here is proved.  The design and its history
are in `campaign/cutfreeo-notes.md`, sections of 2026-12-19 from 03:32 on.

## The calculus as fixed: `H` of task 2, unchanged

The brief proposes to generalise *Delay* to pairs of `∨`-free formulas that
need not be flat.  This file does not adopt the change: the calculus is the
calculus `H` of `CutFreeO/Statements.lean` (rules, comparison set `compSet`,
bound set `boundSet`, closure `clO`), with no rule added or changed.

    ax       p ∈ Γ                                    ⟹  Γ ⇒ p      (p an atom)
    ⊥L       ⊥ ∈ Γ                                    ⟹  Γ ⇒ C
    ∧L, ∧R, ∨L, ∨R, ↠R, ↠L                            as G3ip, left rules keep
                                                         their principal formula
    ◯R       Γ ⇒ A                                    ⟹  Γ ⇒ ◯A
    ◯L       ◯A ∈ Γ,   A, Γ ⇒ ◯B                      ⟹  Γ ⇒ ◯B
    ◯∨R      D has a ∨,  α ∈ dnf D,  Γ ⇒ ◯α           ⟹  Γ ⇒ ◯D
    Split    γ ∈ Γ, γ has a ∨,
             α, Γ ⇒ C  for every α ∈ dnf γ            ⟹  Γ ⇒ C
    Lin      α, β ∈ K flat,  C OrFree,
             α ↠ β, Γ ⇒ C,   β ↠ α, Γ ⇒ C            ⟹  Γ ⇒ C
    Delay    α, β ∈ K flat,  C OrFree,
             ◯α ↠ ◯β, Γ ⇒ C,
             (◯α ↠ ◯β) ↠ ◯α, Γ ⇒ C                    ⟹  Γ ⇒ C
    Bounded  C' ∈ K' OrFree,  α flat,
             std C', Γ ⇒ α                            ⟹  Γ ⇒ α
    NoFail   Γ ⇒ ◯⊥                                   ⟹  Γ ⇒ C

Why no change: the completeness argument planned for the leaves `F ⇒ ◯D`
(`F`, `D` `∨`-free) does not go through PLL, as task 2's `ClaimW2` did, but
builds a frame countermodel directly from the sequents that `H` does not
derive (saturated sequents: contexts maximal in the closure for not deriving
their goal).  Its points are the atom sets of the saturated sequents above a
root; at the waiting points the truth lemma is proved for every formula, by
induction, from one fact: a waiting saturated sequent can be moved up to any
higher waiting level of the chain.  That fact uses *Delay* only on a pair of
an atom and an atom or `⊥` (`ρ` the atom that starts the higher level, `β`
the atom that starts the level after it), as `exists_waiting` of
`CircuitFrames.lean` does.  The order of every formula at the waiting points
comes from the atoms, which *Lin* orders.  So flat *Delay* is enough, and
`H` keeps the results of task 2: D1, D4, D5 (`d1`, `d4`, `Decide.d5`).

## The goals, for the calculus as fixed

    D1₂ … D5₂    the goals D1 … D5 of `CutFreeO/Statements.lean`, for `H₂ := H`

## The statements for the leaves

* `LeafCounter`: a leaf `F ⇒ ◯D` (`F`, `D` `∨`-free, in `cl₀` of the end
  sequent) that `H` does not derive with the sets of the end sequent has a
  frame countermodel, at a waiting point.
* `LeafO`: such a leaf derivable in St is derivable in `H`.  It gives the
  obligation `OLeaf` of `CutFreeO/Complete.lean`, hence D2 and D3 by
  `d2_of_oleaf`, `d3_of_oleaf`.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (cl₀)

/-! ## 1. The calculus as fixed -/

/-- **The calculus of task 3**: `H` of task 2, unchanged. -/
abbrev H₂ (Γ : List PLLFormula) (C : PLLFormula) : Prop := H Γ C

/-! ## 2. The goals -/

/-- **D1₂, soundness.** -/
def D1₂ : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula), H₂ Γ C → StD {x | x ∈ Γ} C

/-- **D2₂, completeness.** -/
def D2₂ : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula), StD {x | x ∈ Γ} C → H₂ Γ C

/-- **D3₂, cut is admissible.** -/
def D3₂ : Prop := ∀ (Γ : List PLLFormula) (A C : PLLFormula), H₂ Γ A → H₂ (A :: Γ) C → H₂ Γ C

/-- **D4₂, analyticity**: every formula of every derivation of `Γ ⇒ C` is in
`clO Γ C`. -/
def D4₂ : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula)
  (d : Der (compSet Γ C) (boundSet Γ C) Γ C), d.Within (· ∈ clO Γ C)

/-- **D5₂, a decision procedure** for `H₂` (choice-free by its pin). -/
def D5₂ : Prop := ∃ dec : List PLLFormula → PLLFormula → Bool,
  ∀ (Γ : List PLLFormula) (C : PLLFormula), dec Γ C = true ↔ H₂ Γ C

/-! ## 3. The leaves `F ⇒ ◯D` -/

/-- **The countermodel of an underivable leaf**: a frame and a waiting point
where every member of `F` is true and `◯D` is not. -/
def LeafCounter : Prop :=
  ∀ (Γ : List PLLFormula) (C D : PLLFormula) (F : List PLLFormula),
    (∀ f ∈ F, OrFree f ∧ f ∈ cl₀ Γ C) → OrFree D → PLLFormula.somehow D ∈ cl₀ Γ C →
    IsEmpty (Der (compSet Γ C) (boundSet Γ C) F (.somehow D)) →
    ∃ 𝒞 ℰ : Finset (Finset String), IsFrame 𝒞 ℰ ∧
      ∃ X ∈ ℰ, (∀ f ∈ F, Tr 𝒞 ℰ f false X) ∧ ¬ Tr 𝒞 ℰ (.somehow D) false X

/-- **Completeness at the leaves `F ⇒ ◯D`.** -/
def LeafO : Prop :=
  ∀ (Γ : List PLLFormula) (C D : PLLFormula) (F : List PLLFormula),
    (∀ f ∈ F, OrFree f ∧ f ∈ cl₀ Γ C) → OrFree D → PLLFormula.somehow D ∈ cl₀ Γ C →
    StD {x | x ∈ F} (.somehow D) →
    Nonempty (Der (compSet Γ C) (boundSet Γ C) F (.somehow D))

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Quot.sound]
