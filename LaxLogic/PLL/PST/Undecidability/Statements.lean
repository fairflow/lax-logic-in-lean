import LaxLogic.PLL.Semantics.Circuits
import ProofTools.Audit.FileBound

/-!
# PST, stage 5, task 10: the canonical-formula criterion for ML (statements)

Statements only: nothing here is proved.  The proofs go in
`LaxLogic/PLL/PST/Undecidability/`.  Prompted by the reviewer's word of
2026-12-19 (recorded in `campaign/decisions.md`): obtain the undecidability of
Medvedev's logic ML on top of our own formalisation of ML, through an
intermediate correspondence theorem, using the Lean of Almeida and Knudstorp
(arXiv 2609.13359).

Their Lean proves, for the poset `P_W` and closed domain `D_W` of a tile set
`W`, that `W` tiles a torus iff `E(P_W, D_W)`: some finite Medvedev frame
carries an onto, cofinal partial Esakia morphism to `P_W` satisfying the
closed domain condition.  It does not define formulas or ML: the link
"`α(P, D) ∉ ML` iff `E(P, D)`" (their Theorem 2.16, from Bezhanishvili and
Bezhanishvili's criterion, their Theorem 2.12, and a normalisation, their
Lemma 4.1 and Corollary 4.2) is a hypothesis there.  This file states that
link for OUR `KripkeValid` (`finiteProblem_iff_kripke` makes it ML), with
`α(P, D)` a formula of our syntax.

## The canonical formula (Almeida–Knudstorp, Definition 2.7)

For a finite partial order `P` with least element `r` (a finite rooted poset;
its upset algebra `Up(P)` is subdirectly irreducible with opremum
`P ∖ {r}`), and a relation `D` on sets of points of `P`, there is one atom
`p_a` for each upset `a` of `P`, and

    Δ(P, D) = ¬p_∅ ∧ p_P ∧ ⋀_{a,b} (p_{a∩b} ↔ p_a ∧ p_b) ∧ (p_{a⇒b} ↔ (p_a ↠ p_b))
                          ∧ ⋀_{D a b} (p_{a∪b} ↔ p_a ∨ p_b)
    α(P, r, D) = Δ(P, D) ↠ p_{P∖{r}}

with `a, b` ranging over the upsets of `P` and `a ⇒ b` the Heyting
implication of `Up(P)`.  (`p_∅ ↔ ⊥` is written `¬p_∅` and `p_P ↔ ⊤` is written
`p_P`: the other halves are theorems of IPC.)  The formula is a
noncomputable definition: the upsets are enumerated through
`Finite.equivFin`.  Computability of the reduction is not mechanised.

## The cover condition (Definitions 2.10, 2.11, and `EPD` of their Lean)

The Medvedev frame on a finite nonempty set `V` has the worlds
`World V = {D : Set V // D.Nonempty}`; `D ≤ E` in the frame means `E ⊆ D`
(as in `medvedevModel`).  A partial map is a total map into `Option P`.

## The goal

* **U1** `CanonCriterion`.  For every finite partial order `P` with least
  element `r`, and every `D` relating only upsets:

      ¬ KripkeValid (α(P, r, D))  ↔  Cover P D

  (Their Theorem 2.16, with `Cover` their `E(P, D)`.  The proof planned
  avoids their closed upset `S` and their Lemma 4.1: a countermodel at a
  world `E` is cut down to the Medvedev frame on the points of `E`.)
-/

open PLLFormula PLLND.Circuits

namespace PLLND.PST.Undec

/-! ## Medvedev frames and partial maps -/

/-- A world of the Medvedev frame on `V`: a nonempty subset of `V`.  `D ≤ E`
in the frame means `E.1 ⊆ D.1`. -/
abbrev World (V : Type) := {D : Set V // D.Nonempty}

variable {V : Type} {P : Type} [PartialOrder P]

/-- `f[↑D]`: the values of `f` at the worlds above `D` (the subsets of `D`). -/
def coneImg (f : World V → Option P) (D : World V) : Set P :=
  {q | ∃ E : World V, E.1 ⊆ D.1 ∧ f E = some q}

/-- A partial Esakia morphism between finite posets (Definition 2.10; their
`IsPEM`): order-preserving on the domain, the back condition, and the
domain is the set of worlds whose cone image is principal. -/
structure IsPEM (f : World V → Option P) : Prop where
  pe1 : ∀ {D E : World V} {p q : P}, E.1 ⊆ D.1 → f D = some p → f E = some q → p ≤ q
  pe2 : ∀ {D : World V} {p : P} (q : P), f D = some p → p ≤ q →
    ∃ E : World V, E.1 ⊆ D.1 ∧ f E = some q
  pe3 : ∀ {D : World V}, (∃ p, f D = some p) ↔ ∃ q, coneImg f D = Set.Ici q

/-- Every world sees a world in the domain. -/
def Cofinal (f : World V → Option P) : Prop :=
  ∀ D : World V, ∃ E : World V, E.1 ⊆ D.1 ∧ ∃ p, f E = some p

/-- Every point of `P` is a value. -/
def POnto (f : World V → Option P) : Prop := ∀ q : P, ∃ D : World V, f D = some q

/-- The minimal points of a set. -/
def minSet (A : Set P) : Set P := {q | q ∈ A ∧ ∀ q' ∈ A, q' ≤ q → q' = q}

/-- `𝒟_{U,W}`: the antichains inside `U ∪ W` that meet `U ∖ W` and `W ∖ U`. -/
def DUV (U W C : Set P) : Prop :=
  IsAntichain (· ≤ ·) C ∧ C ⊆ U ∪ W ∧ (C ∩ (U \ W)).Nonempty ∧ (C ∩ (W \ U)).Nonempty

/-- `𝒟_D`, the union of the `𝒟_{U,W}` for the pairs of `D`. -/
def DD (D : Set P → Set P → Prop) (C : Set P) : Prop := ∃ U W, D U W ∧ DUV U W C

/-- The closed domain condition (Definition 2.11; their `ZCDC`). -/
def ZCDC (f : World V → Option P) (D : Set P → Set P → Prop) : Prop :=
  ∀ E : World V, ¬ (∃ p, f E = some p) → ¬ DD D (minSet (coneImg f E))

omit [PartialOrder P] in
variable (P) in
/-- `E(P, D)`, the Medvedev cover (Definition 2.15; their `EPD`): some finite
Medvedev frame carries an onto cofinal partial Esakia morphism to `P` with the
closed domain condition for `D`. -/
def Cover (P : Type) [PartialOrder P] (D : Set P → Set P → Prop) : Prop :=
  ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (f : World V → Option P),
    IsPEM f ∧ POnto f ∧ Cofinal f ∧ ZCDC f D

/-! ## The canonical formula -/

/-- `A ↔ B`. -/
abbrev iff' (A B : PLLFormula) : PLLFormula := (A.ifThen B).and (B.ifThen A)

/-- `⋀ l`, with `⊤` for the empty list. -/
def conjAll : List PLLFormula → PLLFormula
  | [] => truePLL
  | φ :: l => .and φ (conjAll l)

/-- An index for each set of points (`Set P` is finite when `P` is). -/
noncomputable def setIdx [Finite P] (a : Set P) : ℕ := (Finite.equivFin (Set P) a : ℕ)

/-- The atom `p_a`. -/
noncomputable def pa [Finite P] (a : Set P) : PLLFormula := .prop (atomName "u" (setIdx a))

/-- Every upset of `P`, in some order. -/
noncomputable def upsets (P : Type) [PartialOrder P] [Finite P] : List (Set P) :=
  ((List.finRange (Nat.card (Set P))).map (Finite.equivFin (Set P)).symm).filter
    fun a => @decide (IsUpperSet a) (Classical.dec _)

/-- The Heyting implication of `Up(P)`. -/
def himp (a b : Set P) : Set P := {q | ∀ q', q ≤ q' → q' ∈ a → q' ∈ b}

/-- The clauses of `Δ(P, D)` for one pair of upsets. -/
noncomputable def pairClauses [Finite P] (D : Set P → Set P → Prop) (a b : Set P) :
    List PLLFormula :=
  [iff' (pa (a ∩ b)) ((pa a).and (pa b)), iff' (pa (himp a b)) ((pa a).ifThen (pa b))] ++
    @ite _ (D a b) (Classical.dec _) [iff' (pa (a ∪ b)) ((pa a).or (pa b))] []

/-- `Δ(P, D)`. -/
noncomputable def Delta (P : Type) [PartialOrder P] [Finite P] (D : Set P → Set P → Prop) :
    PLLFormula :=
  conjAll ([notPLL (pa (∅ : Set P)), pa (Set.univ : Set P)] ++
    (upsets P).flatMap fun a => (upsets P).flatMap fun b => pairClauses D a b)

/-- The canonical formula `α(P, r, D) = Δ(P, D) ↠ p_{P∖{r}}`. -/
noncomputable def canon (P : Type) [PartialOrder P] [Finite P] (r : P)
    (D : Set P → Set P → Prop) : PLLFormula :=
  (Delta P D).ifThen (pa {q : P | q ≠ r})

/-! ## The goal -/

/-- **U1** (Almeida–Knudstorp, Theorem 2.16, for our `KripkeValid`).  For a
finite partial order with least element `r`, and a closed domain `D` that
relates upsets only, the canonical formula is outside ML iff `P` has a
Medvedev cover for `D`. -/
def CanonCriterion : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] (r : P), (∀ q, r ≤ q) →
    ∀ D : Set P → Set P → Prop, (∀ U W, D U W → IsUpperSet U ∧ IsUpperSet W) →
      (¬ KripkeValid (canon P r D) ↔ Cover P D)

end PLLND.PST.Undec

-- The enumeration of the upsets (`Finite.equivFin`) and the case split on `D`
-- are classical, so the definitions use `Classical.choice`.
#axioms_within_file [propext, Classical.choice, Quot.sound]
