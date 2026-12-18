/-
# PST, stage 3 (Run): the certificates, and the statements about them

Statements first.  This file holds the certificate of stage 3 as data, the
Boolean check of it, and, as named propositions, what is to be proved about
the check and about a fast decision of validity.  The proofs are in
`LaxLogic/PLL/PST/Run/`; nothing is proved here.

What runs, and what is certified:

* **Against validity**: a certificate is a list of worlds of frames, one for
  each member of the normal form of the formula, at which that member is
  false (`refutes`).  By `unboundedValid_iff_frames` a formula is valid
  exactly if some member of its normal form is true in all frames, so such a
  list shows that the formula is not valid (`RefutesSound` with
  `RefutableIff`), and every formula that is not valid has one
  (`RefutesComplete`).
* **For validity**, a decision that the kernel can run on three atoms: the
  instance `decUnboundedValid` goes through all pairs of sets of sets of
  atoms, most of which are not frames.  `FastDecision validB` says that a
  Boolean function `validB`, to be written over the frames only, decides
  validity.
* **For derivability**: a tree of moves or a script of the explorer instance
  (`LaxLogic/PLL/PST/Explore.lean`, `soundND`).  The library gives that
  certifier; it has no statement here.

The property that the check certifies is `Refutable`, a statement about
frames, so that its soundness needs no theorem of the semantics and no
classical axiom: the check and `Refutable` are within `[propext, Quot.sound]`.
`RefutableIff` ties `Refutable` to validity, and is where the classical
axioms of the completeness proof enter.  For this the finite sets of the
check are built with `toFin` and compared with `finDecEq`
(`LaxLogic/PLL/Syntax/FinsetKit.lean`): Mathlib's `List.toFinset` and its
equality of finite sets carry the axiom of choice in their definitions.
-/
import LaxLogic.PLL.Semantics.CircuitComplete
import LaxLogic.PLL.Syntax.FinsetKit
import LaxLogic.PLL.PST.StatementsSix

open PLLND PLLFormula PLLND.Circuits

namespace PLLND.PST.Run

/-! ## 1. A world of a frame, as data -/

/-- A world of a frame, as data: the states of the frame; those of them that
have a waiting world; whether the world is the running one of its state
(`true`) or the waiting one; and its state.  A state is the list of the atoms
that are true in it. -/
structure Point where
  states : List (List String)
  waiting : List (List String)
  running : Bool
  state : List String
  deriving DecidableEq, Repr

/-- A set of states, from a list of lists of atoms. -/
def family (l : List (List String)) : Finset (Finset String) :=
  @toFin _ finDecEq (l.map toFin)

/-- The states, as the frame's `𝒞`. -/
def Point.frameC (c : Point) : Finset (Finset String) := family c.states

/-- The states with a waiting world, as the frame's `ℰ`. -/
def Point.frameE (c : Point) : Finset (Finset String) := family c.waiting

/-- The state of the world. -/
def Point.world (c : Point) : Finset String := toFin c.state

/-- The data is a world of a frame, and `α` is false at it.  The first
conjunct is `IsFrame c.frameC c.frameE`, written out so that its decision
uses `finDecEq`. -/
def Point.refutes (c : Point) (α : PLLFormula) : Bool :=
  letI : DecidableEq (Finset String) := finDecEq
  decide ((∀ X ∈ c.frameC, ∀ Y ∈ c.frameC, X ⊆ Y ∨ Y ⊆ X) ∧ c.frameE ⊆ c.frameC) &&
  (if c.running then decide (c.world ∈ c.frameC) else decide (c.world ∈ c.frameE)) &&
  !decide (Tr c.frameC c.frameE α c.running c.world)

/-! ## 2. The certificate against validity -/

/-- The check of a certificate against validity: one world for each member of
the normal form, in the order of the normal form, at which that member is
false. -/
def refutes (φ : PLLFormula) (cs : List Point) : Bool :=
  decide ((nf φ).length = cs.length) && ((nf φ).zip cs).all fun p => p.2.refutes p.1

/-- What a certificate shows: no member of the normal form is true in all
frames. -/
def Refutable (φ : PLLFormula) : Prop :=
  ∀ α ∈ nf φ, ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ ¬ TrueIn 𝒞 ℰ α

/-- **R1.**  The check is sound for `Refutable`.  To be proved within
`[propext, Quot.sound]`. -/
def RefutesSound : Prop :=
  ∀ (φ : PLLFormula) (cs : List Point), refutes φ cs = true → Refutable φ

/-- **R2.**  `Refutable` is the failure of validity. -/
def RefutableIff : Prop :=
  ∀ φ : PLLFormula, Refutable φ ↔ ¬ UnboundedValid φ

/-- **R3.**  Every formula that is not valid has a certificate. -/
def RefutesComplete : Prop :=
  ∀ φ : PLLFormula, ¬ UnboundedValid φ → ∃ cs : List Point, refutes φ cs = true

/-! ## 3. Validity, decided over the frames only -/

/-- **R4.**  `validB` decides validity.  The function is to be written so that
the kernel runs it on formulas of three atoms: over the frames (the chains of
sets of atoms, each with a subset of its states), not over all pairs of sets
of sets of atoms. -/
def FastDecision (validB : PLLFormula → Bool) : Prop :=
  ∀ φ : PLLFormula, validB φ = true ↔ UnboundedValid φ

/-! ## 4. The two answers, for the calculus St -/

/-- **R5.**  A certificate shows that the formula has no derivation in St. -/
def RefutesNoDerivation : Prop :=
  ∀ (φ : PLLFormula) (cs : List Point), refutes φ cs = true → ¬ StD ∅ φ

/-- **R6.**  One of the two always answers, and what it answers is so: the
decision says yes and the formula is a theorem of St, or there is a
certificate and it is not. -/
def OneSideAnswers (validB : PLLFormula → Bool) : Prop :=
  ∀ φ : PLLFormula,
    (validB φ = true ∧ StD ∅ φ) ∨ ((∃ cs : List Point, refutes φ cs = true) ∧ ¬ StD ∅ φ)

end PLLND.PST.Run
