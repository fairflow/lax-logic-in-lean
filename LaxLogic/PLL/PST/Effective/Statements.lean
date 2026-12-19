import LaxLogic.PLL.PST.Undecidability.Statements
import ProofTools.Audit.FileBound

/-!
# PST, stage 5, task 11: effective versions (statements)

The reviewer's word of 2026-12-19: reduce the dependence of definitions and
theorems on choice; effective procedures are wanted.  The canonical formula
of `Undecidability/Statements.lean` is `noncomputable` (an enumeration of
`Set P` by `Finite.equivFin`, and classical case splits), and `KripkeValid`
quantifies over valuations and worlds that are arbitrary sets.  Here
everything is finite data, and every definition is a program:

* **Medvedev frames as bitmasks.**  The frame on `n` points has as worlds the
  nonempty masks below `2 ^ n`; a valuation is Boolean; forcing (`mforce`)
  is computed.  `MaskValid` is validity in these frames.
* **A certificate of non-membership in ML** (`Counter`) and its checker
  (`checkCounter`), for the lean-certify pattern: a search proposes, the
  kernel checks.
* **ML has a decidable matrix**: `mlCheckN n φ` decides validity in the
  frame on `n` points.
* **The canonical formula as a program** (`canonE`), over a finite partial
  order given by a Boolean table, its atoms indexed by masks.

The statements, with the axioms each is to be proved within:

* M1 `CanonECriterion`: U1 for `canonE`.  [propext, Classical.choice, Quot.sound]
* M2 `CheckSound`: a certificate refutes `MaskValid`.  [propext, Quot.sound]
* M3 `MaskBridge`: `KripkeValid ↔ MaskValid`.  [propext, Classical.choice, Quot.sound]
* M4 `CheckComplete`: a formula outside ML has a certificate.  [propext, Classical.choice, Quot.sound]
* M5 `MLPi1`: `KripkeValid φ ↔ ∀ n, mlCheckN n φ = true`.  [propext, Classical.choice, Quot.sound]

M3, M4 and M5 are where the classical steps are isolated: a world of
`KripkeValid` is an arbitrary set of points, and passing from it to a mask
decides membership point by point; and from "not valid" to a certificate is
the step from `¬ ∀` to `∃`.  The definitions use `propext` only (the file bound), from core `Nat`.
-/

namespace PLLND.PST.Eff
open PLLND.Circuits PLLND.PST.Undec

/-! ## Medvedev frames as bitmasks -/

/-- Point `i` is in the set coded by the mask `m`. -/
def mem (m i : Nat) : Bool := m.testBit i

/-- `e ⊆ d`, on masks. -/
def subMask (e d : Nat) : Bool := e &&& d == e

/-- The worlds of the Medvedev frame on `n` points: the nonempty masks below `2 ^ n`. -/
def worlds (n : Nat) : List Nat := (List.range (2 ^ n)).filter (· != 0)

/-- Forcing at the world `d` of the frame on `n` points, under the valuation `v`.
`◯` is transparent (the modal relation of a Medvedev frame is the identity), and
`⊥` is forced nowhere. -/
def mforce (n : Nat) (v : String → Nat → Bool) : Nat → PLLFormula → Bool
  | d, .prop a => v a d
  | _, .falsePLL => false
  | d, .and φ ψ => mforce n v d φ && mforce n v d ψ
  | d, .or φ ψ => mforce n v d φ || mforce n v d ψ
  | d, .ifThen φ ψ =>
      (worlds n).all fun e => !subMask e d || !mforce n v e φ || mforce n v e ψ
  | d, .somehow φ => mforce n v d φ

/-- A valuation is hereditary: an atom true at a world is true at every
smaller world. -/
def Hered (n : Nat) (v : String → Nat → Bool) : Prop :=
  ∀ a d e, d ∈ worlds n → e ∈ worlds n → subMask e d = true → v a d = true → v a e = true

/-- Validity in every finite Medvedev frame, the frames given as masks. -/
def MaskValid (φ : PLLFormula) : Prop :=
  ∀ n (v : String → Nat → Bool), Hered n v → ∀ d ∈ worlds n, mforce n v d φ = true

/-! ## Certificates of non-membership in ML -/

/-- A refutation: the number of points, the worlds at which each named atom
holds (atoms not named hold nowhere), and the world at which the formula fails. -/
structure Counter where
  n : Nat
  val : List (String × List Nat)
  world : Nat
  deriving Repr, DecidableEq

/-- The valuation of a certificate. -/
def Counter.v (c : Counter) (a : String) (m : Nat) : Bool :=
  match c.val.lookup a with
  | some ms => ms.contains m
  | none => false

/-- The checker: the world is a world, the named atoms are hereditary, and the
formula is not forced at the world. -/
def checkCounter (φ : PLLFormula) (c : Counter) : Bool :=
  (worlds c.n).contains c.world &&
  c.val.all (fun p => (worlds c.n).all fun d => (worlds c.n).all fun e =>
      !subMask e d || !c.v p.1 d || c.v p.1 e) &&
  !mforce c.n c.v c.world φ

/-! ## A decidable matrix for ML -/

/-- The atoms of a formula. -/
def atomsOf : PLLFormula → List String
  | .prop a => [a]
  | .falsePLL => []
  | .and φ ψ | .or φ ψ | .ifThen φ ψ => atomsOf φ ++ atomsOf ψ
  | .somehow φ => atomsOf φ

/-- Every valuation of the listed atoms on the frame with `n` points (other
atoms false): bit `m` of `s` says whether the atom holds at the world `m`. -/
def valsFor (n : Nat) : List String → List (String → Nat → Bool)
  | [] => [fun _ _ => false]
  | a :: as => (valsFor n as).flatMap fun v =>
      (List.range (2 ^ 2 ^ n)).map fun s => fun b m => if b = a then s.testBit m else v b m

/-- Hereditary on the listed atoms. -/
def heredB (n : Nat) (v : String → Nat → Bool) (as : List String) : Bool :=
  as.all fun a => (worlds n).all fun d => (worlds n).all fun e =>
    !subMask e d || !v a d || v a e

/-- Validity in the Medvedev frame on `n` points, decided: every hereditary
valuation of the atoms of `φ` (each atom once), at every world. -/
def mlCheckN (n : Nat) (φ : PLLFormula) : Bool :=
  let as := (atomsOf φ).eraseDups
  (valsFor n as).all fun v => !heredB n v as || (worlds n).all fun d => mforce n v d φ

/-! ## The canonical formula as a program -/

/-- A finite partial order on the points `0, …, n-1`, by a Boolean table. -/
structure FinPO where
  n : Nat
  le : Nat → Nat → Bool

namespace FinPO
variable (Q : FinPO)

/-- The table is a partial order on the points below `n`. -/
def IsPO : Prop :=
  (∀ i < Q.n, Q.le i i = true) ∧
  (∀ i < Q.n, ∀ j < Q.n, ∀ k < Q.n, Q.le i j = true → Q.le j k = true → Q.le i k = true) ∧
  (∀ i < Q.n, ∀ j < Q.n, Q.le i j = true → Q.le j i = true → i = j)

/-- The mask of all points. -/
def full : Nat := 2 ^ Q.n - 1

/-- The mask `m` is an upset. -/
def isUp (m : Nat) : Bool :=
  (List.range Q.n).all fun i => (List.range Q.n).all fun j =>
    !mem m i || !Q.le i j || mem m j

/-- The upsets, as masks. -/
def ups : List Nat := (List.range (2 ^ Q.n)).filter Q.isUp

/-- The Heyting implication of the upsets, as a mask. -/
def himp (a b : Nat) : Nat :=
  ((List.range Q.n).filter fun i => (List.range Q.n).all fun j =>
      !Q.le i j || !mem a j || mem b j).foldl (fun m i => m ||| (1 <<< i)) 0

/-- The points, as a type. -/
abbrev Pt : Type := {i : Nat // i < Q.n}

/-- The table as a partial order (Mathlib's). -/
@[reducible] def po (h : Q.IsPO) : PartialOrder Q.Pt where
  le i j := Q.le i.1 j.1 = true
  lt i j := Q.le i.1 j.1 = true ∧ ¬ Q.le j.1 i.1 = true
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl i := h.1 i.1 i.2
  le_trans i j k := h.2.1 _ i.2 _ j.2 _ k.2
  le_antisymm i j hij hji := Subtype.ext (h.2.2 _ i.2 _ j.2 hij hji)

/-- The set of points coded by a mask. -/
def maskSet (m : Nat) : Set Q.Pt := {i | mem m i.1 = true}

/-- A Boolean relation on masks, as a relation on sets of points. -/
def decodeD (D : Nat → Nat → Bool) : Set Q.Pt → Set Q.Pt → Prop :=
  fun U W => ∃ a b, a < 2 ^ Q.n ∧ b < 2 ^ Q.n ∧ D a b = true ∧ Q.maskSet a = U ∧ Q.maskSet b = W

end FinPO

/-- The atom of the set coded by the mask `m`.  Not `atomName`: that goes
through `String.toList`, whose proofs in core use `Classical.choice`. -/
def pe (m : Nat) : PLLFormula := .prop ("u" ++ Nat.repr m)

/-- The clauses of `Δ` for one pair of upsets. -/
def pairE (Q : FinPO) (D : Nat → Nat → Bool) (a b : Nat) : List PLLFormula :=
  [iff' (pe (a &&& b)) ((pe a).and (pe b)), iff' (pe (Q.himp a b)) ((pe a).ifThen (pe b))] ++
    (if D a b then [iff' (pe (a ||| b)) ((pe a).or (pe b))] else [])

/-- `Δ(Q, D)`, computed. -/
def DeltaE (Q : FinPO) (D : Nat → Nat → Bool) : PLLFormula :=
  conjAll ([(pe 0).ifThen .falsePLL, pe Q.full] ++
    Q.ups.flatMap fun a => Q.ups.flatMap fun b => pairE Q D a b)

/-- The canonical formula `Δ(Q, D) ↠ p_{Q∖{r}}`, computed. -/
def canonE (Q : FinPO) (r : Nat) (D : Nat → Nat → Bool) : PLLFormula :=
  (DeltaE Q D).ifThen (pe (Q.full ^^^ (1 <<< r)))

/-! ## The goals -/

/-- **M1**: U1 for the computed canonical formula. -/
def CanonECriterion : Prop :=
  ∀ (Q : FinPO) (h : Q.IsPO) (r : Nat), r < Q.n → (∀ i < Q.n, Q.le r i = true) →
    ∀ D : Nat → Nat → Bool,
      (∀ a b, D a b = true → Q.isUp a = true ∧ Q.isUp b = true ∧ a < 2 ^ Q.n ∧ b < 2 ^ Q.n) →
      (¬ KripkeValid (canonE Q r D) ↔ @Cover Q.Pt (Q.po h) (Q.decodeD D))

/-- **M2**: a certificate that checks refutes validity in the mask frames. -/
def CheckSound : Prop := ∀ φ c, checkCounter φ c = true → ¬ MaskValid φ

/-- **M3**: the mask frames give ML. -/
def MaskBridge : Prop := ∀ φ, KripkeValid φ ↔ MaskValid φ

/-- **M4**: every formula outside ML has a certificate. -/
def CheckComplete : Prop := ∀ φ, ¬ KripkeValid φ → ∃ c, checkCounter φ c = true

/-- **M5**: ML is `Π⁰₁` with a decidable matrix. -/
def MLPi1 : Prop := ∀ φ, KripkeValid φ ↔ ∀ n, mlCheckN n φ = true

end PLLND.PST.Eff

-- Definitions only, every one a program: within `propext` (from the bit
-- operations of core `Nat`).
#axioms_within_file [propext]
