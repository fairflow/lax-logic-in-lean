import LaxLogic.PLL.PST.Effective.Statements

/-!
# PST, stage 5, task 11: a search for certificates of non-membership in ML

The producer of the lean-certify pattern for `checkCounter`: untrusted code
that proposes a certificate, which the checker then decides (and the kernel
checks, by `decide`, in the tests below).  Its soundness is not needed:
`checkSound` (`Effective/Check.lean`) is.  No bound is proved here.

`searchCounter φ maxN` tries `n = 1, …, maxN`; on `n` points, every
hereditary valuation of the atoms of `φ` (each atom once), and every world; and
returns the first certificate that `checkCounter` accepts.  The hereditary
valuations are those of `mlCheckN` (the members of `valsFor n as` that pass
`heredB`, read on the worlds), but generated atom by atom: `heredSets n` lists
the sets of worlds closed downwards under `⊆`, and a valuation is a choice of
one of them for each atom.  On 2 points there are 5 such sets against the 16
of `valsFor`, on 3 points 19 against 128.

The tests (outputs pinned by `#guard_msgs`, certificates checked by `decide`):
`p ∨ ¬p` is refuted on 2 points; the canonical formula of the one-point table
on 1 point and that of the two-element chain on 2 points; `p ↠ p` has no
certificate on up to 2 points.
-/

namespace PLLND.PST.Eff.Search
open PLLND PLLND.PST.Eff

/-- The sets of worlds of the frame on `n` points that are closed downwards
(hereditary), each as a list of worlds. -/
def heredSets (n : Nat) : List (List Nat) :=
  (worlds n).sublists.filter fun S =>
    S.all fun d => (worlds n).all fun e => !subMask e d || S.contains e

/-- Every assignment of one of the sets `hs` to each of the atoms `as`. -/
def assignments (hs : List (List Nat)) : List String → List (List (String × List Nat))
  | [] => [[]]
  | a :: as => (assignments hs as).flatMap fun rest => hs.map fun S => (a, S) :: rest

/-- The first certificate on `n` points that the checker accepts. -/
def searchAt (φ : PLLFormula) (n : Nat) : Option Counter :=
  (assignments (heredSets n) (atomsOf φ).eraseDups).findSome? fun val =>
    (worlds n).findSome? fun d =>
      let c : Counter := ⟨n, val, d⟩
      if checkCounter φ c then some c else none

/-- The first certificate on `1, …, maxN` points that the checker accepts. -/
def searchCounter (φ : PLLFormula) (maxN : Nat) : Option Counter :=
  (List.range maxN).findSome? fun k => searchAt φ (k + 1)

/-! ## Tests -/

/-- The atom `p`. -/
def p : PLLFormula := .prop "p"

/-- `p ∨ ¬p`. -/
def emF : PLLFormula := .or p (.ifThen p .falsePLL)

/-- The one-point table. -/
def Q1 : FinPO := ⟨1, fun _ _ => true⟩

/-- The two-element chain `0 ≤ 1`. -/
def Q2 : FinPO := ⟨2, fun i j => decide (i ≤ j)⟩

/-- The empty relation on masks. -/
def D0 : Nat → Nat → Bool := fun _ _ => false

/-- info: [[], [1], [2], [1, 2], [1, 2, 3]] -/
#guard_msgs in
#eval heredSets 2

/-- info: 19 -/
#guard_msgs in
#eval (heredSets 3).length

/-! `p ∨ ¬p`: valid on 1 point, refuted on 2 (`p` at `{0}`, the world `{0, 1}`). -/

/-- info: none -/
#guard_msgs in
#eval searchCounter emF 1

/-- info: some { n := 2, val := [("p", [1])], world := 3 } -/
#guard_msgs in
#eval searchCounter emF 2

example : checkCounter emF ⟨2, [("p", [1])], 3⟩ = true := by decide

/-! The canonical formula of the one-point table: refuted on 1 point. -/

/-- info: some { n := 1, val := [("u0", []), ("u1", [1])], world := 1 } -/
#guard_msgs in
#eval searchCounter (canonE Q1 0 D0) 2

example : checkCounter (canonE Q1 0 D0) ⟨1, [("u0", []), ("u1", [1])], 1⟩ = true := by decide

/-! The canonical formula of the two-element chain: valid on 1 point, refuted
on 2. -/

/-- info: none -/
#guard_msgs in
#eval searchCounter (canonE Q2 0 D0) 1

/-- info: some { n := 2, val := [("u0", []), ("u3", [1, 2, 3]), ("u2", [1, 2])], world := 3 } -/
#guard_msgs in
#eval searchCounter (canonE Q2 0 D0) 2

example : checkCounter (canonE Q2 0 D0)
    ⟨2, [("u0", []), ("u3", [1, 2, 3]), ("u2", [1, 2])], 3⟩ = true := by decide

/-! `p ↠ p`: no certificate on up to 3 points. -/

/-- info: none -/
#guard_msgs in
#eval searchCounter (.ifThen p p) 2

/-- info: none -/
#guard_msgs in
#eval searchCounter (.ifThen p p) 3

end PLLND.PST.Eff.Search
