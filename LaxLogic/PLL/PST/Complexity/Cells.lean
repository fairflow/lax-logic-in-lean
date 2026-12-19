import LaxLogic.PLL.PST.Complexity.Statements
import LaxLogic.PLL.PST.Run.Decide

/-!
# PST, stage 5, task 4: the designed cells

2026-12-19.  The refutation stage for the statements of
`Complexity/Statements.lean`: a few designed cells, each run by the kernel
(`decide +kernel` on the Boolean functions of `LaxLogic/PLL/PST/Run/Decide.lean`:
`validB` decides validity, `trueInB C E α` is truth in the frame with states
`C` and waiting states `E`, `chains l` lists the chains of a list of states).

**X1.**  With `F(A, x) = ((x ↠ A) ↠ x) ↠ x`: on a chain of `k` running
worlds, where a formula holds from some index on, `F(A, x)` fails at the
root exactly when `x` first holds at an index `i` with `0 < i < j`, `j` the
first index where `A` holds (`j = k` if nowhere).  So

    deep3 = F(F(F(⊥, p), q), r)

fails at the root exactly when `r`, `q`, `p` first hold at indices
`0 < i_r < i_q < i_p < k`: four distinct states.  Three atoms, and every
refutation needs a chain of `3 + 1` states: the bound of X1 is not off by
one.  The cells: `deep3` is not valid; it is false in the frame
`∅ ⊂ {r} ⊂ {r,q} ⊂ {r,q,p}`; it is true in every frame on `p, q, r` (any
waiting states) whose chain has at most three states.

**X2.**  Peirce's law `((p ↠ q) ↠ p) ↠ p` is a tautology and its image
`nnAtoms` is valid; `((p ↠ q) ↠ q) ↠ p` is not a tautology (`p` false, `q`
true) and its image is not valid.  At the end: two cells with `◯`, and
`p ∨ ¬p`, which shows that the hypothesis "no `∨`" of X2 is needed.
-/

open PLLFormula PLLND.Circuits PLLND.PST.Run

namespace PLLND.PST.Complexity.Cells
open PLLND.PST.Complexity

/-- `F(A, x) = ((x ↠ A) ↠ x) ↠ x`. -/
def peirceStep (A : PLLFormula) (x : String) : PLLFormula :=
  .ifThen (.ifThen (.ifThen (.prop x) A) (.prop x)) (.prop x)

/-- `F(F(F(⊥, p), q), r)`. -/
def deep3 : PLLFormula := peirceStep (peirceStep (peirceStep .falsePLL "p") "q") "r"

theorem deep3_orFree : OrFree deep3 := by simp [deep3, peirceStep, OrFree]

theorem deep3_atoms : (atoms deep3).toFinset.card = 3 := by decide +kernel

/-- `deep3` is not valid. -/
theorem deep3_not_valid : validB deep3 = false := by decide +kernel

/-- `deep3` is false at the root of the four-state chain `∅ ⊂ {r} ⊂ {r,q} ⊂ {r,q,p}`. -/
theorem deep3_four : trueInB [[], ["r"], ["r", "q"], ["r", "q", "p"]] [] deep3 = false := by
  decide +kernel

/-- `deep3` is true in every frame on `p, q, r` whose chain has at most three
states, whatever its waiting states. -/
theorem deep3_three :
    ((chains ["p", "q", "r"].sublists).all fun C =>
      !decide (C.length ≤ 3) || C.sublists.all fun E => trueInB C E deep3) = true := by
  decide +kernel

/-- Peirce's law. -/
def peirce : PLLFormula := .ifThen (.ifThen (.ifThen (.prop "p") (.prop "q")) (.prop "p")) (.prop "p")

/-- `((p ↠ q) ↠ q) ↠ p`. -/
def notTaut : PLLFormula := .ifThen (.ifThen (.ifThen (.prop "p") (.prop "q")) (.prop "q")) (.prop "p")

theorem peirce_taut : Tautology peirce := by
  intro v
  simp only [peirce, cval]
  cases v "p" <;> cases v "q" <;> rfl

theorem peirce_nn_valid : validB (nnAtoms peirce) = true := by decide +kernel

theorem notTaut_false : cval (fun a => a == "q") notTaut = false := by decide +kernel

theorem notTaut_nn_not_valid : validB (nnAtoms notTaut) = false := by decide +kernel

/-! With `◯` (outside `NegTranslation`, inside `Glivenko.negTranslation_orFree`,
where `cval` reads `◯` as the identity): `◯p ↠ p` is read as a tautology and
its image `◯¬¬p ↠ ¬¬p` is valid; `◯p` is read as no tautology and its image
`◯¬¬p` is not valid. -/

theorem circ_imp_nn_valid : validB (nnAtoms (.ifThen (.somehow (.prop "p")) (.prop "p"))) = true := by
  decide +kernel

theorem circ_nn_not_valid : validB (nnAtoms (.somehow (.prop "p"))) = false := by decide +kernel

/-! The hypothesis "no `∨`" is needed: `p ∨ ¬p` is a tautology, its image
`¬¬p ∨ ¬¬¬p` is true in every frame on `p` (every world sees the top), and
it is not valid (frames are complete for `∨`-free formulas only). -/

theorem exclMid_taut : Tautology (.or (.prop "p") (notPLL (.prop "p"))) := by
  intro v
  simp only [cval]
  cases v "p" <;> rfl

theorem exclMid_nn_frames :
    ((chains ["p"].sublists).all fun C =>
      C.sublists.all fun E => trueInB C E (nnAtoms (.or (.prop "p") (notPLL (.prop "p"))))) =
      true := by
  decide +kernel

theorem exclMid_nn_not_valid :
    validB (nnAtoms (.or (.prop "p") (notPLL (.prop "p")))) = false := by
  decide +kernel

end PLLND.PST.Complexity.Cells

#axioms_within_file [propext, Classical.choice, Quot.sound]
