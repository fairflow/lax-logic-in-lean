import LaxLogic.PLL.CircuitPLL.Basic

/-!
# Circuit-PLL, `◯`-free fragment: the designed cells

2026-12-19.  The refutation stage for E2 of `Statements.lean`, and the
witness words of E3 and E4: each cell is the Boolean truth function
`holdsB` (`Basic.lean`, `holdsB_iff`) on one formula at one given word, run
by the kernel (`decide +kernel`).  A state is written `{p, q}` in the
comments and `["p", "q"]` in Lean.

**Why these words.**  The worlds above a word `w` are its non-empty factors;
the immediate successors of `w` (length at least two) are `w.tail` and
`w.dropLast`, and two of them share factors (`[a, b, c]` sees `[a, b]` and
`[b, c]`, which both see `[b]`): the frames are not trees.

* *Gabbay and de Jongh* fails at the root of a tree with three branches, one
  with `L` only, one with `M` only, one with `N` only.  The designed words
  put `L`, `M`, `N` on three different states, in three and four letters, and
  with non-atomic `L`, `M`, `N` (`¬p`, `¬q`, `¬r` on states that each lack
  one atom; `p ↠ q`, `q ↠ r`, `r ↠ p`).
* *Scott's axiom* fails where `¬M ∨ ¬¬M` fails (some one-state factor has
  `M`, some has not) without the antecedent failing.  The designed words
  alternate `M` and not `M`, with `M` an atom, a negation, an implication.
* `¬¬p ↠ p` on words where `p` is in some states and not in others.

Controls: two formulas that are not valid, linearity `(p ↠ q) ∨ (q ↠ p)` at
`[{p}, {q}]` and `p ∨ ¬p` at `[{p}, {}]`, evaluate to `false`: the truth
function is not constant.

Result: every cell of E2 evaluates to `true`; no scheme of E2 is refuted on
these words.
-/

open PLLFormula

namespace PLLND.CircuitPLL.Cells
open PLLND.CircuitPLL

private abbrev p : PLLFormula := .prop "p"
private abbrev q : PLLFormula := .prop "q"
private abbrev r : PLLFormula := .prop "r"

/-! ## E2, Gabbay and de Jongh -/

theorem gdj_atoms_3 : holdsB (gdj p q r) [["p"], ["q"], ["r"]] = true := by decide +kernel

theorem gdj_atoms_4 : holdsB (gdj p q r) [["p"], ["q"], ["r"], ["p"]] = true := by
  decide +kernel

theorem gdj_atoms_4b : holdsB (gdj p q r) [["q"], ["p"], ["r"], ["q"], ["p"]] = true := by
  decide +kernel

theorem gdj_neg_3 :
    holdsB (gdj (notPLL p) (notPLL q) (notPLL r)) [["q", "r"], ["p", "r"], ["p", "q"]] = true := by
  decide +kernel

theorem gdj_neg_4 :
    holdsB (gdj (notPLL p) (notPLL q) (notPLL r))
      [["q", "r"], ["p", "r"], ["p", "q"], ["q", "r"]] = true := by
  decide +kernel

theorem gdj_imp_3 :
    holdsB (gdj (.ifThen p q) (.ifThen q r) (.ifThen r p)) [["p"], ["q"], ["r"]] = true := by
  decide +kernel

/-! ## E2, Scott's axiom -/

theorem scott_atom_2 : holdsB (scott p) [["p"], []] = true := by decide +kernel

theorem scott_atom_3 : holdsB (scott p) [[], ["p"], []] = true := by decide +kernel

theorem scott_neg_3 : holdsB (scott (notPLL p)) [["p"], [], ["p"]] = true := by decide +kernel

theorem scott_imp_3 : holdsB (scott (.ifThen p q)) [["p"], ["q"], ["p"], []] = true := by
  decide +kernel

theorem scott_or_3 : holdsB (scott (.or p q)) [["p"], [], ["q"]] = true := by decide +kernel

/-! ## E2, `¬¬p ↠ p` -/

theorem nnAtom_2 : holdsB (nnAtom "p") [["p"], []] = true := by decide +kernel

theorem nnAtom_3 : holdsB (nnAtom "p") [["p"], [], ["p"]] = true := by decide +kernel

theorem nnAtom_all : holdsB (nnAtom "p") [["p"], ["p", "q"]] = true := by decide +kernel

/-! ## Controls: formulas that are not valid -/

theorem lin_control :
    holdsB (.or (.ifThen p q) (.ifThen q p)) [["p"], ["q"]] = false := by decide +kernel

theorem em_control : holdsB (.or p (notPLL p)) [["p"], []] = false := by decide +kernel

/-! ## E3, E4: the witness words -/

theorem split_cell : holdsB splitPQR [["q"], ["p"], ["r"]] = false := by decide +kernel

theorem nnOr_cell : holdsB nnOr [["p"], ["q"]] = false := by decide +kernel

end PLLND.CircuitPLL.Cells

#axioms_within_file [propext, Quot.sound]
