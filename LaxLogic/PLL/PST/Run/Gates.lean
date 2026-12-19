import LaxLogic.PLL.PST.Run.Decide

/-!
# PST, stage 3 (Run): the negative tests

2026-12-18, stage 3 of the campaign `LaxLogic/PLL/PST/campaign/`.

Corrupted certificates against validity, each proved rejected by the check
`refutes` in the kernel (`refutes φ cs = false`, `by decide +kernel`).  Each
was first watched failing as a term `no.verdict φ cs` in a scratch file
(`_out/run3/GatesWatch.lean`); what Lean printed is in
`LaxLogic/PLL/PST/campaign/measurements.md`.

| test | the corruption |
|---|---|
| `worldNotInFrame` | the world's state is not a state of the frame |
| `noWaitingWorld` | a waiting world at a state that has none |
| `waitingNotAState` | a waiting world whose state is not a state of the frame |
| `notAChain` | the family of states is not a chain |
| `tooShort` | right for the first member of the normal form, and one world short |
| `tooLong` | right for the one member, and one world too many |
| `validNotAChain` | a valid formula, false at the least state of a family that is not a chain |
| `validUnderNotNot` | a valid formula, with the certificate against the formula under its `¬¬` |

The genuine certificates beside them are accepted (`_accepted`), so that a
rejection is the corruption's and not a slip in the formula.  The last
section tests the decision `validB` on formulas that are not valid.
-/

open PLLND PLLFormula PLLND.Circuits

namespace PLLND.PST.Run.Gates

/-- `p ∨ ¬p`; its normal form has two members. -/
def fEM : PLLFormula := .or (.prop "p") (.ifThen (.prop "p") .falsePLL)

/-- `¬¬p ↠ ◯p`. -/
def fStd : PLLFormula :=
  .ifThen (.ifThen (.ifThen (.prop "p") .falsePLL) .falsePLL) (.somehow (.prop "p"))

/-- `(p ↠ q) ∨ (q ↠ p)`; its normal form has two members. -/
def fLinearOr : PLLFormula :=
  .or (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p"))

/-- `◯p ↠ p`. -/
def fSomehowElim : PLLFormula := .ifThen (.somehow (.prop "p")) (.prop "p")

/-- `((p ↠ q) ↠ r) ↠ ((q ↠ p) ↠ r) ↠ r`, an instance of the schema linear:
valid. -/
def fLinear : PLLFormula :=
  .ifThen (.ifThen (.ifThen (.prop "p") (.prop "q")) (.prop "r"))
    (.ifThen (.ifThen (.ifThen (.prop "q") (.prop "p")) (.prop "r")) (.prop "r"))

/-- `¬¬(¬¬p ↠ ◯p)`: valid. -/
def fNotNotStd : PLLFormula := .ifThen (.ifThen fStd .falsePLL) .falsePLL

/-! ## The genuine certificates are accepted -/

theorem fEM_accepted :
    refutes fEM
      [{ states := [[]], waiting := [], running := true, state := [] },
       { states := [["p"]], waiting := [], running := true, state := ["p"] }] = true := by
  decide +kernel

theorem fStd_accepted :
    refutes fStd
      [{ states := [[], ["p"]], waiting := [[]], running := false, state := [] }] = true := by
  decide +kernel

theorem fLinearOr_accepted :
    refutes fLinearOr
      [{ states := [[], ["p"]], waiting := [], running := true, state := [] },
       { states := [[], ["q"]], waiting := [], running := true, state := [] }] = true := by
  decide +kernel

theorem fSomehowElim_accepted :
    refutes fSomehowElim
      [{ states := [[], ["p"]], waiting := [], running := true, state := [] }] = true := by
  decide +kernel

/-! ## The corrupted certificates are rejected -/

/-- The first world's state `∅` is not a state of its frame `{{p}}`. -/
theorem worldNotInFrame :
    refutes fEM
      [{ states := [["p"]], waiting := [], running := true, state := [] },
       { states := [["p"]], waiting := [], running := true, state := ["p"] }] = false := by
  decide +kernel

/-- The first world is a waiting world, and its frame has none. -/
theorem noWaitingWorld :
    refutes fEM
      [{ states := [[]], waiting := [], running := false, state := [] },
       { states := [["p"]], waiting := [], running := true, state := ["p"] }] = false := by
  decide +kernel

/-- The waiting world's state `∅` is not among the states `{{p}}`. -/
theorem waitingNotAState :
    refutes fStd
      [{ states := [["p"]], waiting := [[]], running := false, state := [] }] = false := by
  decide +kernel

/-- The states `∅`, `{p}`, `{q}` are not a chain; each member of the normal
form is false at `∅` of that family. -/
theorem notAChain :
    refutes fLinearOr
      [{ states := [[], ["p"], ["q"]], waiting := [], running := true, state := [] },
       { states := [[], ["p"], ["q"]], waiting := [], running := true, state := [] }] = false := by
  decide +kernel

/-- Right for the first member of the normal form; there is no world for the
second. -/
theorem tooShort :
    refutes fLinearOr
      [{ states := [[], ["p"]], waiting := [], running := true, state := [] }] = false := by
  decide +kernel

/-- Right for the one member of the normal form; one world too many. -/
theorem tooLong :
    refutes fSomehowElim
      [{ states := [[], ["p"]], waiting := [], running := true, state := [] },
       { states := [[], ["p"]], waiting := [], running := true, state := [] }] = false := by
  decide +kernel

/-- The world of `validNotAChain`: the least state of `∅`, `{p, r}`, `{q, r}`. -/
def fork : Point :=
  { states := [[], ["p", "r"], ["q", "r"]], waiting := [], running := true, state := [] }

/-- A valid formula.  The instance of linear is false at the least state of
the family `∅`, `{p, r}`, `{q, r}`, which is not a chain: the check rejects
it. -/
theorem validNotAChain : refutes fLinear [fork] = false := by
  decide +kernel

/-- ... and it is the chain test alone that rejects it: the world is a world
of the family, and the formula is false at it. -/
theorem validNotAChain_falseThere :
    (letI : DecidableEq (Finset String) := finDecEq
     decide (fork.world ∈ fork.frameC) &&
       !decide (Tr fork.frameC fork.frameE fLinear fork.running fork.world)) = true := by
  decide +kernel

/-- A valid formula.  The certificate against `¬¬p ↠ ◯p` is not one against
`¬¬(¬¬p ↠ ◯p)`. -/
theorem validUnderNotNot :
    refutes fNotNotStd
      [{ states := [[], ["p"]], waiting := [[]], running := false, state := [] }] = false := by
  decide +kernel

/-! ## The decision answers "not valid" on what is not valid -/

theorem validB_fEM : validB fEM = false := by decide +kernel
theorem validB_fStd : validB fStd = false := by decide +kernel
theorem validB_fLinearOr : validB fLinearOr = false := by decide +kernel
theorem validB_fSomehowElim : validB fSomehowElim = false := by decide +kernel

/-- ... and "valid" on the two valid formulas above. -/
theorem validB_fLinear : validB fLinear = true := by decide +kernel
theorem validB_fNotNotStd : validB fNotNotStd = true := by decide +kernel

end PLLND.PST.Run.Gates
