import LaxLogic.PLL.PST.ExploreTactic
import LaxLogic.PLL.PST.ExploreTest
import LaxLogic.PLL.PST.Results
import LaxLogic.PLL.PST.Run.Complete
import LaxLogic.PLL.PST.Run.Decide
import LaxLogic.PLL.PST.Run.Facts

/-!
# The tutorial of the calculus St: its pins, and a solution of each exercise

2026-12-18.  Stage 4 (Explore) of the PST campaign.  Two things are here.

**The pins.**  Every output of Lean that the tutorial page shows
(`LaxLogic/PLL/PST/campaign/tutorial.md`) is a test of this module: a line
`-- pin: label`, the expected output as a doc comment, `#guard_msgs in`, and
the command or the example that prints it.  The page names the label above
the block that shows the output, and `scripts/pst-tutorial-pins.py` copies
the doc comment into the page (`write`) or compares the two (`check`).  So
the build of this module fails when what Lean prints changes, and `check`
fails when the page differs from this module.

A pin whose example prints several messages has them in the order in which
`#guard_msgs` lists them: the messages of the queries first, then the goals
that `trace_state` printed.  The page names one of them by its number, from
1: `label#2`.

The lines of Lean that the page shows as typed (its blocks marked `input`)
are lines of this module too, and `check` looks each of them up here.

**The solutions.**  A solution of each exercise of the page, by the tactic
`pst`, named `ex1_1` to `ex6_3` after the exercise's number.  The exercises
with their goals and no proofs are `Play/PSTExercises.lean`; the tutorial
itself, as a file to step through, is `Play/PSTTutorial.lean`.

Every message below was written into this file from Lean's output by a
script, not typed.
-/

-- a query makes no move, which the linter would remark on at every one
set_option linter.unusedTactic false

open PLLFormula ProofTools

namespace PLLND
namespace PST
namespace TutorialTest

open PLLND.Circuits PLLND.PST.Examples

/-- A script as text, a line of the script to a line: the number of the open
goal, and the move as it is typed after `pst`. -/
def showScript (ls : Explore.Script sys) : String :=
  "\n".intercalate (ls.map fun l => s!"{l.goal}: {l.move.src}")

/-- The judgment of an attempt or of a derivation: what its type says. -/
def judgOf {o : Bool} {j : CirJ} (_ : Explore.Att sys o j) : CirJ := j

/-- The statements of some exercises, a line each: the number, and the
judgment as a goal shows it. -/
def statements (l : List (String × CirJ)) : String :=
  "\n".intercalate (l.map fun (n, j) => s!"{n}   {showJ j}")

/-! ## The calculus and its semantics: the statements the page cites -/

-- pin: stComplete
/--
info: stComplete : ∀ (φ : PLLFormula), StD ∅ φ ↔ UnboundedValid φ
-/
#guard_msgs in
#check @PLLND.PST.stComplete

-- pin: stComplete.axioms
/--
info: 'PLLND.PST.stComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.stComplete

-- pin: sixSchemas
/--
info: sixSchemas : ∀ (Γ : Set PLLFormula) (φ : PLLFormula), StD Γ φ ↔ CirD Γ φ
-/
#guard_msgs in
#check @PLLND.PST.sixSchemas

-- pin: sixSchemas.axioms
/--
info: 'PLLND.PST.sixSchemas' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PLLND.PST.sixSchemas

-- pin: cirNDIff
/--
info: cirNDIff : ∀ (Γ : List PLLFormula) (φ : PLLFormula), Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ
-/
#guard_msgs in
#check @PLLND.PST.cirNDIff

-- pin: cirNDIff.axioms
/--
info: 'PLLND.PST.cirNDIff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PLLND.PST.cirNDIff

/-! ## Part 1. A first derivation -/

-- pin: first
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
---
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst iden
---
trace: ⊢ Att sys   ⊢ p ↠ p
---
trace: ⊢ Att sys   p ⊢ p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  trace_state
  pst
  pst impIntro
  trace_state
  pst
  pst iden

/-- `p ↠ p`. -/
def idP : Explore.Der sys ⟨[], p ↠ p⟩ := by
  pst impIntro
  pst iden

-- pin: unit
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst laxIntro
---
info:   ⊢ p ↠ ◯p   by impIntro
    p ⊢ ◯p   by laxIntro
>     ? p ⊢ p
  at 0.0: open goal 0; 1 open in all
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ ◯p⟩ := by
  pst impIntro
  pst
  pst laxIntro
  pst where
  pst iden

/-- `p ↠ ◯p`. -/
def unitP : Explore.Der sys ⟨[], p ↠ ◯p⟩ := by
  pst impIntro
  pst laxIntro
  pst iden

-- pin: unit.render
/--
info: ⊢ p ↠ ◯p   by impIntro
  p ⊢ ◯p   by laxIntro
    p ⊢ p   by iden
-/
#guard_msgs in
#eval IO.println unitP.render

-- pin: hyps
/--
trace: ⊢ Att sys   p, q ⊢ ◯p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[q, p], ◯p⟩ := by
  trace_state
  pst laxIntro
  pst iden

-- pin: refused
/--
error: the move does not apply to goal 0: the goal is not of the form ◯φ
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ ◯p⟩ := by
  pst laxIntro

/-- Exercise 1.1. -/
def ex1_1 : Explore.Der sys ⟨[], p ↠ (q ↠ p)⟩ := by
  pst impIntro
  pst impIntro
  pst iden

/-- Exercise 1.2. -/
def ex1_2 : Explore.Der sys ⟨[], p ↠ ◯◯p⟩ := by
  pst impIntro
  pst laxIntro
  pst laxIntro
  pst iden

/-- Exercise 1.3. -/
def ex1_3 : Explore.Der sys ⟨[q, p], q ↠ ◯p⟩ := by
  pst impIntro
  pst laxIntro
  pst iden

-- pin: exercises.1
/--
info: 1.1   ⊢ p ↠ (q ↠ p)
1.2   ⊢ p ↠ ◯◯p
1.3   p, q ⊢ q ↠ ◯p
-/
#guard_msgs in
#eval IO.println (statements [("1.1", judgOf ex1_1), ("1.2", judgOf ex1_2), ("1.3", judgOf ex1_3)])

/-! ## Part 2. The connectives, a query, a pattern -/

-- pin: swap
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst andElim2 p
---
info: Try this:
  [apply] pst andElim2 p
---
info: pst: at goal 0, 1 move whose name begins with `an` applies; no move is made. Try these:
  [apply] pst andElim1 q
---
info: Try this:
  [apply] pst andElim1 q
---
trace: ⊢ Att sys   p ∧ q ⊢ q

⊢ Att sys   p ∧ q ⊢ p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
  pst impIntro
  pst andIntro
  trace_state
  pst
  pst andElim2
  pst iden
  pst an
  pst andElim1 _
  pst iden

-- pin: swap.at
/--
info:   ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
    p ∧ q ⊢ q ∧ p   by andIntro
>     ? p ∧ q ⊢ q
      p ∧ q ⊢ p   by andElim1 q
        ? p ∧ q ⊢ p ∧ q
  at 0.0: open goal 0; 2 open in all
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
  pst impIntro
  pst andIntro
  pst andElim1 q at 1
  pst where
  all_goals leave_open

/-- `(p ∧ q) ↠ (q ∧ p)`, the second conjunct first. -/
def swapP : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
  pst impIntro
  pst andIntro
  pst andElim1 q at 1
  pst iden at 1
  pst andElim2 p
  pst iden

-- pin: twice
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impElim p
---
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst impIntro
  [apply] pst impElim p
---
trace: ⊢ Att sys   p ↠ (p ↠ q), p ⊢ p ↠ q

⊢ Att sys   p ↠ (p ↠ q), p ⊢ p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ↠ (p ↠ q)) ↠ (p ↠ q)⟩ := by
  pst impIntro
  pst impIntro
  pst
  pst impElim p
  trace_state
  pst
  pst impElim p
  pst iden
  pst iden
  pst iden

-- pin: or.query
/--
info: pst: at goal 0, 3 moves apply; no move is made. Try these:
  [apply] pst orIntro1
  [apply] pst orIntro2
  [apply] pst orElim p q
---
info: pst: at goal 0, 2 moves whose names begin with `orI` apply; no move is made. Try these:
  [apply] pst orIntro1
  [apply] pst orIntro2
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p ∨ q], q ∨ p⟩ := by
  pst
  pst orI
  all_goals leave_open

-- pin: pattern.none
/--
error: pst: no candidate move of this form applies at goal 0; write its arguments out, or `pst` alone to see the moves that apply
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p ∨ q], q ∨ p⟩ := by
  pst impElim

/-- Exercise 2.1. -/
def ex2_1 : Explore.Der sys ⟨[], (p ∧ q) ↠ p⟩ := by
  pst impIntro
  pst andElim1 q
  pst iden

/-- Exercise 2.2. -/
def ex2_2 : Explore.Der sys ⟨[], (p ∨ q) ↠ (q ∨ p)⟩ := by
  pst impIntro
  pst orElim p q
  pst iden
  pst orIntro2
  pst iden
  pst orIntro1
  pst iden

/-- Exercise 2.3. -/
def ex2_3 : Explore.Der sys ⟨[], ((p ↠ q) ∧ (q ↠ r)) ↠ (p ↠ r)⟩ := by
  pst impIntro
  pst impIntro
  pst impElim q
  pst andElim2 (p ↠ q)
  pst iden
  pst impElim p
  pst andElim1 (q ↠ r)
  pst iden
  pst iden

/-- Exercise 2.4. -/
def ex2_4 : Explore.Der sys ⟨[], (p ↠ ⊥) ↠ (p ↠ q)⟩ := by
  pst impIntro
  pst impIntro
  pst falsoElim
  pst impElim p
  pst iden
  pst iden

-- pin: ex2_4.query
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst falsoElim
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ↠ ⊥) ↠ (p ↠ q)⟩ := by
  pst impIntro
  pst impIntro
  pst
  all_goals leave_open

-- pin: exercises.2
/--
info: 2.1   ⊢ (p ∧ q) ↠ p
2.2   ⊢ (p ∨ q) ↠ (q ∨ p)
2.3   ⊢ ((p ↠ q) ∧ (q ↠ r)) ↠ (p ↠ r)
2.4   ⊢ (p ↠ ⊥) ↠ (p ↠ q)
-/
#guard_msgs in
#eval IO.println (statements [("2.1", judgOf ex2_1), ("2.2", judgOf ex2_2), ("2.3", judgOf ex2_3),
  ("2.4", judgOf ex2_4)])

/-! ## Part 3. The modality -/

-- pin: mult
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst laxIntro
  [apply] pst laxElim (◯p)
---
trace: ⊢ Att sys   ◯◯p ⊢ ◯◯p

⊢ Att sys   ◯◯p, ◯p ⊢ ◯p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯◯p ↠ ◯p⟩ := by
  pst impIntro
  pst
  pst laxElim (◯p)
  trace_state
  pst iden
  pst iden

-- pin: functor
/--
info: Try this:
  [apply] pst laxElim p
---
info:   ⊢ (p ↠ q) ↠ (◯p ↠ ◯q)   by impIntro
    p ↠ q ⊢ ◯p ↠ ◯q   by impIntro
      p ↠ q, ◯p ⊢ ◯q   by laxElim p
        p ↠ q, ◯p ⊢ ◯p   by iden
        p ↠ q, ◯p, p ⊢ ◯q   by laxIntro
>         ? p ↠ q, ◯p, p ⊢ q
  at 0.0.1.0: open goal 0; 1 open in all
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  pst impIntro
  pst impIntro
  pst laxElim
  pst iden
  pst laxIntro
  pst where
  pst impElim p
  pst iden
  pst iden

/-- `(p ↠ q) ↠ (◯p ↠ ◯q)`. -/
def functorP : Explore.Der sys ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  pst impIntro
  pst impIntro
  pst laxElim p
  pst iden
  pst laxIntro
  pst impElim p
  pst iden
  pst iden

-- pin: stops.query
/--
error: pst: no move applies at goal 0
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
  pst impIntro
  pst

-- pin: stops.laxElim
/--
error: the move does not apply to goal 0: the goal is not of the form ◯ψ
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
  pst impIntro
  pst laxElim p

/-- Exercise 3.1. -/
def ex3_1 : Explore.Der sys ⟨[], (◯p ∧ ◯q) ↠ ◯(p ∧ q)⟩ := by
  pst impIntro
  pst laxElim p
  pst andElim1 (◯q)
  pst iden
  pst laxElim q
  pst andElim2 (◯p)
  pst iden
  pst laxIntro
  pst andIntro
  pst iden
  pst iden

/-- Exercise 3.2. -/
def ex3_2 : Explore.Der sys ⟨[], (p ↠ ◯q) ↠ (◯p ↠ ◯q)⟩ := by
  pst impIntro
  pst impIntro
  pst laxElim p
  pst iden
  pst impElim p
  pst iden
  pst iden

/-- Exercise 3.3. -/
def ex3_3 : Explore.Der sys ⟨[], ◯(p ∧ q) ↠ (◯p ∧ ◯q)⟩ := by
  pst impIntro
  pst andIntro
  pst laxElim (p ∧ q)
  pst iden
  pst laxIntro
  pst andElim1 q
  pst iden
  pst laxElim (p ∧ q)
  pst iden
  pst laxIntro
  pst andElim2 p
  pst iden

-- pin: exercises.3
/--
info: 3.1   ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)
3.2   ⊢ (p ↠ ◯q) ↠ (◯p ↠ ◯q)
3.3   ⊢ ◯(p ∧ q) ↠ (◯p ∧ ◯q)
-/
#guard_msgs in
#eval IO.println (statements [("3.1", judgOf ex3_1), ("3.2", judgOf ex3_2), ("3.3", judgOf ex3_3)])

/-! ## Part 4. The schemas, by name -/

-- pin: schemas
/--
info: noFail
    ◯⊥ ↠ ⊥
    side condition: none
orDist
    ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)
    side condition: none
split
    (A ↠ (φ ∨ ψ)) ↠ ((A ↠ φ) ∨ (A ↠ ψ))
    side condition: A ∨-free
linear
    ((α ↠ β) ↠ D) ↠ (((β ↠ α) ↠ D) ↠ D)
    side condition: α and β flat, that is, with no ∨ and no ◯; D ∨-free
delay
    ((◯α ↠ ◯β) ↠ D) ↠ ((((◯α ↠ ◯β) ↠ ◯α) ↠ D) ↠ D)
    side condition: α and β flat, that is, with no ∨ and no ◯; D ∨-free
wait
    ◯A ↠ ((A ↠ D) ↠ (((¬¬C ↠ ◯C) ↠ D) ↠ D)), where ¬X is X ↠ ⊥
    side condition: A, C and D ∨-free
bounded
    ((¬¬C ↠ ◯C) ↠ α) ↠ α, where ¬X is X ↠ ⊥
    side condition: α flat, that is, with no ∨ and no ◯; C ∨-free
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (allSchemas.map fun s =>
  s!"{s.name}\n    {s.form}\n    side condition: {s.side}"))

-- pin: orDist
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst ax .orDist
  [apply] pst impIntro
---
info: Try this:
  [apply] pst ax .orDist
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯(p ∨ q) ↠ (◯p ∨ ◯q)⟩ := by
  pst
  pst ax

/-- An instance of *noFail*. -/
def byNoFail : Explore.Der sys ⟨[], ◯⊥ ↠ ⊥⟩ := by
  pst ax .noFail

/-- An instance of *orDist*. -/
def byOrDist : Explore.Der sys ⟨[], ◯(p ∨ q) ↠ (◯p ∨ ◯q)⟩ := by
  pst ax .orDist

/-- An instance of *split*. -/
def bySplit : Explore.Der sys ⟨[], (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))⟩ := by
  pst ax .split

/-- An instance of *linear*. -/
def byLinear : Explore.Der sys ⟨[], ((p ↠ q) ↠ r) ↠ (((q ↠ p) ↠ r) ↠ r)⟩ := by
  pst ax .linear

/-- An instance of *delay*. -/
def byDelay : Explore.Der sys ⟨[], ((◯p ↠ ◯q) ↠ r) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r)⟩ := by
  pst ax .delay

/-- An instance of *bounded*. -/
def byBounded : Explore.Der sys ⟨[], ((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ p) ↠ p⟩ := by
  pst ax .bounded

/-- An instance of *wait*. -/
def byWait :
    Explore.Der sys ⟨[], ◯p ↠ ((p ↠ r) ↠ (((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ r) ↠ r))⟩ := by
  pst ax .wait

-- pin: instances
/--
info: ⊢ ◯⊥ ↠ ⊥   by ax .noFail
⊢ ◯(p ∨ q) ↠ (◯p ∨ ◯q)   by ax .orDist
⊢ (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))   by ax .split
⊢ ((p ↠ q) ↠ r) ↠ (((q ↠ p) ↠ r) ↠ r)   by ax .linear
⊢ ((◯p ↠ ◯q) ↠ r) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r)   by ax .delay
⊢ ((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ p) ↠ p   by ax .bounded
⊢ ◯p ↠ ((p ↠ r) ↠ (((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ r) ↠ r))   by ax .wait
-/
#guard_msgs in
#eval IO.println ("\n".intercalate [byNoFail.render, byOrDist.render, bySplit.render,
  byLinear.render, byDelay.render, byBounded.render, byWait.render])

-- pin: ax.form
/--
error: the move does not apply to goal 0: the goal is not an instance of orDist: it is not of the form ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ ◯p⟩ := by
  pst ax .orDist

-- pin: ax.side
/--
error: the move does not apply to goal 0: the goal is not an instance of split: it has the form, and the side condition fails (A ∨-free)
-/
#guard_msgs in
example : Explore.Att sys true
    ⟨[], ((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))⟩ := by
  pst ax .split

-- pin: notnot
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst impElim p
  [apply] pst impElim (◯⊥)
---
info:   ⊢ ◯p ↠ ((p ↠ ⊥) ↠ ⊥)   by impIntro
    ◯p ⊢ (p ↠ ⊥) ↠ ⊥   by impIntro
      ◯p, p ↠ ⊥ ⊢ ⊥   by impElim (◯⊥)
        ◯p, p ↠ ⊥ ⊢ ◯⊥ ↠ ⊥   by ax .noFail
        ◯p, p ↠ ⊥ ⊢ ◯⊥   by laxElim p
          ◯p, p ↠ ⊥ ⊢ ◯p   by iden
          ◯p, p ↠ ⊥, p ⊢ ◯⊥   by laxIntro
>           ? ◯p, p ↠ ⊥, p ⊢ ⊥
  at 0.0.1.1.0: open goal 0; 1 open in all
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯p ↠ ((p ↠ ⊥) ↠ ⊥)⟩ := by
  pst impIntro
  pst impIntro
  pst
  pst impElim (◯⊥)
  pst ax .noFail
  pst laxElim p
  pst iden
  pst laxIntro
  pst where
  pst impElim p
  pst iden
  pst iden

-- pin: waitDerivable
/--
info: waitDerivable : ∀ (A C D : PLLFormula),
  OrFree A → OrFree C → OrFree D → ∃ Δ, (∀ χ ∈ Δ, InstOf Schema.bounded χ) ∧ Nonempty (Δ ⊢ ◯A ↠ byCases' A (std C) D)
-/
#guard_msgs in
#check @PLLND.PST.waitDerivable

-- pin: waitDerivable.axioms
/--
info: 'PLLND.PST.waitDerivable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PLLND.PST.waitDerivable

/-- Exercise 4.1. -/
def ex4_1 : Explore.Der sys ⟨[], ((r ↠ ⊥) ↠ p) ↠ (((⊥ ↠ r) ↠ p) ↠ p)⟩ := by
  pst ax .linear

-- pin: ex4_1.query
/--
info: Try this:
  [apply] pst ax .linear
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ((r ↠ ⊥) ↠ p) ↠ (((⊥ ↠ r) ↠ p) ↠ p)⟩ := by
  pst ax

/-- Exercise 4.2. -/
def ex4_2 : Explore.Der sys ⟨[], ◯⊥ ↠ p⟩ := by
  pst impIntro
  pst falsoElim
  pst impElim (◯⊥)
  pst ax .noFail
  pst iden

/-- Exercise 4.3. -/
def ex4_3 : Explore.Der sys ⟨[], ◯(p ∨ q) ↠ (◯q ∨ ◯p)⟩ := by
  pst impIntro
  pst orElim (◯p) (◯q)
  pst impElim (◯(p ∨ q))
  pst ax .orDist
  pst iden
  pst orIntro2
  pst iden
  pst orIntro1
  pst iden

/-- Exercise 4.4. -/
def ex4_4 : Explore.Der sys ⟨[], ((◯p ↠ p) ↠ ⊥) ↠ ⊥⟩ := by
  pst impIntro
  pst impElim (◯p ↠ p)
  pst iden
  pst impIntro
  pst falsoElim
  pst impElim (◯⊥)
  pst ax .noFail
  pst laxElim p
  pst iden
  pst laxIntro
  pst impElim (◯p ↠ p)
  pst iden
  pst impIntro
  pst iden

-- pin: exercises.4
/--
info: 4.1   ⊢ ((r ↠ ⊥) ↠ p) ↠ (((⊥ ↠ r) ↠ p) ↠ p)
4.2   ⊢ ◯⊥ ↠ p
4.3   ⊢ ◯(p ∨ q) ↠ (◯q ∨ ◯p)
4.4   ⊢ ((◯p ↠ p) ↠ ⊥) ↠ ⊥
-/
#guard_msgs in
#eval IO.println (statements [("4.1", judgOf ex4_1), ("4.2", judgOf ex4_2), ("4.3", judgOf ex4_3),
  ("4.4", judgOf ex4_4)])

-- pin: ex4_4
/--
info: ⊢ ((◯p ↠ p) ↠ ⊥) ↠ ⊥   by impIntro
  (◯p ↠ p) ↠ ⊥ ⊢ ⊥   by impElim (◯p ↠ p)
    (◯p ↠ p) ↠ ⊥ ⊢ (◯p ↠ p) ↠ ⊥   by iden
    (◯p ↠ p) ↠ ⊥ ⊢ ◯p ↠ p   by impIntro
      (◯p ↠ p) ↠ ⊥, ◯p ⊢ p   by falsoElim
        (◯p ↠ p) ↠ ⊥, ◯p ⊢ ⊥   by impElim (◯⊥)
          (◯p ↠ p) ↠ ⊥, ◯p ⊢ ◯⊥ ↠ ⊥   by ax .noFail
          (◯p ↠ p) ↠ ⊥, ◯p ⊢ ◯⊥   by laxElim p
            (◯p ↠ p) ↠ ⊥, ◯p ⊢ ◯p   by iden
            (◯p ↠ p) ↠ ⊥, ◯p, p ⊢ ◯⊥   by laxIntro
              (◯p ↠ p) ↠ ⊥, ◯p, p ⊢ ⊥   by impElim (◯p ↠ p)
                (◯p ↠ p) ↠ ⊥, ◯p, p ⊢ (◯p ↠ p) ↠ ⊥   by iden
                (◯p ↠ p) ↠ ⊥, ◯p, p ⊢ ◯p ↠ p   by impIntro
                  (◯p ↠ p) ↠ ⊥, ◯p, p, ◯p ⊢ p   by iden
-/
#guard_msgs in
#eval IO.println ex4_4.render

/-! ## Part 5. Scripts and trees -/

-- pin: swap.script
/--
info: 0: impIntro
0: andIntro
0: andElim2 p
0: iden
0: andElim1 q
0: iden
-/
#guard_msgs in
#eval IO.println (showScript swapP.script)

example : swapP.script =
    [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .andElim2 p⟩, ⟨0, .iden⟩, ⟨0, .andElim1 q⟩, ⟨0, .iden⟩] :=
  rfl

/-- The script of `swapP`, written out. -/
def swapScript : Explore.Script sys :=
  [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .andElim2 p⟩, ⟨0, .iden⟩, ⟨0, .andElim1 q⟩, ⟨0, .iden⟩]

#guard Explore.derives sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ swapScript

example : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
  apply_script swapScript

/-- The lines in the order in which `swapP` was typed: two of them at goal 1. -/
def swapTyped : Explore.Script sys :=
  [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨1, .andElim1 q⟩, ⟨1, .iden⟩, ⟨0, .andElim2 p⟩, ⟨0, .iden⟩]

#guard Explore.derives sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ swapTyped
#guard (Explore.run sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ swapTyped).att.script == swapScript

/-- The derivation of a script that `derives` accepts: the kernel runs the
script. -/
def swapAgain : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ :=
  Explore.Der.ofScript _ swapScript (by decide +kernel)

-- pin: script.early
/--
info: ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
  p ∧ q ⊢ q ∧ p   by andIntro
    p ∧ q ⊢ q   by andElim2 p
      ? p ∧ q ⊢ p ∧ q
    ? p ∧ q ⊢ p
-/
#guard_msgs in
#eval IO.println (Explore.run sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ (swapScript.take 3)).att.render

-- pin: script.failed
/--
info: some (2, "the move does not apply to goal 0: the goal is not among the hypotheses")
-/
#guard_msgs in
#eval (Explore.run sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩
  [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .iden⟩]).failed

#guard !Explore.derives sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ (swapScript.take 3)

-- pin: derivation
/--
info: @derivation : {j : CirJ} → Explore.Der sys j → CirND j.hyps j.concl
-/
#guard_msgs in
#check @PLLND.PST.derivation

example : derivation unitP = .impIntro (.laxIntro (.iden (.head _))) := rfl

example : toDer (derivation unitP) = unitP := toDer_mapOut unitP

-- pin: soundND
/--
info: soundND : sys.SoundT CirJ.ND
-/
#guard_msgs in
#check @PLLND.PST.soundND

-- pin: soundND.axioms
/--
info: 'PLLND.PST.soundND' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PLLND.PST.soundND

-- pin: toDer_mapOut
/--
info: @toDer_mapOut : ∀ {j : CirJ} (d : Explore.Der sys j), toDer (Explore.Der.mapOut soundND d) = d
-/
#guard_msgs in
#check @PLLND.PST.toDer_mapOut

-- pin: toDer_mapOut.axioms
/--
info: 'PLLND.PST.toDer_mapOut' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PLLND.PST.toDer_mapOut

-- pin: swap.tree
/--
info: impIntro
     ↦ andIntro
         ↦ andElim2 p
             ↦ iden
         ↦ andElim1 q
             ↦ iden
-/
#guard_msgs in
#eval IO.println (swapP.cert.drawWith (fun _ => "") Move.src)

-- pin: introAll
/--
info: 0: impIntro
0: impIntro
-/
#guard_msgs in
#eval IO.println (showScript ((introAll 5 ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩).getD []))

-- pin: introAll.goal
/--
trace: ⊢ Att sys   p ↠ q, ◯p ⊢ ◯q
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  apply_script (introAll 5 ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩).getD []
  trace_state
  pst laxElim p
  pst iden
  pst laxIntro
  pst_mp p

-- pin: modusPonens
/--
info: 0: impElim p
0: iden
0: iden
-/
#guard_msgs in
#eval IO.println (showScript ((modusPonens p ⟨[p, p ↠ q], q⟩).getD []))

-- pin: modusPonens_valid
/--
info: modusPonens_valid : ∀ (φ : PLLFormula), (modusPonens φ).Valid
-/
#guard_msgs in
#check @PLLND.PST.modusPonens_valid

-- pin: modusPonens_valid.axioms
/--
info: 'PLLND.PST.modusPonens_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.modusPonens_valid

-- pin: walk.root
/--
info: > ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
    0: p ∧ q ⊢ q ∧ p   by andIntro   [closed]
  at the root: 1 premise; no open goals
---
info: Motions from here:
  [apply] down 0
-/
#guard_msgs in
#walk swapP

-- pin: walk.down
/--
info:   ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
    p ∧ q ⊢ q ∧ p   by andIntro
>     p ∧ q ⊢ p   by andElim1 q
        0: p ∧ q ⊢ p ∧ q   by iden   [closed]
  at 0.1: 1 premise; no open goals
---
info: Motions from here:
  [apply] down 0
  [apply] up
  [apply] left
  [apply] top
-/
#guard_msgs in
#walk swapP down 0, down 1

-- pin: walk.block
/--
trace: ⊢ Walk swapP
      ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
        p ∧ q ⊢ q ∧ p   by andIntro
    >     p ∧ q ⊢ p   by andElim1 q
            0: p ∧ q ⊢ p ∧ q   by iden   [closed]
      at 0.1: 1 premise; no open goals
-/
#guard_msgs in
example : Explore.Walk swapP := by
  down 0
  down 1
  trace_state
  top

/-- Exercise 5.1. -/
def ex5_1 : Explore.Script sys :=
  [⟨0, .impIntro⟩, ⟨0, .laxIntro⟩, ⟨0, .laxIntro⟩, ⟨0, .iden⟩]

#guard Explore.derives sys ⟨[], p ↠ ◯◯p⟩ ex5_1

-- Exercise 5.2: the motions that reach the node `p ↠ q, ◯p, p ⊢ p` of `functorP`.
-- pin: ex5_2
/--
info:   ⊢ (p ↠ q) ↠ (◯p ↠ ◯q)   by impIntro
    p ↠ q ⊢ ◯p ↠ ◯q   by impIntro
      p ↠ q, ◯p ⊢ ◯q   by laxElim p
        p ↠ q, ◯p, p ⊢ ◯q   by laxIntro
          p ↠ q, ◯p, p ⊢ q   by impElim p
>           p ↠ q, ◯p, p ⊢ p   by iden
  at 0.0.1.0.1: no premises; no open goals
-/
#guard_msgs in
set_option walk.offer false in
#walk functorP down 0, down 0, down 1, down 0, down 1

/-- Exercise 5.3: `iden`, or else `laxIntro` and then `iden`. -/
def ex5_3 : Explore.Tac sys :=
  Explore.Tac.orElse (Explore.Tac.move (S := sys) Move.iden)
    (Explore.Tac.andThen (Explore.Tac.move (S := sys) Move.laxIntro)
      (Explore.Tac.move (S := sys) Move.iden))

#guard ex5_3 ⟨[p], p⟩ == some [⟨0, .iden⟩]
#guard ex5_3 ⟨[p], ◯p⟩ == some [⟨0, .laxIntro⟩, ⟨0, .iden⟩]
#guard Explore.derives sys ⟨[p], ◯p⟩ ((ex5_3 ⟨[p], ◯p⟩).getD [])
#guard ex5_3 ⟨[p], q⟩ == none

/-! ## Part 6. A formula with no derivation -/

-- pin: stops.any
/--
info:   ⊢ ◯p ↠ p   by impIntro
    ◯p ⊢ p   by impElim (◯p)
>     ? ◯p ⊢ ◯p ↠ p
      ◯p ⊢ ◯p   by iden
  at 0.0: open goal 0; 1 open in all
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
  pst impIntro
  pst impElim (◯p)
  pst iden at 1
  pst where
  all_goals leave_open

-- pin: somehowImp_not_valid
/--
info: ExploreTest.somehowImp_not_valid : ¬UnboundedValid (◯p ↠ p)
-/
#guard_msgs in
#check @PLLND.PST.ExploreTest.somehowImp_not_valid

-- pin: somehowImp_not_valid.axioms
/--
info: 'PLLND.PST.ExploreTest.somehowImp_not_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.ExploreTest.somehowImp_not_valid

-- pin: noDer_explorer
/--
info: @ExploreTest.noDer_explorer : ∀ {φ : PLLFormula}, ¬UnboundedValid φ → IsEmpty (Explore.Der sys (ExploreTest.thm φ))
-/
#guard_msgs in
#check @PLLND.PST.ExploreTest.noDer_explorer

-- pin: noDer_explorer.axioms
/--
info: 'PLLND.PST.ExploreTest.noDer_explorer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.ExploreTest.noDer_explorer

/-- `◯p ↠ p` has no derivation. -/
theorem noDer_somehowImp : IsEmpty (Explore.Der sys ⟨[], ◯p ↠ p⟩) :=
  ExploreTest.noDer_explorer ExploreTest.somehowImp_not_valid

-- pin: noDer_somehowImp
/--
info: noDer_somehowImp : IsEmpty (Explore.Der sys { hyps := [], concl := ◯p ↠ p })
-/
#guard_msgs in
#check @PLLND.PST.TutorialTest.noDer_somehowImp

-- pin: noDer_somehowImp.axioms
/--
info: 'PLLND.PST.TutorialTest.noDer_somehowImp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.TutorialTest.noDer_somehowImp

-- Exercise 6.1: *bounded* at `α := ¬¬p ↠ ◯p`, which is not flat.
-- pin: ex6_1
/--
error: the move does not apply to goal 0: the goal is not an instance of bounded: it has the form, and the side condition fails (α flat, that is, with no ∨ and no ◯; C ∨-free)
-/
#guard_msgs in
example : Explore.Att sys true
    ⟨[], ((((p ↠ ⊥) ↠ ⊥) ↠ ◯p) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)⟩ := by
  pst ax .bounded

/-- The judgment of exercise 6.1, as an attempt with nothing done. -/
def ex6_1 : Explore.Att sys true
    ⟨[], ((((p ↠ ⊥) ↠ ⊥) ↠ ◯p) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)⟩ := by
  leave_open

#guard (sys.step (.ax .bounded) (judgOf ex6_1)).toOption.isNone
#guard judgOf ex6_1 == ExploreTest.thm ExploreTest.boundedBad

/-- Exercise 6.2: the attempt, with one goal open. -/
def ex6_2 : Explore.Att sys true ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩ := by
  pst impIntro
  pst laxElim q
  pst impElim (◯p)
  pst iden
  pst laxIntro at 1
  pst impIntro at 1
  pst iden at 1
  leave_open

#guard ex6_2.goals == [⟨[◯p ↠ ◯q], ◯p⟩]

-- pin: ex6_2
/--
info: ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)   by impIntro
  ◯p ↠ ◯q ⊢ ◯(p ↠ q)   by laxElim q
    ◯p ↠ ◯q ⊢ ◯q   by impElim (◯p)
      ◯p ↠ ◯q ⊢ ◯p ↠ ◯q   by iden
      ? ◯p ↠ ◯q ⊢ ◯p
    ◯p ↠ ◯q, q ⊢ ◯(p ↠ q)   by laxIntro
      ◯p ↠ ◯q, q ⊢ p ↠ q   by impIntro
        ◯p ↠ ◯q, q, p ⊢ q   by iden
-/
#guard_msgs in
#eval IO.println ex6_2.render

/-- Exercise 6.3. -/
theorem ex6_3 : IsEmpty (Explore.Der sys ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩) :=
  ExploreTest.noDer_explorer ExploreTest.delay_not_valid

-- pin: exercises.6
/--
info: 6.1   ⊢ ((((p ↠ ⊥) ↠ ⊥) ↠ ◯p) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)
6.2   ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)
6.3   ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)
-/
#guard_msgs in
#eval IO.println (statements [("6.1", judgOf ex6_1), ("6.2", judgOf ex6_2), ("6.3", judgOf ex6_2)])

/-! ## The messages that the user's guide quotes

`LaxLogic/PLL/PST/campaign/users-guide.md` shows each message of the tactic
under the label of its pin, as the page does; the pins of the parts above
serve it too. -/

-- pin: msg.refusals
/--
info: iden: the goal is not among the hypotheses
impIntro: the goal is not an implication
andIntro: the goal is not a conjunction
orIntro1: the goal is not a disjunction
orIntro2: the goal is not a disjunction
laxIntro: the goal is not of the form ◯φ
laxElim q: the goal is not of the form ◯ψ
ax .noFail: the goal is not an instance of noFail: it is not of the form ◯⊥ ↠ ⊥
ax .orDist: the goal is not an instance of orDist: it is not of the form ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)
ax .split: the goal is not an instance of split: it is not of the form (A ↠ (φ ∨ ψ)) ↠ ((A ↠ φ) ∨ (A ↠ ψ))
ax .linear: the goal is not an instance of linear: it is not of the form ((α ↠ β) ↠ D) ↠ (((β ↠ α) ↠ D) ↠ D)
ax .delay: the goal is not an instance of delay: it is not of the form ((◯α ↠ ◯β) ↠ D) ↠ ((((◯α ↠ ◯β) ↠ ◯α) ↠ D) ↠ D)
ax .wait: the goal is not an instance of wait: it is not of the form ◯A ↠ ((A ↠ D) ↠ (((¬¬C ↠ ◯C) ↠ D) ↠ D)), where ¬X is X ↠ ⊥
ax .bounded: the goal is not an instance of bounded: it is not of the form ((¬¬C ↠ ◯C) ↠ α) ↠ α, where ¬X is X ↠ ⊥
ax .split: the goal is not an instance of split: it has the form, and the side condition fails (A ∨-free)
ax .linear: the goal is not an instance of linear: it has the form, and the side condition fails (α and β flat, that is, with no ∨ and no ◯; D ∨-free)
ax .delay: the goal is not an instance of delay: it has the form, and the side condition fails (α and β flat, that is, with no ∨ and no ◯; D ∨-free)
ax .wait: the goal is not an instance of wait: it has the form, and the side condition fails (A, C and D ∨-free)
ax .bounded: the goal is not an instance of bounded: it has the form, and the side condition fails (α flat, that is, with no ∨ and no ◯; C ∨-free)
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (ExploreTest.refused.map fun (m, j) =>
  s!"{m.src}: {ExploreTest.verdictOf m j}"))

-- pin: msg.several
/--
info: pst: 2 moves of this form apply at goal 0; no move is made. Try these:
  [apply] pst laxElim q
  [apply] pst laxElim p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[◯q, ◯p], ◯(p ∧ q)⟩ := by
  pst laxElim
  leave_open

-- pin: msg.prefix.none
/--
error: pst: no move whose name begins with `and` applies at goal 0
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  pst and

-- pin: msg.unknown
/--
error: Unknown identifier `zz`
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  pst zz

-- pin: msg.args
/--
error: Function expected at
  Move.impIntro
but this term has type
  Move

Note: Expected a function because this term is being applied to the argument
  p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  pst impIntro p

-- pin: msg.at
/--
error: there is no goal 3: the open goals are 0 to 0
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  pst impIntro at 3

-- pin: msg.where.at
/--
info:   ⊢ p ∧ p   by andIntro
    ? ⊢ p
>   ? ⊢ p
  at 1: open goal 1; 2 open in all
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ∧ p⟩ := by
  pst andIntro
  pst where at 1
  all_goals leave_open

-- pin: msg.notAttempt
/--
error: pst: the goal is not an attempt `Att S o j` or a derivation `Der S j`
-/
#guard_msgs in
example : True := by
  pst impIntro

-- pin: msg.unsolved
/--
error: unsolved goals
⊢ Der sys   p ⊢ p
-/
#guard_msgs in
example : Explore.Der sys ⟨[], p ↠ p⟩ := by
  pst impIntro

-- pin: msg.leaveOpen
/--
error: leave_open: the goal is a derivation, which has no open goals
-/
#guard_msgs in
example : Explore.Der sys ⟨[], p ↠ p⟩ := by
  pst impIntro
  leave_open

-- pin: msg.script
/--
error: apply_script: line 1: the move does not apply to goal 0: the goal is not of the form ◯φ
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  apply_script [⟨0, .impIntro⟩, ⟨0, .laxIntro⟩]

-- pin: msg.mp
/--
error: the move does not apply to goal 0: the goal is not among the hypotheses
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p], q⟩ := by
  pst_mp p

-- pin: msg.notClosed
/--
error: pst: the goal's judgment is not a closed term
-/
#guard_msgs in
example (A : PLLFormula) : Explore.Att sys true ⟨[A], A⟩ := by
  pst iden

-- pin: msg.script.notClosed
/--
error: apply_script: the script is not a closed term
-/
#guard_msgs in
example (ls : Explore.Script sys) : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  apply_script ls

-- pin: msg.leaveOpen.notAttempt
/--
error: leave_open: the goal is not an attempt `Att S true j`
-/
#guard_msgs in
example : True := by
  leave_open

-- pin: msg.noGoals
/--
error: pst: there are no goals
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p], p⟩ := by
  pst iden
  pst

-- pin: query.at
/--
info: pst: at goal 1, 1 move applies; no move is made. Try these:
  [apply] pst iden at 1
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p], q ∧ p⟩ := by
  pst andIntro
  pst at 1
  all_goals leave_open

-- pin: goal.der
/--
trace: ⊢ Explore.Der sys { hyps := [], concl := p ↠ p }
---
trace: ⊢ Der sys   p ⊢ p
-/
#guard_msgs in
example : Explore.Der sys ⟨[], p ↠ p⟩ := by
  trace_state
  pst impIntro
  trace_state
  pst iden

-- pin: query.aside
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst iden
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p, p ↠ p], p⟩ := by
  pst
  leave_open

-- pin: ex6_2.query
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst laxIntro
  [apply] pst laxElim q
-/
#guard_msgs in
example : Explore.Att sys true ⟨[◯p ↠ ◯q], ◯p⟩ := by
  pst
  leave_open

-- pin: showWhere
/--
info:   ⊢ p ↠ p   by impIntro
>   ? p ⊢ p
  at 0: open goal 0; 1 open in all
---
info: > ⊢ p ↠ p   by impIntro
    p ⊢ p   by iden
  at the root: 1 premise; no open goals
-/
#guard_msgs in
set_option apply_move.showWhere true in
example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  pst impIntro
  pst iden

set_option walk.offer false

-- pin: msg.walk.root
/--
info: > ⊢ p ↠ ◯p   by impIntro
    0: p ⊢ ◯p   by laxIntro   [closed]
  at the root: 1 premise; no open goals
---
error: #walk: this motion cannot be made: the focus is the root
-/
#guard_msgs in
#walk unitP up

-- pin: msg.walk.premise
/--
info: > ⊢ p ↠ ◯p   by impIntro
    0: p ⊢ ◯p   by laxIntro   [closed]
  at the root: 1 premise; no open goals
---
error: #walk: this motion cannot be made: the focus has no premise 3: its premises are numbered 0 to 0
-/
#guard_msgs in
#walk unitP down 3

-- pin: msg.walk.goal
/--
info: > ⊢ p ↠ ◯p   by impIntro
    0: p ⊢ ◯p   by laxIntro   [closed]
  at the root: 1 premise; no open goals
---
error: #walk: this motion cannot be made: there is no goal 4
-/
#guard_msgs in
#walk unitP goal 4

-- pin: msg.walk.first
/--
info:   ⊢ p ↠ ◯p   by impIntro
>   p ⊢ ◯p   by laxIntro
      0: p ⊢ p   by iden   [closed]
  at 0: 1 premise; no open goals
---
error: #walk: this motion cannot be made: the focus is the first premise of its node
-/
#guard_msgs in
#walk unitP down 0, left

-- pin: msg.walk.notWalk
/--
error: down 0: a motion is for a goal `Walk d`, and this goal is not one
-/
#guard_msgs in
example : True := by
  down 0


/-! ## Stage 3: certificates against validity, and the decision

Pins for the section "What runs" of the tutorial page, added by the operator
after stage 3 was checked (2026-12-18). -/

def P3 : PLLFormula := .prop "p"

-- pin: run.refutesSound
/--
info: Run.refutesSound : Run.RefutesSound
-/
#guard_msgs in
#check @PLLND.PST.Run.refutesSound

-- pin: run.refutesSound.axioms
/--
info: 'PLLND.PST.Run.refutesSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.Run.refutesSound

-- pin: run.refutableIff
/--
info: Run.refutableIff : Run.RefutableIff
-/
#guard_msgs in
#check @PLLND.PST.Run.refutableIff

-- pin: run.Refutable
/--
info: def PLLND.PST.Run.Refutable : PLLFormula → Prop :=
fun φ ↦ ∀ α ∈ nf φ, ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ ¬TrueIn 𝒞 ℰ α
-/
#guard_msgs in
set_option pp.unicode.fun true in
#print PLLND.PST.Run.Refutable

-- pin: run.fact
/--
info: Run.Corpus.exSomehowElim_refutable : Run.Refutable Run.Corpus.exSomehowElim
-/
#guard_msgs in
#check @PLLND.PST.Run.Corpus.exSomehowElim_refutable

-- pin: run.fact.axioms
/--
info: 'PLLND.PST.Run.Corpus.exSomehowElim_refutable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.Run.Corpus.exSomehowElim_refutable

-- pin: run.wrong
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  Run.no.check (◯P3 ↠ ◯P3) [{ states := [[], ["p"]], waiting := [], running := true, state := [] }] = true
is false
-/
#guard_msgs in
example : Run.Refutable (◯P3 ↠ ◯P3) :=
  Run.no.verdict _ [{ states := [[], ["p"]], waiting := [], running := true, state := [] }]

-- pin: run.fastDecision
/--
info: Run.fastDecision : Run.FastDecision Run.validB
-/
#guard_msgs in
#check @PLLND.PST.Run.fastDecision

-- pin: run.fastDecision.axioms
/--
info: 'PLLND.PST.Run.fastDecision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PLLND.PST.Run.fastDecision

-- pin: run.oneSideAnswers
/--
info: Run.oneSideAnswers : Run.OneSideAnswers Run.validB
-/
#guard_msgs in
#check @PLLND.PST.Run.oneSideAnswers

theorem validP3 : UnboundedValid (P3 ↠ ◯P3) :=
  (Run.fastDecision _).1 (by decide +kernel)

-- pin: run.valid.axioms
/--
info: 'PLLND.PST.TutorialTest.validP3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms validP3


end TutorialTest
end PST
end PLLND

/-! ## The axioms -/

#axioms_within PLLND.PST.TutorialTest.idP [propext, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.unitP [propext, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.swapP [propext, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.swapAgain [propext, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.functorP [propext, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.ex4_4 [propext, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.ex6_2 [propext, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.noDer_somehowImp [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.ex6_3 [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.TutorialTest.validP3 [propext, Classical.choice, Quot.sound]
