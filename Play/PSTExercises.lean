/-
# `Play/PSTExercises.lean`: the exercises of the tutorial of the calculus St

The twenty exercises of the page `LaxLogic/PLL/PST/campaign/tutorial.md`,
in its six parts, each with its goal stated and the proof left to you.
Claude prepared it (2026-12-18, stage 4 of the PST campaign).  A solution
of each is in `LaxLogic/PLL/PST/TutorialTest.lean` (`ex1_1` to `ex6_3`), not
here.  The worked steps that the exercises follow are in
`Play/PSTTutorial.lean`; the moves, the lines of the tactic and the messages
are in `LaxLogic/PLL/PST/campaign/users-guide.md`.

This file is in no library: no `lake build` builds it and nothing imports
it.  Build what it imports first, from the root of the repository,

    lake build LaxLogic.PLL.PST.ExploreTest

then open this file in the editor, with the infoview, and type.

**The form of an exercise.**  A statement `Explore.Att sys true ⟨Γ, φ⟩`: an
attempt at the judgment `Γ ⊢ φ`.  Its first line, `pst`, is a query: it
shows the moves proposed there and makes none.  Replace it by a move, and go
on.  The last line, `all_goals leave_open`, leaves what is not yet derived
open, with no error, so that the file elaborates at every stage of your
work.  When no goal is left, delete that line and change
`Explore.Att sys true` to `Explore.Der sys`: the statement is then a
derivation.  An exercise that is not a derivation says what to do.

**How to type a line.**

    pst                the moves proposed at goal 0 that apply; none is made
    pst imp            those whose names begin with `imp`
    pst laxElim        a move with its formula left out: made if only one
                       proposed move of that form applies, else each is offered
    pst orElim p _     `_` for any formula
    pst impElim (◯p)   a move written out in full: made where it applies,
                       proposed or not
    pst … at 1         the same at goal 1
    pst where          the attempt so far, drawn; no move is made
    pst_mp A           modus ponens from a hypothesis `A ↠ B`, at the goal `B`

**The thirteen rules.**

    iden           closes a goal that is among the hypotheses
    impIntro       goal `φ ↠ ψ`: leaves `Γ, φ ⊢ ψ`
    andIntro       goal `φ ∧ ψ`: leaves `Γ ⊢ φ` and `Γ ⊢ ψ`
    orIntro1       goal `φ ∨ ψ`: leaves `Γ ⊢ φ`
    orIntro2       goal `φ ∨ ψ`: leaves `Γ ⊢ ψ`
    laxIntro       goal `◯φ`: leaves `Γ ⊢ φ`
    laxElim φ      goal `◯ψ`: leaves `Γ ⊢ ◯φ` and `Γ, φ ⊢ ◯ψ`
    impElim φ      any goal `ψ`: leaves `Γ ⊢ φ ↠ ψ` and `Γ ⊢ φ`
    andElim1 ψ     any goal `φ`: leaves `Γ ⊢ φ ∧ ψ`
    andElim2 φ     any goal `ψ`: leaves `Γ ⊢ φ ∧ ψ`
    orElim φ ψ     any goal `χ`: leaves `Γ ⊢ φ ∨ ψ`, `Γ, φ ⊢ χ` and `Γ, ψ ⊢ χ`
    falsoElim      any goal: leaves `Γ ⊢ ⊥`
    ax .s          closes a goal that is an instance of the schema `s`

**The schemas.**  `std C` is `¬¬C ↠ ◯C`, `¬A` is `A ↠ ⊥`, and `[X | Y] D` is
`(X ↠ D) ↠ ((Y ↠ D) ↠ D)`.  A formula is ∨-free if `∨` does not occur in it,
and flat if neither `∨` nor `◯` does.

    noFail     ¬◯⊥
    orDist     ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)
    split      (A ↠ (φ ∨ ψ)) ↠ ((A ↠ φ) ∨ (A ↠ ψ))      A ∨-free
    linear     [α ↠ β | β ↠ α] D                        α, β flat; D ∨-free
    delay      [◯α ↠ ◯β | (◯α ↠ ◯β) ↠ ◯α] D             α, β flat; D ∨-free
    bounded    (std C ↠ α) ↠ α                          α flat; C ∨-free
    wait       ◯A ↠ [A | std C] D                       A, C, D ∨-free

**The grades.**  ★ a move or two, or reading a message.  ★★ a short
derivation.  ★★★ wants an idea, or a line of Lean that is not a move.

`set_option apply_move.tryThis false` (below) stops the "Try this" that
shows how a line with a formula left out was filled.  Delete the option to
see the fills.
-/
import LaxLogic.PLL.PST.ExploreTest

set_option apply_move.tryThis false
set_option linter.unusedTactic false

open PLLFormula ProofTools PLLND PLLND.PST

-- The lines the tactic suggests write an atom by its name (`p`).  Each atom
-- is declared under that name here, so that a suggested line can be clicked
-- and still parses.
abbrev p : PLLFormula := .prop "p"
abbrev q : PLLFormula := .prop "q"
abbrev r : PLLFormula := .prop "r"

/-! ## Part 1. A first derivation -/

/-! ### Exercise 1.1 (★)

`p ↠ (q ↠ p)`: a hypothesis that is not the newest. -/

example : Explore.Att sys true ⟨[], p ↠ (q ↠ p)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 1.2 (★)

`p ↠ ◯◯p`. -/

example : Explore.Att sys true ⟨[], p ↠ ◯◯p⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 1.3 (★)

A judgment with hypotheses.  The list has the newest first, `[q, p]`; the
goal is shown `p, q ⊢ q ↠ ◯p`.  Where does the antecedent appear after
`impIntro`? -/

example : Explore.Att sys true ⟨[q, p], q ↠ ◯p⟩ := by
  pst
  all_goals leave_open

/-! ## Part 2. The connectives, a query, a pattern -/

/-! ### Exercise 2.1 (★)

`(p ∧ q) ↠ p`.  After `impIntro`, type the move's name alone, `pst andElim1`,
and see how it is filled (delete the option `apply_move.tryThis` above). -/

example : Explore.Att sys true ⟨[], (p ∧ q) ↠ p⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 2.2 (★★)

`(p ∨ q) ↠ (q ∨ p)`.  Which of the three moves offered after `impIntro` must
come first? -/

example : Explore.Att sys true ⟨[], (p ∨ q) ↠ (q ∨ p)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 2.3 (★★)

`((p ↠ q) ∧ (q ↠ r)) ↠ (p ↠ r)`.  At the goal `r` a query offers one move.
After it, the implication `q ↠ r` is a conjunct of a hypothesis, not a
hypothesis: `iden` does not close the goal, and the move that reaches the
conjunct is `andElim2`. -/

example : Explore.Att sys true ⟨[], ((p ↠ q) ∧ (q ↠ r)) ↠ (p ↠ r)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 2.4 (★★)

`(p ↠ ⊥) ↠ (p ↠ q)`: the rule `falsoElim`.  What does a query offer at the
goal `q`, and why? -/

example : Explore.Att sys true ⟨[], (p ↠ ⊥) ↠ (p ↠ q)⟩ := by
  pst
  all_goals leave_open

/-! ## Part 3. The modality -/

/-! ### Exercise 3.1 (★★)

`(◯p ∧ ◯q) ↠ ◯(p ∧ q)`.  `laxElim` twice.  The formulas `◯p` and `◯q` are
conjuncts of a hypothesis: a query at a goal `◯ψ` proposes `laxElim` for
each of them, and `andElim1`, `andElim2` reach them. -/

example : Explore.Att sys true ⟨[], (◯p ∧ ◯q) ↠ ◯(p ∧ q)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 3.2 (★★)

`(p ↠ ◯q) ↠ (◯p ↠ ◯q)`.  Compare with `(p ↠ q) ↠ (◯p ↠ ◯q)` of the
tutorial: which line is not needed here? -/

example : Explore.Att sys true ⟨[], (p ↠ ◯q) ↠ (◯p ↠ ◯q)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 3.3 (★★)

`◯(p ∧ q) ↠ (◯p ∧ ◯q)`.  The hypothesis is used twice. -/

example : Explore.Att sys true ⟨[], ◯(p ∧ q) ↠ (◯p ∧ ◯q)⟩ := by
  pst
  all_goals leave_open

/-! ## Part 4. The schemas, by name -/

/-! ### Exercise 4.1 (★)

`((r ↠ ⊥) ↠ p) ↠ (((⊥ ↠ r) ↠ p) ↠ p)`.  One move.  Of which schema is the
formula an instance, and with which formulas for the schema's letters? -/

example : Explore.Att sys true ⟨[], ((r ↠ ⊥) ↠ p) ↠ (((⊥ ↠ r) ↠ p) ↠ p)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 4.2 (★★)

`◯⊥ ↠ p`: with the schema *noFail*, from `◯⊥` everything follows. -/

example : Explore.Att sys true ⟨[], ◯⊥ ↠ p⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 4.3 (★★)

`◯(p ∨ q) ↠ (◯q ∨ ◯p)`.  It is not an instance of *orDist*: the disjuncts
are the other way round.  Derive `◯p ∨ ◯q` from the schema and take it apart
with `orElim`.  That move is not proposed here: write it out in full. -/

example : Explore.Att sys true ⟨[], ◯(p ∨ q) ↠ (◯q ∨ ◯p)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 4.4 (★★★)

`¬¬(◯p ↠ p)`.  The formula `◯p ↠ p` has no derivation (part 6); its double
negation has one, with *noFail*.  The idea: under the hypothesis
`¬(◯p ↠ p)`, derive `◯p ↠ p` by showing that `◯p` leads to `⊥`. -/

example : Explore.Att sys true ⟨[], ((◯p ↠ p) ↠ ⊥) ↠ ⊥⟩ := by
  pst
  all_goals leave_open

/-! ## Part 5. Scripts and trees

Two things that the exercises of this part use. -/

/-- A script as text, a line of the script to a line. -/
def showScript (ls : Explore.Script sys) : String :=
  "\n".intercalate (ls.map fun l => s!"{l.goal}: {l.move.src}")

/-- The derivation of `(p ↠ q) ↠ (◯p ↠ ◯q)` of the tutorial. -/
def functorP : Explore.Der sys ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  pst impIntro
  pst impIntro
  pst laxElim p
  pst iden
  pst laxIntro
  pst impElim p
  pst iden
  pst iden

/-! ### Exercise 5.1 (★)

Write the derivation of `p ↠ ◯◯p` (the second exercise of part 1) as a
script: a list of lines `⟨0, .impIntro⟩`.  The `#eval` below shows `false`
until the script derives the judgment. -/

def myScript : Explore.Script sys := []

#eval Explore.derives sys ⟨[], p ↠ ◯◯p⟩ myScript

/-! ### Exercise 5.2 (★★)

Walk `functorP` to the leaf `p ↠ q, ◯p, p ⊢ p`.  Click the motions offered
under the view, or type them after the command: `#walk functorP down 0, …`.
How many motions does it take, and what is the address of the leaf? -/

#walk functorP

/-! ### Exercise 5.3 (★★★)

A tactic of the calculus.  Change `closeLax` so that it makes `iden` where
that applies, and otherwise `laxIntro` and then `iden`; where neither
closes the goal it should give no script.  The combinators are
`Explore.Tac.move m` (written `Explore.Tac.move (S := sys) Move.iden`),
`Explore.Tac.orElse t u` and `Explore.Tac.andThen t u`.  The first `#eval`
below shows `false`, and the second `true`, until it is right; then the
other way round. -/

def closeLax : Explore.Tac sys := Explore.Tac.skip

#eval Explore.derives sys ⟨[p], ◯p⟩ ((closeLax ⟨[p], ◯p⟩).getD [])
#eval (closeLax ⟨[p], q⟩).isSome

/-! ## Part 6. A formula with no derivation -/

/-! ### Exercise 6.1 (★)

`(std p ↠ std p) ↠ std p`, with `std p` written out: `¬¬p ↠ ◯p`.  The
formula has the form of the schema *bounded*.  Replace the query by
`pst ax .bounded` and read the message: which side condition fails, and for
which letter of the schema?  (The formula is not valid, and has no
derivation: `not_somehow_substitution`,
`LaxLogic/PLL/Semantics/CircuitSchematic.lean`.) -/

example : Explore.Att sys true
    ⟨[], ((((p ↠ ⊥) ↠ ⊥) ↠ ◯p) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 6.2 (★★)

`(◯p ↠ ◯q) ↠ ◯(p ↠ q)` has no derivation.  Bring the attempt to exactly one
open goal, `◯p ↠ ◯q ⊢ ◯p`, with every other goal closed (`pst where` shows
how many are open).  What does a query offer at that goal? -/

example : Explore.Att sys true ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩ := by
  pst
  all_goals leave_open

/-! ### Exercise 6.3 (★★★)

In Lean, not by moves: state and prove that `(◯p ↠ ◯q) ↠ ◯(p ↠ q)` has no
derivation.  The statement is below, as a comment.  The tests have the two
facts it follows from, `ExploreTest.delay_not_valid` (the formula is not
valid in all circuits) and `ExploreTest.noDer_explorer` (what is not valid
has no derivation); `#check` each, then delete the comment marks and put a
term in place of `_`. -/

-- theorem delayNoDer : IsEmpty (Explore.Der sys ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩) :=
--   _
