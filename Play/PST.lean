/-
# `Play/PST.lean`: the calculus of all circuits, a move at a time

A file for a person who wants to try the calculus `CirND`: natural deduction
for PLL with seven axiom schemas, the logic of all circuits (M. Mendler's
PST without its exclusion axiom).  Claude prepared it (2026-12-18, stage 1 of
the PST campaign) and runs every exercise in the tests
(`LaxLogic/PLL/PST/ExploreTest.lean`); a change to it after its first commit
is recorded (`LaxLogic/PLL/PST/campaign/decisions.md`).  It is in no library:
no `lake build` builds it and nothing imports it.  Build the instance first,
from the root of the repository,

    lake build LaxLogic.PLL.PST.ExploreTactic

then open this file in the editor and type.

`pst` is `apply_move` of proof-tools, fixed to the calculus (declared in
`LaxLogic/PLL/PST/ExploreTactic.lean`).  A goal is an attempt
`Explore.Att sys true ⟨Γ, φ⟩`, shown as `Att sys   Γ ⊢ φ`: derive `φ` from the
hypotheses `Γ`.  In a statement the list `Γ` has the newest hypothesis first;
a goal is shown with the oldest first, so that a new hypothesis appears next
to `⊢`.  A formula is shown with every connective of two places in
parentheses, the outermost aside.  `¬A` is `A ↠ ⊥`.

**How to type a line.**

    pst                the moves proposed at goal 0 that apply; none is made
    pst imp            those whose names begin with `imp`
    pst laxElim        `laxElim` with its formula left out: made if only one
                       proposed move of that form applies, else each is offered
    pst orElim p _     `_` or `?_` for any argument
    pst impElim (◯p)   a move written out in full: made where it applies,
                       proposed or not
    pst … at 1         the same at goal 1
    pst where          the attempt so far, drawn, with goal 0 marked `>`;
                       no move is made
    pst_mp A           modus ponens from a hypothesis `A ↠ B`, at the goal `B`:
                       `impElim A`, then `iden` at `A ↠ B`, and at `A` too
                       where `A` is a hypothesis

Click an offered line to write it in place of yours.  A line that offers
makes no move.  A line that nothing completes is an error, and so is a query
where no proposed move applies.

**The thirteen rules** (the table is
`LaxLogic/PLL/PST/campaign/rule-table.md`).  A move is the name of a rule,
with the formulas that the goal does not give.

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

**The seven schemas.**  `std C` is `¬¬C ↠ ◯C`, and `[X | Y] D` is
`(X ↠ D) ↠ ((Y ↠ D) ↠ D)`.  A formula is ∨-free if `∨` does not occur in it,
and flat if neither `∨` nor `◯` does.

    noFail     ¬◯⊥
    orDist     ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)
    split      (A ↠ (φ ∨ ψ)) ↠ ((A ↠ φ) ∨ (A ↠ ψ))      A ∨-free
    linear     [α ↠ β | β ↠ α] D                        α, β flat; D ∨-free
    delay      [◯α ↠ ◯β | (◯α ↠ ◯β) ↠ ◯α] D             α, β flat; D ∨-free
    wait       ◯A ↠ [A | std C] D                       A, C, D ∨-free
    bounded    (std C ↠ α) ↠ α                          α flat; C ∨-free

**What a query offers.**  `impElim`, `andElim1`, `andElim2`, `orElim` and
`falsoElim` apply at every goal, for every formula, so a query cannot list
the moves that apply.  It lists the moves that the instance proposes and
that apply:

* `iden`, and `ax .s` for a schema the goal is an instance of;
* the introduction rules of the goal's connective;
* what a hypothesis leads to, or a conjunct or a consequent of one: for
  `A ↠ B` at the goal `B`, `impElim A`; for `A ∧ B` at the goal `A`,
  `andElim1 B`, and at the goal `B`, `andElim2 A`; for `A ∨ B`,
  `orElim A B`; for `◯A` at a goal `◯ψ`, `laxElim A`; for `⊥` or `◯⊥` at a
  goal that is not `⊥`, `falsoElim`;
* what a schema gives the goal by one `impElim`: at the goal `⊥`,
  `impElim (◯⊥)` (*noFail*); at a goal `◯A ∨ ◯B`, `impElim (◯(A ∨ B))`
  (*orDist*); at a goal `(A ↠ B) ∨ (A ↠ C)` with `A` ∨-free,
  `impElim (A ↠ (B ∨ C))` (*split*).

So where a query says that no move applies, it is of these that none
applies.  Any move can be typed in full.  A move that leads back to its own
goal (a premise with the same conclusion and no new hypothesis) is offered
only where no other is.

`all_goals leave_open` at the end of an exercise leaves what is not yet
proved open, without an error.  When a proof is done, delete that line and
change `Explore.Att sys true` to `Explore.Der sys`: a derivation `d`, which
`derivation d` carries to a term of the family `CirND`.

`set_option apply_move.tryThis false` (below) stops the "Try this" that
shows how each line was filled.  Delete the option to see the fills.

The calculus has no source, so the exercises are the campaign's choice: the
laws of `◯` of Fairtlough and Mendler 1997, instances of two schemas, two
results of the record (`campaign/record.md` §9, goal 6), and three formulas
that have no derivation (PROVED in the tests, section 3).

Reference derivations: `LaxLogic/PLL/PST/ExploreTest.lean`.  They are not in
this file on purpose.
-/
import LaxLogic.PLL.PST.ExploreTactic

set_option apply_move.tryThis false
set_option linter.unusedTactic false

open PLLFormula ProofTools PLLND PLLND.PST

-- The lines the tactic suggests write an atom by its name (`p`).  Each atom
-- is declared under that name here, so that a suggested line can be clicked
-- and still parses.
abbrev p : PLLFormula := .prop "p"
abbrev q : PLLFormula := .prop "q"
abbrev r : PLLFormula := .prop "r"

/-! ## 1. `◯R`: `p ↠ ◯p` -/

example : Explore.Att sys true ⟨[], p ↠ ◯p⟩ := by
  pst
  all_goals leave_open

/-! ## 2. `◯M`: `◯◯p ↠ ◯p` -/

example : Explore.Att sys true ⟨[], ◯◯p ↠ ◯p⟩ := by
  pst
  all_goals leave_open

/-! ## 3. `◯F`: `(p ↠ q) ↠ (◯p ↠ ◯q)` -/

example : Explore.Att sys true ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  pst
  all_goals leave_open

/-! ## 4. `◯S`: `(◯p ∧ ◯q) ↠ ◯(p ∧ q)` -/

example : Explore.Att sys true ⟨[], (◯p ∧ ◯q) ↠ ◯(p ∧ q)⟩ := by
  pst
  all_goals leave_open

/-! ## 5. Schema *orDist*: `◯(p ∨ q) ↠ (◯p ∨ ◯q)`

An instance of the schema: one move closes it. -/

example : Explore.Att sys true ⟨[], ◯(p ∨ q) ↠ (◯p ∨ ◯q)⟩ := by
  pst
  all_goals leave_open

/-! ## 6. `◯p ↠ ¬¬p`

With the schema *noFail*, `¬◯⊥`: after `impIntro` twice the goal is `⊥`,
where a query offers `impElim p` and `impElim (◯⊥)`. -/

example : Explore.Att sys true ⟨[], ◯p ↠ ((p ↠ ⊥) ↠ ⊥)⟩ := by
  pst
  all_goals leave_open

/-! ## 7. `¬¬p ↠ p ⊢ ◯p ↠ p`

Under the hypothesis that `p` is stable, `◯p` gives `p`. -/

example : Explore.Att sys true ⟨[((p ↠ ⊥) ↠ ⊥) ↠ p], ◯p ↠ p⟩ := by
  pst
  all_goals leave_open

/-! ## 8. Schema *split*: `(p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))`

An instance: `A` is `p`, which is ∨-free. -/

example : Explore.Att sys true ⟨[], (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))⟩ := by
  pst
  all_goals leave_open

/-! ## 9. Not a theorem: *split* at `A := q ∨ r`

The formula has the form of *split*, and `q ∨ r` is not ∨-free.  What should
happen: the query does not offer `ax .split`; typed, `pst ax .split` is
refused, with the message

    the move does not apply to goal 0: the goal is not an instance of split:
    it has the form, and the side condition fails (A ∨-free)

(in one line).  After `pst impIntro` a query offers `orIntro1`, `orIntro2`
and `orElim q r`.  The formula has no derivation: it is not valid in all
circuits (`splitBad_not_valid` in the tests). -/

example : Explore.Att sys true
    ⟨[], ((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))⟩ := by
  pst
  all_goals leave_open

/-! ## 10. Not a theorem: `◯p ↠ p`

What should happen: after `pst impIntro` the goal is `◯p ⊢ p`, and no
proposed move applies.  A query there is an error, so it is not written
below: type `pst impIntro` and then `pst`, and the message will be

    pst: no move applies at goal 0

The rule that would use the hypothesis, `pst laxElim p`, is refused there:
`the move does not apply to goal 0: the goal is not of the form ◯ψ`.  The
formula has no derivation (`somehowImp_not_valid` in the tests). -/

example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
  pst
  all_goals leave_open

/-! ## 11. Not a theorem: `(◯p ↠ ◯q) ↠ ◯(p ↠ q)`

Go as far as the moves go.  What should happen: an attempt can be brought to
one open goal, `◯p ↠ ◯q ⊢ ◯p`, where a query offers `laxIntro` and
`laxElim q`.  That goal has no derivation, and nor has the formula
(`delay_goal_noDer`, `delay_not_valid` in the tests).  At the atoms `a`, `b`
the unit delay refutes it (`unitDelay_refutes`,
`LaxLogic/PLL/Semantics/CircuitsLax.lean`). -/

example : Explore.Att sys true ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩ := by
  pst
  all_goals leave_open

/-! ## To look at a derivation that is built

Name one and walk it.  With `#walk`, a click on an offered motion writes
it.  In a block whose goal is `Walk d`, each line is a motion (`down i`,
`up`, `left`, `right`, `top`, `goal k`) and the goal shows the view there. -/

def d : Explore.Der sys ⟨[], p ↠ ◯p⟩ := by
  pst impIntro
  pst laxIntro
  pst iden

#walk d
#walk d down 0

example : Explore.Walk d := by
  down 0
