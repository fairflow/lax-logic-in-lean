/-
# `Play/PSTTutorial.lean`: the calculus St, a step at a time, with the answers

A tutorial for a person who has not used the calculus St in Lean.  St is
natural deduction for propositional lax logic (PLL) with axiom schemas: the
logic of M. Mendler's Propositional Stabilisation Theory, read over all
circuits.  The tutorial builds derivations a move at a time with the tactic
`pst`, and shows a query, a pattern, an axiom by its name, a script, a
tactic of the calculus, a walk through a finished derivation, and one formula
that has no derivation.  Every step is explained, and the answers are shown.

Claude prepared it (2026-12-18, stage 4 of the PST campaign).  The same road
as a page to read, with exercises, is `LaxLogic/PLL/PST/campaign/tutorial.md`;
the exercises to type in are `Play/PSTExercises.lean`; the reference for the
moves and the messages is `LaxLogic/PLL/PST/campaign/users-guide.md`.  The
steps of this file are the steps pinned in `LaxLogic/PLL/PST/TutorialTest.lean`,
where the build compares each message with what is written here.

This file is in no library: no `lake build` builds it and nothing imports
it.  Build what it imports first, from the root of the repository,

    lake build LaxLogic.PLL.PST.ExploreTest

then open this file in the editor, with the infoview, and put the cursor on
a line of a proof: the infoview shows the goal before the line, and the
message of the line if it has one.

**How to read this file.**  A comment is on the lines above the line it
speaks of.  "Shows" introduces what Lean prints at the line below.  A line
`pst` with nothing after it is a query: it prints the moves that apply and
makes none, so deleting it changes no proof.

**The words.**  A *judgment* is `Γ ⊢ φ`: the formula `φ` from the hypotheses
`Γ`.  A *move* is a rule of the calculus, named, with the formulas that the
goal does not give.  An *attempt* is a derivation some of whose leaves are
judgments still to be derived, the *open goals*; a *derivation* is an attempt
with none.  A *script* is a list of moves, each with the number of the open
goal it is made at.  These are the words of the library `proof-tools`, whose
proof explorer the tactic belongs to.

**The notation.**  `↠` implication, `∧`, `∨`, `◯` the modality, `⊥`.  `¬A`
is `A ↠ ⊥`.  A formula is shown with every connective of two places in
parentheses, the outermost aside.
-/
import LaxLogic.PLL.PST.ExploreTest

set_option linter.unusedTactic false

open PLLFormula ProofTools PLLND PLLND.PST

-- The lines the tactic suggests write an atom by its name (`p`).  Each atom
-- is declared under that name here, so that a suggested line can be clicked
-- and still parses.
abbrev p : PLLFormula := .prop "p"
abbrev q : PLLFormula := .prop "q"
abbrev r : PLLFormula := .prop "r"

/-! ## 1. A first derivation

A statement `Explore.Att sys true ⟨Γ, φ⟩` is an attempt at the judgment
`Γ ⊢ φ` in the calculus (`sys` is its name as a proof system; `true` says
that goals may be left open).  `Γ` is a list, here empty.  The infoview shows
the goal as

    Att sys   ⊢ p ↠ p
-/

example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
  -- A query.  Shows:
  --   pst: at goal 0, 1 move applies; no move is made. Try these:
  --     [apply] pst impIntro
  -- A click on `[apply]` writes the line in place of the query.
  pst
  -- The move: the rule of implication introduction.  The goal becomes
  --   Att sys   p ⊢ p
  -- with the antecedent as a hypothesis.
  pst impIntro
  -- A query again.  Shows `[apply] pst iden`: the goal is a hypothesis.
  pst
  -- `iden` closes the goal, and no goal is left.
  pst iden

/-! `p ↠ ◯p`: one more rule, `laxIntro`, which takes `◯φ` to `φ`.  The query
`pst where` draws the attempt so far. -/

example : Explore.Att sys true ⟨[], p ↠ ◯p⟩ := by
  pst impIntro
  -- Shows `[apply] pst laxIntro`.
  pst
  pst laxIntro
  -- Shows the attempt, a judgment to a line, each with the move made there,
  -- a premise one step in below its conclusion, the open goal marked `?`
  -- and the goal the next line acts on marked `>`:
  --     ⊢ p ↠ ◯p   by impIntro
  --       p ⊢ ◯p   by laxIntro
  --   >     ? p ⊢ p
  --     at 0.0: open goal 0; 1 open in all
  pst where
  pst iden

/-! When a proof is done, state it as `Explore.Der sys ⟨Γ, φ⟩`, a derivation,
and give it a name.  A derivation is a value: it can be drawn, walked, and
carried to the family of rules (section 5). -/

def unitP : Explore.Der sys ⟨[], p ↠ ◯p⟩ := by
  pst impIntro
  pst laxIntro
  pst iden

-- Shows the derivation drawn:
--   ⊢ p ↠ ◯p   by impIntro
--     p ⊢ ◯p   by laxIntro
--       p ⊢ p   by iden
#eval IO.println unitP.render

/-! **The hypotheses.**  In a statement the newest hypothesis is the head of
the list.  A goal is shown with the oldest first, as a sequent is written,
so that a new hypothesis appears next to `⊢`.  The goal below is shown

    Att sys   p, q ⊢ ◯p
-/

example : Explore.Att sys true ⟨[q, p], ◯p⟩ := by
  pst laxIntro
  pst iden

/-! **A move that does not apply** is an error, with the reason.  The line
`pst laxIntro` at the goal `⊢ p ↠ ◯p` is refused with

    the move does not apply to goal 0: the goal is not of the form ◯φ

(Not written as a line below, since this file is to elaborate with no
error.  Type it in place of the first line of the proof above to see it.) -/

/-! ## 2. The connectives, a query, a pattern

`(p ∧ q) ↠ (q ∧ p)`.  `andIntro` leaves two goals.  They are numbered from
0; a line acts on goal 0 unless it ends with `at k`. -/

example : Explore.Att sys true ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
  pst impIntro
  -- Two goals now:
  --   Att sys   p ∧ q ⊢ q
  --   Att sys   p ∧ q ⊢ p
  pst andIntro
  -- A query at goal 0.  Shows `[apply] pst andElim2 p`: the goal `q` is the
  -- second conjunct of a hypothesis, and the move names the other conjunct,
  -- which the goal does not give.
  pst
  -- A pattern: the name of a move with its formulas left out.  The tactic
  -- fills it from the moves that a query would offer.  One fits, so it is
  -- made, and the line as filled is shown:
  --   Try this:
  --     [apply] pst andElim2 p
  pst andElim2
  pst iden
  -- A query with the beginning of a name: the moves whose names begin with
  -- `an`.  Shows `[apply] pst andElim1 q`.
  pst an
  -- A pattern with a hole, `_`, for a formula.
  pst andElim1 _
  pst iden

/-! The same, the second goal first: `at 1`.  The derivation built is the
same tree. -/

def swapP : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
  pst impIntro
  pst andIntro
  pst andElim1 q at 1
  -- Shows, with two goals open:
  --     ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
  --       p ∧ q ⊢ q ∧ p   by andIntro
  --   >     ? p ∧ q ⊢ q
  --         p ∧ q ⊢ p   by andElim1 q
  --           ? p ∧ q ⊢ p ∧ q
  --     at 0.0: open goal 0; 2 open in all
  pst where
  pst iden at 1
  pst andElim2 p
  pst iden

/-! **A hypothesis used twice**: `(p ↠ (p ↠ q)) ↠ (p ↠ q)`.  The rule
`impElim φ` (modus ponens) applies at any goal `ψ`, for any formula `φ`: it
leaves `Γ ⊢ φ ↠ ψ` and `Γ ⊢ φ`.  The goal does not give `φ`, so the move
names it. -/

example : Explore.Att sys true ⟨[], (p ↠ (p ↠ q)) ↠ (p ↠ q)⟩ := by
  pst impIntro
  pst impIntro
  -- The goal is `p ↠ (p ↠ q), p ⊢ q`.  Shows `[apply] pst impElim p`: a
  -- hypothesis ends in `q`, after `p`.
  pst
  -- Two goals:
  --   Att sys   p ↠ (p ↠ q), p ⊢ p ↠ q
  --   Att sys   p ↠ (p ↠ q), p ⊢ p
  pst impElim p
  -- Shows two moves, `pst impIntro` and `pst impElim p`.  The first is the
  -- introduction rule of the goal's connective; it leads back to where we
  -- were.  The second uses the hypothesis.
  pst
  pst impElim p
  pst iden
  pst iden
  pst iden

/-! **What a query offers.**  Five rules apply at every goal, for every
formula: `impElim`, `andElim1`, `andElim2`, `orElim`, `falsoElim`.  So a
query cannot list the moves that apply.  It lists the moves that the
instance *proposes* and that apply: what closes the goal, the introduction
rule of its connective, what a hypothesis leads to, and what one of three
schemas gives (the user's guide has the list).  Any move can be typed in
full, proposed or not. -/

example : Explore.Att sys true ⟨[p ∨ q], q ∨ p⟩ := by
  -- Shows three moves: `pst orIntro1`, `pst orIntro2`, `pst orElim p q`.
  pst
  -- Shows the two whose names begin with `orI`.
  pst orI
  -- A pattern that no proposed move fits is an error:
  --   pst: no candidate move of this form applies at goal 0; write its
  --   arguments out, or `pst` alone to see the moves that apply
  -- (in one line).  `pst impElim` is one here: `impElim p` applies, as it
  -- does everywhere, and is not proposed.
  pst orElim p q
  pst iden
  pst orIntro2
  pst iden
  pst orIntro1
  pst iden

/-! ## 3. The modality

Two rules.  `laxIntro`, at a goal `◯φ`, leaves `Γ ⊢ φ`.  `laxElim φ`, at a
goal `◯ψ`, leaves `Γ ⊢ ◯φ` and `Γ, φ ⊢ ◯ψ`: to derive `◯ψ`, a formula `◯φ`
that is derivable may be used as `φ`.  The rule asks that the goal begin
with `◯`. -/

example : Explore.Att sys true ⟨[], ◯◯p ↠ ◯p⟩ := by
  pst impIntro
  -- Shows `pst laxIntro` and `pst laxElim (◯p)`.  `laxIntro` would leave
  -- `◯◯p ⊢ p`, which has no derivation: a rule that applies is not always a
  -- rule to make.
  pst
  -- Two goals:
  --   Att sys   ◯◯p ⊢ ◯◯p
  --   Att sys   ◯◯p, ◯p ⊢ ◯p
  pst laxElim (◯p)
  pst iden
  pst iden

/-! `(p ↠ q) ↠ (◯p ↠ ◯q)`: with `p ↠ q`, what holds of `p` after a delay
holds of `q` after it. -/

def functorP : Explore.Der sys ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  pst impIntro
  pst impIntro
  -- A pattern: one proposed move of this form applies, `laxElim p`.
  pst laxElim
  pst iden
  pst laxIntro
  -- Shows:
  --     ⊢ (p ↠ q) ↠ (◯p ↠ ◯q)   by impIntro
  --       p ↠ q ⊢ ◯p ↠ ◯q   by impIntro
  --         p ↠ q, ◯p ⊢ ◯q   by laxElim p
  --           p ↠ q, ◯p ⊢ ◯p   by iden
  --           p ↠ q, ◯p, p ⊢ ◯q   by laxIntro
  --   >         ? p ↠ q, ◯p, p ⊢ q
  --     at 0.0.1.0: open goal 0; 1 open in all
  pst where
  pst impElim p
  pst iden
  pst iden

/-! **What `◯p ↠ p` asks for.**  After `impIntro` the goal is `◯p ⊢ p`.
The only rule that uses a hypothesis `◯p` is `laxElim`, and it asks for a
goal `◯ψ`.  So at this goal:

* a query is an error, `pst: no move applies at goal 0`: no proposed move
  applies;
* `pst laxElim p` is refused: `the move does not apply to goal 0: the goal
  is not of the form ◯ψ`.

Neither line is written below, since this file is to elaborate with no
error: type them after `pst impIntro`.  Section 6 comes back to this
formula. -/

example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
  pst impIntro
  all_goals leave_open

/-! ## 4. The schemas, by name

The move `ax .s` closes a goal that is an instance of the schema `s`,
whatever the hypotheses.  The schemas, with what each says of the executions
of a circuit (a *bound* of a formula is what witnesses it: delays, pairs,
choices and functions, by recursion on the formula):

    noFail    ¬◯⊥                                   no bound serves ⊥, after any delay
    orDist    ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)                  a bound of ◯(φ ∨ ψ) names a disjunct
    split     (A ↠ (φ ∨ ψ)) ↠ ((A ↠ φ) ∨ (A ↠ ψ))   A ∨-free: a disjunction that follows
                                                    from A is decided in advance
    linear    [α ↠ β | β ↠ α] D                     α, β flat; D ∨-free: in one execution,
                                                    of α and β one is true no later
                                                    than the other
    delay     [◯α ↠ ◯β | (◯α ↠ ◯β) ↠ ◯α] D          α, β flat; D ∨-free: β stabilises a
                                                    bounded time after α, or the delays
                                                    between them grow without bound
    bounded   (std C ↠ α) ↠ α                       α flat; C ∨-free: in one execution,
                                                    what stabilises does so within a bound
    wait      ◯A ↠ [A | std C] D                    A, C, D ∨-free: a seventh name,
                                                    derivable from bounded

where `std C` is `¬¬C ↠ ◯C`, `[X | Y] D` is `(X ↠ D) ↠ ((Y ↠ D) ↠ D)`, a
formula is ∨-free if `∨` does not occur in it, and flat if neither `∨` nor
`◯` does. -/

example : Explore.Att sys true ⟨[], ◯(p ∨ q) ↠ (◯p ∨ ◯q)⟩ := by
  -- Shows `pst ax .orDist` and `pst impIntro`: the goal is an instance of a
  -- schema, and it is an implication.
  pst
  -- A pattern: the name of the schema left out.
  pst ax

/-! An instance of each of the others.  The side conditions hold: an atom is
flat. -/

example : Explore.Der sys ⟨[], ◯⊥ ↠ ⊥⟩ := by
  pst ax .noFail

example : Explore.Der sys ⟨[], (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))⟩ := by
  pst ax .split

example : Explore.Der sys ⟨[], ((p ↠ q) ↠ r) ↠ (((q ↠ p) ↠ r) ↠ r)⟩ := by
  pst ax .linear

example : Explore.Der sys ⟨[], ((◯p ↠ ◯q) ↠ r) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r)⟩ := by
  pst ax .delay

example : Explore.Der sys ⟨[], ((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ p) ↠ p⟩ := by
  pst ax .bounded

example :
    Explore.Der sys ⟨[], ◯p ↠ ((p ↠ r) ↠ (((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ r) ↠ r))⟩ := by
  pst ax .wait

/-! **A refusal of `ax` says which of two things failed.**  At the goal
`⊢ p ↠ ◯p`, `pst ax .orDist` is refused with

    the move does not apply to goal 0: the goal is not an instance of
    orDist: it is not of the form ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)

At the goal `⊢ ((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))`, which
has the form of *split* with `A := q ∨ r`, `pst ax .split` is refused with

    the move does not apply to goal 0: the goal is not an instance of
    split: it has the form, and the side condition fails (A ∨-free)

(each message in one line).  The side conditions are part of the logic: the
second formula is not valid, and has no derivation.

**A schema inside a derivation**: `◯p ↠ ¬¬p`.  A schema is used as any
derivable implication is, by `impElim`. -/

example : Explore.Att sys true ⟨[], ◯p ↠ ((p ↠ ⊥) ↠ ⊥)⟩ := by
  pst impIntro
  pst impIntro
  -- The goal is `◯p, p ↠ ⊥ ⊢ ⊥`.  Shows `pst impElim p` and
  -- `pst impElim (◯⊥)`.  The first is from the hypothesis `p ↠ ⊥`; it leaves
  -- `⊢ p`, which the hypotheses do not give.  The second is from the schema
  -- *noFail*, `◯⊥ ↠ ⊥`: the query proposes it at every goal `⊥`.
  pst
  pst impElim (◯⊥)
  pst ax .noFail
  -- The goal is `◯p, p ↠ ⊥ ⊢ ◯⊥`: a goal `◯ψ`, where `◯p` can be used.
  pst laxElim p
  pst iden
  pst laxIntro
  pst impElim p
  pst iden
  pst iden

/-! ## 5. Scripts and trees

**A script.**  The moves of a derivation, in order, each with the number of
the open goal it is made at: `⟨k, m⟩`.  `d.script` is the script of `d`; it
is read off the tree, from the left, so every line of the script of a
derivation is at goal 0, whatever the order its lines were typed in. -/

/-- A script as text, a line of the script to a line. -/
def showScript (ls : Explore.Script sys) : String :=
  "\n".intercalate (ls.map fun l => s!"{l.goal}: {l.move.src}")

-- Shows:
--   0: impIntro
--   0: andIntro
--   0: andElim2 p
--   0: iden
--   0: andElim1 q
--   0: iden
#eval IO.println (showScript swapP.script)

/-- The script of `swapP`, written out. -/
def swapScript : Explore.Script sys :=
  [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .andElim2 p⟩, ⟨0, .iden⟩, ⟨0, .andElim1 q⟩, ⟨0, .iden⟩]

example : swapP.script = swapScript := rfl

-- `derives`: no line fails and no goal is left.  Shows `true`.
#eval Explore.derives sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ swapScript

-- The lines as `swapP` was typed, two of them at goal 1.  Shows `true`.
#eval Explore.derives sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩
  [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨1, .andElim1 q⟩, ⟨1, .iden⟩, ⟨0, .andElim2 p⟩, ⟨0, .iden⟩]

/-! **A script replayed.**  In the editor, `apply_script` makes the lines of
a script.  With no tactic, `Der.ofScript` gives the derivation of a script
that `derives` accepts; the kernel runs the script to check the proof of
that. -/

example : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
  apply_script swapScript

def swapAgain : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ :=
  Explore.Der.ofScript _ swapScript (by decide +kernel)

-- A script that stops early leaves an attempt.  Shows:
--   ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
--     p ∧ q ⊢ q ∧ p   by andIntro
--       p ∧ q ⊢ q   by andElim2 p
--         ? p ∧ q ⊢ p ∧ q
--       ? p ∧ q ⊢ p
#eval IO.println (Explore.run sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ (swapScript.take 3)).att.render

-- A script with a line that fails: the number of the line, from 0, and the
-- reason.  Shows:
--   some (2, "the move does not apply to goal 0: the goal is not among the hypotheses")
#eval (Explore.run sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩
  [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .iden⟩]).failed

/-! **The derivation as a term of the family.**  The calculus is the
inductive family `CirND Γ φ`, one constructor for each rule
(`LaxLogic/PLL/PST/Statements.lean`).  `derivation d` is the term of the
family that `d` stands for, and `toDer` goes back; each way round is the
identity (`mapOut_toDer`, `toDer_mapOut`).  So what the tactic builds is a
derivation of the calculus, and can be used wherever the mathematics has
one. -/

-- Shows:  @derivation : {j : CirJ} → Explore.Der sys j → CirND j.hyps j.concl
#check @derivation

-- The term, written with the constructors: `.head _` is the newest hypothesis.
example : derivation unitP = .impIntro (.laxIntro (.iden (.head _))) := rfl

example : toDer (derivation unitP) = unitP := toDer_mapOut unitP

/-! **A tree of moves** keeps the moves and the shape of a derivation, and
nothing else: `d.cert`. -/

-- Shows:
--   impIntro
--        ↦ andIntro
--            ↦ andElim2 p
--                ↦ iden
--            ↦ andElim1 q
--                ↦ iden
#eval IO.println (swapP.cert.drawWith (fun _ => "") Move.src)

/-! **A tactic of the calculus** is a program that gives a script for a
judgment, or nothing (`Explore.Tac sys`).  Two are declared with the
calculus.  `introAll n` makes `impIntro` and `andIntro` at every goal they
leave, at most `n` deep.  `modusPonens φ`, at a goal `ψ` with `φ ↠ ψ` among
the hypotheses, makes `impElim φ`, then `iden` at the implication, and at
`φ` too where `φ` is a hypothesis.  A script that a tactic gives is checked
like any other. -/

-- Shows two lines, `0: impIntro` and `0: impIntro`.
#eval IO.println (showScript ((introAll 5 ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩).getD []))

-- Shows three lines: `0: impElim p`, `0: iden`, `0: iden`.
#eval IO.println (showScript ((modusPonens p ⟨[p, p ↠ q], q⟩).getD []))

-- `apply_script` takes the script as a closed term, so the judgment is
-- written out again for the tactic of the calculus.  `pst_mp p` makes the
-- lines of `modusPonens p` at the goal in front of it.
example : Explore.Att sys true ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  apply_script (introAll 5 ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩).getD []
  -- The goal is now `p ↠ q, ◯p ⊢ ◯q`.
  pst laxElim p
  pst iden
  pst laxIntro
  pst_mp p

/-! **A walk.**  `#walk d` shows a derivation at its root: the focus, marked
`>`, with its move, and the premises of the focus, numbered.  Under it the
motions that can be made from there are offered; a click writes one after
the command.  The motions: `down i`, `up`, `left`, `right`, `top`, and
`goal k` for open goal `k` of an attempt. -/

-- Shows:
--   > ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
--       0: p ∧ q ⊢ q ∧ p   by andIntro   [closed]
--     at the root: 1 premise; no open goals
-- and, as a second message, `Motions from here:` with `[apply] down 0`.
#walk swapP

-- Shows the nodes from the root to the focus, then its premises:
--     ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
--       p ∧ q ⊢ q ∧ p   by andIntro
--   >     p ∧ q ⊢ p   by andElim1 q
--           0: p ∧ q ⊢ p ∧ q   by iden   [closed]
--     at 0.1: 1 premise; no open goals
#walk swapP down 0, down 1

-- The same walk as a block: each line is a motion, and the infoview shows
-- the view at the editor's cursor.
example : Explore.Walk swapP := by
  down 0
  down 1
  top

/-! ## 6. A formula with no derivation

`◯p ↠ p` is not a theorem of St.  Natural deduction does not show that by
refusing: five rules apply at every goal, so an attempt can always go on.
What the explorer shows is an attempt that comes back to a goal it has had. -/

example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
  pst impIntro
  -- No proposed move applies here (section 3).  A move typed in full does:
  pst impElim (◯p)
  pst iden at 1
  -- Shows the attempt.  The goal left is the root's formula, now under the
  -- hypothesis `◯p`; `impIntro` there gives `◯p, ◯p ⊢ p`, the goal of two
  -- lines before with its hypothesis twice.  Nothing was gained.
  --     ⊢ ◯p ↠ p   by impIntro
  --       ◯p ⊢ p   by impElim (◯p)
  --   >     ? ◯p ⊢ ◯p ↠ p
  --         ◯p ⊢ ◯p   by iden
  --     at 0.0: open goal 0; 1 open in all
  pst where
  all_goals leave_open

/-! That no attempt can be finished is a theorem, and it is not found by a
search.  It is proved from the semantics: the calculus derives only formulas
that are valid in all circuits (soundness), and `◯p ↠ p` is not valid.  In a
circuit, `p` says that a signal is stable now, and `◯p` that it is stable
after a delay that does not depend on the execution. -/

-- Shows:
--   ExploreTest.somehowImp_not_valid : ¬Circuits.UnboundedValid (◯Examples.p ↠ Examples.p)
-- `UnboundedValid` is validity in all circuits, and `Examples.p` is the atom
-- of the tests, the same formula as `p` here.
#check @ExploreTest.somehowImp_not_valid

-- Shows:
--   @ExploreTest.noDer_explorer : ∀ {φ : PLLFormula},
--     ¬Circuits.UnboundedValid φ → IsEmpty (Explore.Der sys (ExploreTest.thm φ))
-- where `ExploreTest.thm φ` is the judgment `⟨[], φ⟩`.
#check @ExploreTest.noDer_explorer

/-- `◯p ↠ p` has no derivation. -/
theorem noDer_somehowImp : IsEmpty (Explore.Der sys ⟨[], ◯p ↠ p⟩) :=
  ExploreTest.noDer_explorer ExploreTest.somehowImp_not_valid

-- Shows the axioms of Lean that the proof depends on:
--   'noDer_somehowImp' depends on axioms: [propext, Classical.choice, Quot.sound]
-- The semantics of circuits is classical.
#print axioms noDer_somehowImp

/-! **Where to go from here.**  The exercises, graded, are
`Play/PSTExercises.lean`, with the page
`LaxLogic/PLL/PST/campaign/tutorial.md` beside them.  The exercises of stage
1, with three more formulas that have no derivation, are `Play/PST.lean`.
The reference for the tactic is `LaxLogic/PLL/PST/campaign/users-guide.md`. -/
