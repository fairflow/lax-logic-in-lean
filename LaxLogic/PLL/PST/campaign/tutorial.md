# The calculus St: a tutorial, with graded exercises

Written 2026-12-18, at stage 4 (Explore) of the PST campaign.

St is a proof calculus for a logic of digital circuits. This page teaches
it in the Lean editor, a rule at a time, through worked steps and twenty
exercises in six parts. It takes an afternoon. No knowledge of Lean is
needed for parts 1 to 4; parts 5 and 6 use a few lines of Lean that are not
moves of the calculus.

**The logic.** Propositional lax logic (PLL) is intuitionistic
propositional logic with one modality, `◯` (Fairtlough and Mendler,
*Propositional lax logic*, Information and Computation 137, 1997). The
formula `◯φ` says that `φ` holds under some constraint, which the formula
does not name. The laws of the modality are `φ ↠ ◯φ`, `◯◯φ ↠ ◯φ` and
`(φ ↠ ψ) ↠ (◯φ ↠ ◯ψ)`; all three are derived on this page.

**The reading.** Read a formula as a statement about the signals of a
circuit. An atom says that a signal is stable at a value. The constraint of
`◯φ` is a constraint on time: `◯φ` says that `φ` holds after a bounded
delay. So `p ↠ ◯q` is a bounded response: there is a delay `d` such that, in
every execution, whenever `p` has become stable, `q` is stable `d` later.
The delay is chosen before the execution. A formula is *valid* if one
choice of delays (a *stabilisation bound*) serves it in every execution of
every circuit. This is the reading of the Propositional Stabilisation
Theory of M. Mendler (*Characterising combinational timing analyses in
intuitionistic modal logic*, Logic Journal of the IGPL 8, 2000), where an
atom is one of the statements `a = 1`, `a = 0` about a signal `a`. Here an
atom is any such statement, and which one is not fixed.

**The calculus.** St is PLL with six axiom schemas, each with a restriction
on the formulas that may be put for some of its letters (part 4). Its
theorems are the valid formulas. In Lean, `StD Γ φ` is derivability in St
from a set `Γ` of hypotheses and `UnboundedValid φ` is validity:

<!-- lean: stComplete -->

    stComplete : ∀ (φ : PLLFormula), StD ∅ φ ↔ UnboundedValid φ

<!-- lean: stComplete.axioms -->

    'PLLND.PST.stComplete' depends on axioms: [propext, Classical.choice, Quot.sound]

The tactic of this page builds derivations in a family of rules, `CirND`:
natural deduction for PLL, twelve rules, and a thirteenth rule `ax` that
asserts an instance of a schema by the schema's name. The family has a
seventh name, *wait*, for a schema that is derivable from the six (part 4).
It derives what St derives (`CirD` is St with the seventh schema):

<!-- lean: cirNDIff -->

    cirNDIff : ∀ (Γ : List PLLFormula) (φ : PLLFormula), Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ

<!-- lean: cirNDIff.axioms -->

    'PLLND.PST.cirNDIff' depends on axioms: [propext]

<!-- lean: sixSchemas -->

    sixSchemas : ∀ (Γ : Set PLLFormula) (φ : PLLFormula), StD Γ φ ↔ CirD Γ φ

<!-- lean: sixSchemas.axioms -->

    'PLLND.PST.sixSchemas' depends on axioms: [propext]

**What is checked.** Every block of this page that shows what Lean prints
(a goal, a message, a derivation drawn, a statement, the axioms of a
theorem) is a *pin*: a test of the module `LaxLogic/PLL/PST/TutorialTest.lean`,
of the library `PSTExplore`, whose build fails when what Lean prints changes.
The blocks were written into the page from that module by
`scripts/pst-tutorial-pins.py write`, not typed, and

<!-- display -->

    (cd ~/Lean/Sources/lax-logic-in-lean && python3 -I scripts/pst-tutorial-pins.py check)

fails when a block differs from its pin. The same command checks that every
block of Lean that the page shows as typed is, line for line, in that
module, and that the exercises of the page, of the module and of the file
of exercises are the same twenty, with the same judgments. Where the page
says that a theorem is proved, the line under the statement is what
`#print axioms` printed for it: the axioms of Lean that the proof depends
on. A statement with such a line has a proof that Lean's kernel has checked.

Not checked: the prose. What it says about how a derivation goes, about
which moves a query proposes and why, and about circuits, is a reading of
the Lean files and of the paper. The few blocks in the page's own wording
(the rules in brief, the schemas' side conditions) are not checked either.

## 0. Before you start

Build the tactic and the tests, then open the file of exercises in the
editor, with the infoview:

<!-- display -->

    (cd ~/Lean/Sources/lax-logic-in-lean && lake build PSTExplore)

| file | what it is |
|---|---|
| `Play/PSTExercises.lean` | the twenty exercises, each with its goal stated and its proof left to you |
| `Play/PSTTutorial.lean` | the worked steps of this page as a file to step through, with the answers in comments |
| `LaxLogic/PLL/PST/TutorialTest.lean` | the pins, and a solution of each exercise (`ex1_1` to `ex6_3`) |
| `LaxLogic/PLL/PST/campaign/users-guide.md` | the reference: every move, every line of the tactic, every message |

The grades:

| grade | what it asks |
|---|---|
| ★ | a move or two, or reading a message |
| ★★ | a short derivation |
| ★★★ | wants an idea, or a line of Lean that is not a move |

**Words.** A *judgment* is `Γ ⊢ φ`: the formula `φ` from the list of
hypotheses `Γ`. A *move* is a rule of the calculus, named, with the formulas
that the goal does not give. An *attempt* is a derivation some of whose
leaves are judgments still to be derived, its *open goals*; a *derivation*
is an attempt with none. A *script* is a list of moves, each with the number
of the open goal it is made at. A *query* is a line of the tactic that shows
something and makes no move. These are the words of the library
`proof-tools`, whose proof explorer the tactic `pst` belongs to.

**Notation.** `↠` is implication, `◯` the modality, `⊥` falsity; `¬A` is
`A ↠ ⊥`. A formula is shown with every connective of two places in
parentheses, the outermost aside. In a file that uses the tactic the atoms
are declared under their own names, `p`, `q`, `r`.

**The rules in brief** (the user's guide has the table):

<!-- display -->

    iden           closes a goal that is among the hypotheses
    impIntro       goal φ ↠ ψ: leaves Γ, φ ⊢ ψ
    andIntro       goal φ ∧ ψ: leaves Γ ⊢ φ and Γ ⊢ ψ
    orIntro1       goal φ ∨ ψ: leaves Γ ⊢ φ
    orIntro2       goal φ ∨ ψ: leaves Γ ⊢ ψ
    laxIntro       goal ◯φ: leaves Γ ⊢ φ
    laxElim φ      goal ◯ψ: leaves Γ ⊢ ◯φ and Γ, φ ⊢ ◯ψ
    impElim φ      any goal ψ: leaves Γ ⊢ φ ↠ ψ and Γ ⊢ φ
    andElim1 ψ     any goal φ: leaves Γ ⊢ φ ∧ ψ
    andElim2 φ     any goal ψ: leaves Γ ⊢ φ ∧ ψ
    orElim φ ψ     any goal χ: leaves Γ ⊢ φ ∨ ψ, then Γ, φ ⊢ χ and Γ, ψ ⊢ χ
    falsoElim      any goal: leaves Γ ⊢ ⊥
    ax .s          closes a goal that is an instance of the schema s

## Part 1. A first derivation

A statement `Explore.Att sys true ⟨Γ, φ⟩` is an attempt at the judgment
`Γ ⊢ φ`. Here `sys` is the calculus as a proof system, `true` says that
goals may be left open, and `Γ` is a list, at first empty. Type:

<!-- input -->

    example : Explore.Att sys true ⟨[], p ↠ p⟩ := by
      pst
      pst impIntro
      pst
      pst iden

With the editor's cursor on the first line of the proof, the infoview shows
the goal:

<!-- lean: first#3 -->

    ⊢ Att sys   ⊢ p ↠ p

The first `⊢` is Lean's own. After `Att sys` comes the judgment: no
hypotheses, and the formula to derive. The line `pst`, with nothing after
it, is a query. It prints the moves that apply, and makes none:

<!-- lean: first#1 -->

    pst: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pst impIntro

A click on `[apply]` writes the line in place of the query. The move
`impIntro` is the rule of implication introduction: the antecedent becomes
a hypothesis. After it the goal is

<!-- lean: first#4 -->

    ⊢ Att sys   p ⊢ p

and the second query prints

<!-- lean: first#2 -->

    pst: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pst iden

The move `iden` closes a goal that is among the hypotheses. No goal is
left, and the proof is done.

**The modality, once.** The rule `laxIntro` takes a goal `◯φ` to `φ`: what
holds now holds after a delay.

<!-- input -->

    example : Explore.Att sys true ⟨[], p ↠ ◯p⟩ := by
      pst impIntro
      pst
      pst laxIntro
      pst where
      pst iden

The query `pst where` draws the attempt so far. A judgment is on a line
with the move made there; the premises of a move are one step in, below its
conclusion. An open goal is marked `?`, and the goal that the next line
acts on is marked `>`. The last line gives that goal's address (the numbers
of the premises from the root) and how many goals are open:

<!-- lean: unit#2 -->

      ⊢ p ↠ ◯p   by impIntro
        p ⊢ ◯p   by laxIntro
    >     ? p ⊢ p
      at 0.0: open goal 0; 1 open in all

**A derivation with a name.** When no goal is left, the statement can be
`Explore.Der sys ⟨Γ, φ⟩`, a derivation. Give it a name: a derivation is a
value, which can be drawn, walked and carried to the mathematics (part 5).

<!-- input -->

    def unitP : Explore.Der sys ⟨[], p ↠ ◯p⟩ := by
      pst impIntro
      pst laxIntro
      pst iden

    #eval IO.println unitP.render

<!-- lean: unit.render -->

    ⊢ p ↠ ◯p   by impIntro
      p ⊢ ◯p   by laxIntro
        p ⊢ p   by iden

**The hypotheses.** In a statement the newest hypothesis is the head of the
list. A goal is shown with the oldest first, as a sequent is written, so
that a new hypothesis appears next to `⊢`. The statement

<!-- input -->

    example : Explore.Att sys true ⟨[q, p], ◯p⟩ := by

is shown as

<!-- lean: hyps -->

    ⊢ Att sys   p, q ⊢ ◯p

**A move that does not apply** is an error at its line, with the reason.
At the goal `⊢ p ↠ ◯p`, the line `pst laxIntro` gives

<!-- lean: refused -->

    error: the move does not apply to goal 0: the goal is not of the form ◯φ

### Exercises

<!-- lean: exercises.1 -->

    1.1   ⊢ p ↠ (q ↠ p)
    1.2   ⊢ p ↠ ◯◯p
    1.3   p, q ⊢ q ↠ ◯p

**Exercise 1.1** (★). A hypothesis that is not the newest.

**Exercise 1.2** (★). `laxIntro` twice.

**Exercise 1.3** (★). The statement has hypotheses: in the file it is
written `⟨[q, p], q ↠ ◯p⟩`. Where does the antecedent appear after
`impIntro`?

## Part 2. The connectives, a query, a pattern

**Conjunction.** `andIntro` leaves two goals. The goals are numbered from
0, and a line acts on goal 0 unless it ends with `at k`.

<!-- input -->

    example : Explore.Att sys true ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
      pst impIntro
      pst andIntro
      pst
      pst andElim2
      pst iden
      pst an
      pst andElim1 _
      pst iden

After `pst andIntro` the infoview shows both goals:

<!-- lean: swap#5 -->

    ⊢ Att sys   p ∧ q ⊢ q

    ⊢ Att sys   p ∧ q ⊢ p

The query at goal 0 prints

<!-- lean: swap#1 -->

    pst: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pst andElim2 p

The goal `q` is the second conjunct of a hypothesis. The rule `andElim2`
derives `q` from `p ∧ q`; the move names the other conjunct, `p`, because
the goal does not give it.

**A pattern** is the name of a move with its formulas left out, or with `_`
in place of one. The tactic fills it from the moves that a query would
print. If exactly one fits, it is made, and the line as filled is shown
(a click writes it in place of the pattern):

<!-- lean: swap#2 -->

    Try this:
      [apply] pst andElim2 p

If several fit, each is offered and none is made. The line `pst an` is a
query for the moves whose names begin with `an`:

<!-- lean: swap#3 -->

    pst: at goal 0, 1 move whose name begins with `an` applies; no move is made. Try these:
      [apply] pst andElim1 q

and `pst andElim1 _` is a pattern with a hole, filled to

<!-- lean: swap#4 -->

    Try this:
      [apply] pst andElim1 q

**Another goal first: `at k`.** The same derivation, the second goal before
the first:

<!-- input -->

    def swapP : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
      pst impIntro
      pst andIntro
      pst andElim1 q at 1
      pst iden at 1
      pst andElim2 p
      pst iden

After the third line, `pst where` shows two open goals:

<!-- lean: swap.at -->

      ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
        p ∧ q ⊢ q ∧ p   by andIntro
    >     ? p ∧ q ⊢ q
          p ∧ q ⊢ p   by andElim1 q
            ? p ∧ q ⊢ p ∧ q
      at 0.0: open goal 0; 2 open in all

**Implication, and a hypothesis used twice.** The rule `impElim φ` is modus
ponens. It applies at any goal `ψ`, for any formula `φ`, and leaves
`Γ ⊢ φ ↠ ψ` and `Γ ⊢ φ`. The goal does not give `φ`, so the move names it.

<!-- input -->

    example : Explore.Att sys true ⟨[], (p ↠ (p ↠ q)) ↠ (p ↠ q)⟩ := by
      pst impIntro
      pst impIntro
      pst
      pst impElim p
      pst
      pst impElim p
      pst iden
      pst iden
      pst iden

At the goal `p ↠ (p ↠ q), p ⊢ q` the first query prints one move, because a
hypothesis ends in `q`, after `p`:

<!-- lean: twice#1 -->

    pst: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pst impElim p

The move leaves two goals:

<!-- lean: twice#3 -->

    ⊢ Att sys   p ↠ (p ↠ q), p ⊢ p ↠ q

    ⊢ Att sys   p ↠ (p ↠ q), p ⊢ p

and at the first of them the second query prints two moves:

<!-- lean: twice#2 -->

    pst: at goal 0, 2 moves apply; no move is made. Try these:
      [apply] pst impIntro
      [apply] pst impElim p

`impIntro` is the introduction rule of the goal's connective. It is always
proposed at an implication. Here it leads back to the goal before, with `p`
a second time among the hypotheses. `impElim p` uses the hypothesis
`p ↠ (p ↠ q)` a second time.

**Disjunction, and what a query proposes.**

<!-- input -->

    example : Explore.Att sys true ⟨[p ∨ q], q ∨ p⟩ := by
      pst
      pst orI

<!-- lean: or.query#1 -->

    pst: at goal 0, 3 moves apply; no move is made. Try these:
      [apply] pst orIntro1
      [apply] pst orIntro2
      [apply] pst orElim p q

<!-- lean: or.query#2 -->

    pst: at goal 0, 2 moves whose names begin with `orI` apply; no move is made. Try these:
      [apply] pst orIntro1
      [apply] pst orIntro2

Five of the thirteen rules apply at every goal, for every formula:
`impElim`, `andElim1`, `andElim2`, `orElim`, `falsoElim`. So a query cannot
list the moves that apply: they are infinitely many. It lists the moves
that the instance *proposes* and that apply:

* `iden`, and `ax .s` for each schema the goal is an instance of;
* the introduction rule of the goal's connective;
* what a hypothesis leads to, or a conjunct or the consequent of one: for
  `A ↠ B` at the goal `B`, `impElim A`; for `A ∧ B` at the goal `A`,
  `andElim1 B`, and at the goal `B`, `andElim2 A`; for `A ∨ B`,
  `orElim A B`; for `◯A` at a goal `◯ψ`, `laxElim A`; for `⊥` or `◯⊥` at a
  goal that is not `⊥`, `falsoElim`;
* what one of three schemas gives the goal by one `impElim` (part 4).

Any move can be typed in full, proposed or not. A pattern is matched
against the proposed moves only: at the goal above `impElim p` applies, as
it does everywhere, and `pst impElim` is an error:

<!-- lean: pattern.none -->

    error: pst: no candidate move of this form applies at goal 0; write its arguments out, or `pst` alone to see the moves that apply

### Exercises

<!-- lean: exercises.2 -->

    2.1   ⊢ (p ∧ q) ↠ p
    2.2   ⊢ (p ∨ q) ↠ (q ∨ p)
    2.3   ⊢ ((p ↠ q) ∧ (q ↠ r)) ↠ (p ↠ r)
    2.4   ⊢ (p ↠ ⊥) ↠ (p ↠ q)

**Exercise 2.1** (★). After `impIntro`, type the pattern `pst andElim1` and
see how it is filled.

**Exercise 2.2** (★★). Three moves are offered after `impIntro` (they are
shown above). Which must come first?

**Exercise 2.3** (★★). At the goal `r` a query prints one move. After it,
`q ↠ r` is a conjunct of a hypothesis and not a hypothesis, so `iden` does
not close the goal.

**Exercise 2.4** (★★). The rule `falsoElim`. What does a query print at the
goal `q`, and why?

## Part 3. The modality

Two rules. `laxIntro`, at a goal `◯φ`, leaves `Γ ⊢ φ`. `laxElim φ`, at a
goal `◯ψ`, leaves `Γ ⊢ ◯φ` and `Γ, φ ⊢ ◯ψ`: on the way to `◯ψ`, a formula
`◯φ` that is derivable may be used as `φ`. In the reading: to show that `ψ`
holds after a bounded delay, one may wait for the delay of `φ` first. The
rule asks that the goal begin with `◯`.

<!-- input -->

    example : Explore.Att sys true ⟨[], ◯◯p ↠ ◯p⟩ := by
      pst impIntro
      pst
      pst laxElim (◯p)
      pst iden
      pst iden

The query prints two moves:

<!-- lean: mult#1 -->

    pst: at goal 0, 2 moves apply; no move is made. Try these:
      [apply] pst laxIntro
      [apply] pst laxElim (◯p)

`laxIntro` would leave `◯◯p ⊢ p`. A move that applies is not always a move
to make. `laxElim (◯p)` leaves

<!-- lean: mult#2 -->

    ⊢ Att sys   ◯◯p ⊢ ◯◯p

    ⊢ Att sys   ◯◯p, ◯p ⊢ ◯p

and both goals are hypotheses.

**The third law.** With `p ↠ q`, what holds of `p` after a delay holds of
`q` after it.

<!-- input -->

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

The pattern `pst laxElim` is filled from the hypothesis `◯p`:

<!-- lean: functor#1 -->

    Try this:
      [apply] pst laxElim p

and `pst where`, two lines later, shows

<!-- lean: functor#2 -->

      ⊢ (p ↠ q) ↠ (◯p ↠ ◯q)   by impIntro
        p ↠ q ⊢ ◯p ↠ ◯q   by impIntro
          p ↠ q, ◯p ⊢ ◯q   by laxElim p
            p ↠ q, ◯p ⊢ ◯p   by iden
            p ↠ q, ◯p, p ⊢ ◯q   by laxIntro
    >         ? p ↠ q, ◯p, p ⊢ q
      at 0.0.1.0: open goal 0; 1 open in all

**What `◯p ↠ p` asks for.** After `impIntro` the goal is `◯p ⊢ p`. The only
rule that uses a hypothesis `◯p` is `laxElim`, and it asks for a goal `◯ψ`.

<!-- input -->

    example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
      pst impIntro
      pst

Here the query is an error, since no proposed move applies:

<!-- lean: stops.query -->

    error: pst: no move applies at goal 0

and `pst laxElim p` in its place is refused:

<!-- lean: stops.laxElim -->

    error: the move does not apply to goal 0: the goal is not of the form ◯ψ

The derivation stops because the goal `p` does not begin with `◯`: from "p
after a delay" the rules do not give "p now". Part 6 comes back to this
formula.

### Exercises

<!-- lean: exercises.3 -->

    3.1   ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)
    3.2   ⊢ (p ↠ ◯q) ↠ (◯p ↠ ◯q)
    3.3   ⊢ ◯(p ∧ q) ↠ (◯p ∧ ◯q)

**Exercise 3.1** (★★). `laxElim` twice. The formulas `◯p` and `◯q` are
conjuncts of a hypothesis: a query at a goal `◯ψ` proposes `laxElim` for
each, and `andElim1`, `andElim2` reach them.

**Exercise 3.2** (★★). Compare with the third law above. Which line is not
needed here?

**Exercise 3.3** (★★). The hypothesis is used twice.

## Part 4. The schemas, by name

The move `ax .s` closes a goal that is an instance of the schema `s`,
whatever the hypotheses. The names, the forms and the side conditions, as
the tactic's messages state them (`¬X` is `X ↠ ⊥`; a formula is *∨-free* if
`∨` does not occur in it, and *flat* if neither `∨` nor `◯` does):

<!-- lean: schemas -->

    noFail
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

What each says of the executions of a circuit, in a sentence (the paper of
the campaign, `PSTPaper/`, section 3, has the full account; a *bound* of a
formula is what witnesses it: delays, pairs, choices and functions, by
recursion on the formula):

* *noFail*: no bound serves `⊥`, after any delay.
* *orDist*: a bound of `◯(φ ∨ ψ)` is a delay and a bound of `φ ∨ ψ`, which
  names one of the disjuncts.
* *split*: a ∨-free formula `A` is served, if at all, by a bound that does
  not depend on the execution in an essential way, so a disjunction that
  follows from `A` is decided in advance.
* *linear*: in one execution, of two flat formulas one is true no later
  than the other.
* *delay*: for flat `α` and `β`, either `β` stabilises a bounded time after
  `α` does, or the delays between them grow without bound along some family
  of executions.
* *bounded*: in a single execution, every ∨-free `C` that stabilises at all
  does so within a bound, which is `¬¬C ↠ ◯C`; and what follows from that
  and is flat holds outright.
* *wait*: after a delay sufficient for `A`, either `A` holds already or
  stabilisation is not bounded. This seventh schema is not one of the six
  of St. Every instance of it is derivable in PLL from instances of
  *bounded* (below, `Δ ⊢ φ` is derivability in PLL from the list `Δ`,
  `std C` is `¬¬C ↠ ◯C` and `byCases' X Y D` is `(X ↠ D) ↠ ((Y ↠ D) ↠ D)`):

<!-- lean: waitDerivable -->

    waitDerivable : ∀ (A C D : PLLFormula),
      OrFree A → OrFree C → OrFree D → ∃ Δ, (∀ χ ∈ Δ, InstOf Schema.bounded χ) ∧ Nonempty (Δ ⊢ ◯A ↠ byCases' A (std C) D)

<!-- lean: waitDerivable.axioms -->

    'PLLND.PST.waitDerivable' depends on axioms: [propext]

**An instance, by a query and by a pattern.**

<!-- input -->

    example : Explore.Att sys true ⟨[], ◯(p ∨ q) ↠ (◯p ∨ ◯q)⟩ := by
      pst
      pst ax

The query prints two moves, since the goal is an instance of a schema and
is an implication:

<!-- lean: orDist#1 -->

    pst: at goal 0, 2 moves apply; no move is made. Try these:
      [apply] pst ax .orDist
      [apply] pst impIntro

The pattern `pst ax` leaves the schema's name out, and is filled:

<!-- lean: orDist#2 -->

    Try this:
      [apply] pst ax .orDist

**An instance of each schema.** Seven derivations of one move, drawn. The
side conditions hold: an atom is flat.

<!-- lean: instances -->

    ⊢ ◯⊥ ↠ ⊥   by ax .noFail
    ⊢ ◯(p ∨ q) ↠ (◯p ∨ ◯q)   by ax .orDist
    ⊢ (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))   by ax .split
    ⊢ ((p ↠ q) ↠ r) ↠ (((q ↠ p) ↠ r) ↠ r)   by ax .linear
    ⊢ ((◯p ↠ ◯q) ↠ r) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r)   by ax .delay
    ⊢ ((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ p) ↠ p   by ax .bounded
    ⊢ ◯p ↠ ((p ↠ r) ↠ (((((q ↠ ⊥) ↠ ⊥) ↠ ◯q) ↠ r) ↠ r))   by ax .wait

**A refusal of `ax` says which of two things failed.** At the goal
`⊢ p ↠ ◯p`, which is not of the form of *orDist*, `pst ax .orDist` gives

<!-- lean: ax.form -->

    error: the move does not apply to goal 0: the goal is not an instance of orDist: it is not of the form ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)

The formula `((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))` has the
form of *split*, with `q ∨ r` for `A`. There `pst ax .split` gives

<!-- lean: ax.side -->

    error: the move does not apply to goal 0: the goal is not an instance of split: it has the form, and the side condition fails (A ∨-free)

The side conditions are part of the logic. The valid formulas are not
closed under substitution, and this formula has no derivation
(`splitBad_not_valid` in `ExploreTest.lean`).

**A schema inside a derivation.** A schema is used as any derivable
implication is, by `impElim`. The formula is `◯p ↠ ¬¬p`: what is stable
after a bounded delay does become stable.

<!-- input -->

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

At the goal `◯p, p ↠ ⊥ ⊢ ⊥` the query prints

<!-- lean: notnot#1 -->

    pst: at goal 0, 2 moves apply; no move is made. Try these:
      [apply] pst impElim p
      [apply] pst impElim (◯⊥)

The first is from the hypothesis `p ↠ ⊥`. It leaves the goal `p`, which
the hypotheses do not give. The second is from the schema *noFail*, `◯⊥ ↠ ⊥`: a
query proposes it at every goal `⊥`. It leaves the goal `◯⊥`, which begins
with `◯`, so the hypothesis `◯p` can now be used. Near the end, `pst where`
shows

<!-- lean: notnot#2 -->

      ⊢ ◯p ↠ ((p ↠ ⊥) ↠ ⊥)   by impIntro
        ◯p ⊢ (p ↠ ⊥) ↠ ⊥   by impIntro
          ◯p, p ↠ ⊥ ⊢ ⊥   by impElim (◯⊥)
            ◯p, p ↠ ⊥ ⊢ ◯⊥ ↠ ⊥   by ax .noFail
            ◯p, p ↠ ⊥ ⊢ ◯⊥   by laxElim p
              ◯p, p ↠ ⊥ ⊢ ◯p   by iden
              ◯p, p ↠ ⊥, p ⊢ ◯⊥   by laxIntro
    >           ? ◯p, p ↠ ⊥, p ⊢ ⊥
      at 0.0.1.1.0: open goal 0; 1 open in all

A query proposes a schema by `impElim` at two more forms of goal: at
`◯A ∨ ◯B`, `impElim (◯(A ∨ B))` (*orDist*); at `(A ↠ B) ∨ (A ↠ C)` with `A`
∨-free, `impElim (A ↠ (B ∨ C))` (*split*).

### Exercises

<!-- lean: exercises.4 -->

    4.1   ⊢ ((r ↠ ⊥) ↠ p) ↠ (((⊥ ↠ r) ↠ p) ↠ p)
    4.2   ⊢ ◯⊥ ↠ p
    4.3   ⊢ ◯(p ∨ q) ↠ (◯q ∨ ◯p)
    4.4   ⊢ ((◯p ↠ p) ↠ ⊥) ↠ ⊥

**Exercise 4.1** (★). One move. Of which schema is the formula an instance,
and with which formulas for the schema's letters?

**Exercise 4.2** (★★). With *noFail*, from `◯⊥` everything follows.

**Exercise 4.3** (★★). The formula is not an instance of *orDist*: the
disjuncts are the other way round. Derive `◯p ∨ ◯q` from the schema and
take it apart with `orElim`. That move is not proposed here: type it in
full.

**Exercise 4.4** (★★★). `◯p ↠ p` has no derivation (part 6). Its double
negation has one, with *noFail*. The idea: under the hypothesis
`¬(◯p ↠ p)`, derive `◯p ↠ p` by showing that `◯p` leads to `⊥`.

## Part 5. Scripts and trees

**A script.** The moves of a derivation in order, each with the number of
the open goal it is made at. `d.script` is the script of `d`. The small
function `showScript` (declared in the test module, in the tutorial file
and in the file of exercises) writes a script as text, a line of the script
to a line:

<!-- input -->

    #eval IO.println (showScript swapP.script)

<!-- lean: swap.script -->

    0: impIntro
    0: andIntro
    0: andElim2 p
    0: iden
    0: andElim1 q
    0: iden

The script is read off the tree, from the left. So every line of the script
of a derivation is at goal 0, whatever the order its lines were typed in:
`swapP` was typed with two lines `at 1`. As Lean data a line is `⟨k, m⟩`,
the goal's number and the move, and `derives` says whether a script derives
a judgment (no line fails and no goal is left). Both orders do:

<!-- input -->

    def swapScript : Explore.Script sys :=
      [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .andElim2 p⟩, ⟨0, .iden⟩, ⟨0, .andElim1 q⟩, ⟨0, .iden⟩]

    #guard Explore.derives sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ swapScript

    def swapTyped : Explore.Script sys :=
      [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨1, .andElim1 q⟩, ⟨1, .iden⟩, ⟨0, .andElim2 p⟩, ⟨0, .iden⟩]

    #guard Explore.derives sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ swapTyped

**A script replayed.** In the editor, `apply_script` makes the lines of a
script at the goal. With no tactic, `Der.ofScript` is the derivation of a
script that `derives` accepts; the proof of that is `by decide +kernel`,
which has Lean's kernel run the script.

<!-- input -->

    example : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ := by
      apply_script swapScript

    def swapAgain : Explore.Der sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ :=
      Explore.Der.ofScript _ swapScript (by decide +kernel)

A script that stops early leaves an attempt, which `run` gives:

<!-- input -->

    #eval IO.println (Explore.run sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩ (swapScript.take 3)).att.render

<!-- lean: script.early -->

    ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
      p ∧ q ⊢ q ∧ p   by andIntro
        p ∧ q ⊢ q   by andElim2 p
          ? p ∧ q ⊢ p ∧ q
        ? p ∧ q ⊢ p

and for a script with a line that fails, `run` gives the number of the
line, from 0, and the reason:

<!-- input -->

    #eval (Explore.run sys ⟨[], (p ∧ q) ↠ (q ∧ p)⟩
      [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .iden⟩]).failed

<!-- lean: script.failed -->

    some (2, "the move does not apply to goal 0: the goal is not among the hypotheses")

**The derivation as a term of the family.** The calculus is the inductive
family `CirND Γ φ`, one constructor for each rule
(`LaxLogic/PLL/PST/Statements.lean`). The moves are sound for it: where a
move applies and each of its premises has a derivation in the family, so
has its conclusion (`SoundT` says this, as a function on derivations):

<!-- lean: soundND -->

    soundND : sys.SoundT CirJ.ND

<!-- lean: soundND.axioms -->

    'PLLND.PST.soundND' depends on axioms: [propext]

So a derivation built by the tactic gives a term of the family:

<!-- lean: derivation -->

    @derivation : {j : CirJ} → Explore.Der sys j → CirND j.hyps j.concl

For `unitP` of part 1 it is the term one would write with the constructors
(`.head _` names the newest hypothesis), and Lean checks the equation by
computing:

<!-- input -->

    example : derivation unitP = .impIntro (.laxIntro (.iden (.head _))) := rfl

The function `toDer` goes the other way, and going out and back is the
identity:

<!-- lean: toDer_mapOut -->

    @toDer_mapOut : ∀ {j : CirJ} (d : Explore.Der sys j), toDer (Explore.Der.mapOut soundND d) = d

<!-- lean: toDer_mapOut.axioms -->

    'PLLND.PST.toDer_mapOut' depends on axioms: [propext]

**A tree of moves** keeps the moves and the shape of a derivation and
nothing else: `d.cert`. The library draws it:

<!-- input -->

    #eval IO.println (swapP.cert.drawWith (fun _ => "") Move.src)

<!-- lean: swap.tree -->

    impIntro
         ↦ andIntro
             ↦ andElim2 p
                 ↦ iden
             ↦ andElim1 q
                 ↦ iden

**A tactic of the calculus** is a program that gives a script for a
judgment, or nothing: a function of type `Explore.Tac sys`. Two are
declared with the calculus. `introAll n` makes `impIntro` and `andIntro` at
every goal they leave, at most `n` deep; at `⊢ (p ↠ q) ↠ (◯p ↠ ◯q)` its
script is

<!-- lean: introAll -->

    0: impIntro
    0: impIntro

`modusPonens φ`, at a goal `ψ` with `φ ↠ ψ` among the hypotheses, makes
`impElim φ`, then `iden` at the implication, and at `φ` too where `φ` is a
hypothesis; at `p ↠ q, p ⊢ q` its script is

<!-- lean: modusPonens -->

    0: impElim p
    0: iden
    0: iden

A script that a tactic gives is run like any other, so a wrong tactic costs
a failure and never a wrong derivation. These two are also *valid*: no
script they give has a line that fails.

<!-- lean: modusPonens_valid -->

    modusPonens_valid : ∀ (φ : PLLFormula), (modusPonens φ).Valid

<!-- lean: modusPonens_valid.axioms -->

    'PLLND.PST.modusPonens_valid' depends on axioms: [propext, Quot.sound]

In the editor `apply_script` takes the script as a closed term, so the
judgment is written out again for the tactic of the calculus. `pst_mp A`
makes the lines of `modusPonens A` at the goal in front of it.

<!-- input -->

    example : Explore.Att sys true ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
      apply_script (introAll 5 ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩).getD []
      pst laxElim p
      pst iden
      pst laxIntro
      pst_mp p

After the first line the goal is

<!-- lean: introAll.goal -->

    ⊢ Att sys   p ↠ q, ◯p ⊢ ◯q

**A walk.** `#walk d` shows a derivation at its root: the focus, marked
`>`, with its move, and the premises of the focus, numbered. Under the view
it offers the motions that can be made from there, and a click writes one
after the command.

<!-- input -->

    #walk swapP

<!-- lean: walk.root -->

    > ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
        0: p ∧ q ⊢ q ∧ p   by andIntro   [closed]
      at the root: 1 premise; no open goals

    Motions from here:
      [apply] down 0

The motions are `down i` (to premise `i`), `up`, `left`, `right` (to the
premise before or after), `top`, and `goal k` (to open goal `k` of an
attempt). After two of them the view shows the nodes from the root to the
focus, then the premises of the focus, then the address:

<!-- input -->

    #walk swapP down 0, down 1

<!-- lean: walk.down -->

      ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
        p ∧ q ⊢ q ∧ p   by andIntro
    >     p ∧ q ⊢ p   by andElim1 q
            0: p ∧ q ⊢ p ∧ q   by iden   [closed]
      at 0.1: 1 premise; no open goals

    Motions from here:
      [apply] down 0
      [apply] up
      [apply] left
      [apply] top

The same walk can be a block, a motion to a line. The infoview then shows
the view at the editor's cursor, as a goal `Walk swapP`:

<!-- input -->

    example : Explore.Walk swapP := by
      down 0
      down 1

<!-- lean: walk.block -->

    ⊢ Walk swapP
          ⊢ (p ∧ q) ↠ (q ∧ p)   by impIntro
            p ∧ q ⊢ q ∧ p   by andIntro
        >     p ∧ q ⊢ p   by andElim1 q
                0: p ∧ q ⊢ p ∧ q   by iden   [closed]
          at 0.1: 1 premise; no open goals

### Exercises

**Exercise 5.1** (★). Write the derivation of exercise 1.2, `⊢ p ↠ ◯◯p`, as
a script, and have `derives` accept it. In the file an `#eval` shows
`false` until it does.

**Exercise 5.2** (★★). `functorP` is the derivation of the third law of
part 3, with a name (it is declared in the file). Walk it to the leaf
`p ↠ q, ◯p, p ⊢ p`. How many motions does it take, and what is the address
of the leaf?

**Exercise 5.3** (★★★). Write a tactic of the calculus that makes `iden`
where that applies, and otherwise `laxIntro` and then `iden`, and that
gives no script where neither closes the goal. The combinators are
`Explore.Tac.move m`, `Explore.Tac.orElse t u` and `Explore.Tac.andThen t u`.

## Part 6. A formula with no derivation

`◯p ↠ p` is not a theorem of St. Natural deduction does not show that by
refusing a move: five rules apply at every goal, so an attempt can always
go on. What the explorer shows is an attempt that comes back to a goal it
has had.

<!-- input -->

    example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
      pst impIntro
      pst impElim (◯p)
      pst iden at 1
      pst where
      all_goals leave_open

At `◯p ⊢ p` no proposed move applies (part 3), and a move typed in full
does. After it the attempt is

<!-- lean: stops.any -->

      ⊢ ◯p ↠ p   by impIntro
        ◯p ⊢ p   by impElim (◯p)
    >     ? ◯p ⊢ ◯p ↠ p
          ◯p ⊢ ◯p   by iden
      at 0.0: open goal 0; 1 open in all

The goal left is the root's formula again, now under the hypothesis `◯p`.
`impIntro` there gives `◯p, ◯p ⊢ p`, the goal of two lines before with its
hypothesis twice: nothing is gained. The line `all_goals leave_open` leaves
the open goals open, with no error.

**The absence of a derivation is a theorem about validity.** No search
found it, and no number of attempts that come back would prove it. The proof is
by the semantics. The calculus derives only valid formulas, and `◯p ↠ p` is
not valid (`UnboundedValid` is validity in all circuits): in a circuit, `p`
says that a signal is stable now, and `◯p` that it is stable after a delay
that does not depend on the execution.

<!-- lean: somehowImp_not_valid -->

    ExploreTest.somehowImp_not_valid : ¬UnboundedValid (◯p ↠ p)

<!-- lean: somehowImp_not_valid.axioms -->

    'PLLND.PST.ExploreTest.somehowImp_not_valid' depends on axioms: [propext, Classical.choice, Quot.sound]

What is not valid has no derivation in the explorer (`ExploreTest.thm φ` is
the judgment `⊢ φ`):

<!-- lean: noDer_explorer -->

    @ExploreTest.noDer_explorer : ∀ {φ : PLLFormula}, ¬UnboundedValid φ → IsEmpty (Explore.Der sys (ExploreTest.thm φ))

<!-- lean: noDer_explorer.axioms -->

    'PLLND.PST.ExploreTest.noDer_explorer' depends on axioms: [propext, Classical.choice, Quot.sound]

and so, in one line of Lean,

<!-- input -->

    theorem noDer_somehowImp : IsEmpty (Explore.Der sys ⟨[], ◯p ↠ p⟩) :=
      ExploreTest.noDer_explorer ExploreTest.somehowImp_not_valid

<!-- lean: noDer_somehowImp -->

    noDer_somehowImp : IsEmpty (Explore.Der sys { hyps := [], concl := ◯p ↠ p })

<!-- lean: noDer_somehowImp.axioms -->

    'PLLND.PST.TutorialTest.noDer_somehowImp' depends on axioms: [propext, Classical.choice, Quot.sound]

The axioms include `Classical.choice`: the semantics of circuits is
classical. The derivations of parts 1 to 5 do not depend on it.

The kernel can also settle such a question by computation, with no proof
by hand: see "What runs", after the exercises of this part.

### Exercises

<!-- lean: exercises.6 -->

    6.1   ⊢ ((((p ↠ ⊥) ↠ ⊥) ↠ ◯p) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)) ↠ (((p ↠ ⊥) ↠ ⊥) ↠ ◯p)
    6.2   ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)
    6.3   ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)

**Exercise 6.1** (★). The formula is `(std p ↠ std p) ↠ std p`, with
`std p`, that is `¬¬p ↠ ◯p`, written out. It has the form of the schema
*bounded*. Type `pst ax .bounded` and read the message: which side
condition fails, and for which letter of the schema? (The formula is not
valid: `not_somehow_substitution`,
`LaxLogic/PLL/Semantics/CircuitSchematic.lean`.)

**Exercise 6.2** (★★). The formula has no derivation. Bring the attempt to
exactly one open goal, `◯p ↠ ◯q ⊢ ◯p`, with every other goal closed. What
does a query print at that goal?

**Exercise 6.3** (★★★). In Lean, not by moves: state and prove that the
formula of exercise 6.2 has no derivation. The tests have the two facts it
follows from, `ExploreTest.delay_not_valid` and `ExploreTest.noDer_explorer`.

## What runs: certificates against validity, and a decision

The tactic never says that a formula has no derivation. The library has
two things that do settle it, each checked by Lean's kernel: a
*certificate against validity*, and a *decision* of validity. Both rest on
a finite semantics: a formula is valid iff some member of its normal form
`nf φ` is true in every *frame*, a chain of sets of atoms (the states) with
a part of them marked as having a waiting world. What a certificate shows:

<!-- lean: run.Refutable -->

    def PLLND.PST.Run.Refutable : PLLFormula → Prop :=
    fun φ ↦ ∀ α ∈ nf φ, ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ ¬TrueIn 𝒞 ℰ α

A certificate is a list of worlds of frames, one for each member of the
normal form, written as data; the Boolean check `refutes` runs on it. Its
soundness is proved within `[propext, Quot.sound]`, the axioms the library
`lean-certify` allows a certifier:

<!-- lean: run.refutesSound -->

    Run.refutesSound : Run.RefutesSound

<!-- lean: run.refutesSound.axioms -->

    'PLLND.PST.Run.refutesSound' depends on axioms: [propext, Quot.sound]

and the passage from frames to validity is a theorem of its own, which uses
the completeness of St:

<!-- lean: run.refutableIff -->

    Run.refutableIff : Run.RefutableIff

The facts of the corpus are written by a program, `pstrun`, which searches
the frames and prints a certificate for each formula it finds not valid;
the kernel checks each one when the module is built. For `◯p ↠ p` the
certificate is one world, the running world `∅` of the chain `∅ ⊂ {p}`:

<!-- lean: run.fact -->

    Run.Corpus.exSomehowElim_refutable : Run.Refutable Run.Corpus.exSomehowElim

<!-- lean: run.fact.axioms -->

    'PLLND.PST.Run.Corpus.exSomehowElim_refutable' depends on axioms: [propext, Quot.sound]

A wrong certificate is refused at its line. The same world does not refute
`◯p ↠ ◯p`, which is valid:

<!-- lean: run.wrong -->

    error: could not synthesize default value for parameter 'h' using tactics

    error: Tactic `decide` proved that the proposition
      Run.no.check (◯P3 ↠ ◯P3) [{ states := [[], ["p"]], waiting := [], running := true, state := [] }] = true
    is false

The other side is a Boolean decision `validB`, which runs through the
frames of the atoms of each member of the normal form. Its correctness:

<!-- lean: run.fastDecision -->

    Run.fastDecision : Run.FastDecision Run.validB

<!-- lean: run.fastDecision.axioms -->

    'PLLND.PST.Run.fastDecision' depends on axioms: [propext, Classical.choice, Quot.sound]

So a valid formula is proved valid by letting the kernel run `validB`:

<!-- input -->

    theorem validP3 : UnboundedValid (P3 ↠ ◯P3) :=
      (Run.fastDecision _).1 (by decide +kernel)

<!-- lean: run.valid.axioms -->

    'PLLND.PST.TutorialTest.validP3' depends on axioms: [propext, Classical.choice, Quot.sound]

And one of the two always answers: either `validB` says yes and the formula
has a derivation in St, or a certificate exists and it has none.

<!-- lean: run.oneSideAnswers -->

    Run.oneSideAnswers : Run.OneSideAnswers Run.validB

What runs and what does not (`campaign/measurements.md`, measured on
2026-12-18): the kernel runs `validB` on formulas of up to three atoms, and
not four within 8000 MB of memory; it checks certificates of up to 4096
worlds; the program `pstrun` finds certificates for one family on up to 21
atoms. There is no proof search for St: a derivation is built by hand, a
move at a time, as on this page.

## Answers to the questions

The derivations are in `LaxLogic/PLL/PST/TutorialTest.lean`, each as the
lines of `pst` that build it. What the exercises ask in words:

**1.3.** Next to `⊢`: the goal becomes `p, q, q ⊢ ◯p`. A list of hypotheses
may hold a formula twice.

**2.2.** `orElim p q`. Either introduction rule first leaves a goal, `q` or
`p`, that the hypothesis `p ∨ q` does not give.

**2.4.** A query at the goal `q` prints one move:

<!-- lean: ex2_4.query -->

    pst: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pst falsoElim

The hypothesis `p ↠ ⊥` ends in `⊥`, and from `⊥` everything follows.

**3.2.** `laxIntro`: the hypothesis `p ↠ ◯q` gives `◯q` itself.

**4.1.** *linear*, with `r` for `α`, `⊥` for `β` and `p` for `D`. The
pattern `pst ax` finds it:

<!-- lean: ex4_1.query -->

    Try this:
      [apply] pst ax .linear

**4.4.** The derivation, drawn:

<!-- lean: ex4_4 -->

    ⊢ ((◯p ↠ p) ↠ ⊥) ↠ ⊥   by impIntro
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

**5.2.** Five motions; the address is in the last line of the view:

<!-- input -->

    #walk functorP down 0, down 0, down 1, down 0, down 1

<!-- lean: ex5_2 -->

      ⊢ (p ↠ q) ↠ (◯p ↠ ◯q)   by impIntro
        p ↠ q ⊢ ◯p ↠ ◯q   by impIntro
          p ↠ q, ◯p ⊢ ◯q   by laxElim p
            p ↠ q, ◯p, p ⊢ ◯q   by laxIntro
              p ↠ q, ◯p, p ⊢ q   by impElim p
    >           p ↠ q, ◯p, p ⊢ p   by iden
      at 0.0.1.0.1: no premises; no open goals

**6.1.** The condition that `α` be flat. Here `α` is `¬¬p ↠ ◯p`, in which
`◯` occurs.

<!-- lean: ex6_1 -->

    error: the move does not apply to goal 0: the goal is not an instance of bounded: it has the form, and the side condition fails (α flat, that is, with no ∨ and no ◯; C ∨-free)

**6.2.** The attempt, drawn:

<!-- lean: ex6_2 -->

    ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)   by impIntro
      ◯p ↠ ◯q ⊢ ◯(p ↠ q)   by laxElim q
        ◯p ↠ ◯q ⊢ ◯q   by impElim (◯p)
          ◯p ↠ ◯q ⊢ ◯p ↠ ◯q   by iden
          ? ◯p ↠ ◯q ⊢ ◯p
        ◯p ↠ ◯q, q ⊢ ◯(p ↠ q)   by laxIntro
          ◯p ↠ ◯q, q ⊢ p ↠ q   by impIntro
            ◯p ↠ ◯q, q, p ⊢ q   by iden

At its open goal a query prints

<!-- lean: ex6_2.query -->

    pst: at goal 0, 2 moves apply; no move is made. Try these:
      [apply] pst laxIntro
      [apply] pst laxElim q

That goal has no derivation (`delay_goal_noDer` in `ExploreTest.lean`: a
derivation of it would give one of the root).
