# The tactic `pst`: a user's guide

Written 2026-12-18, at stage 4 (Explore) of the PST campaign.

The reference for the proof explorer of the calculus St: how a goal reads,
the thirteen moves, the lines of the tactic, every message it prints and
what to do at each, how to look at a derivation, and the way out to the
mathematics. To learn the calculus, start with the tutorial,
`LaxLogic/PLL/PST/campaign/tutorial.md`. The rules as transcribed from the
paper are in `rule-table.md`, beside this file.

The blocks of this guide that show what Lean prints are pins of
`LaxLogic/PLL/PST/TutorialTest.lean`, written into the guide by
`scripts/pst-tutorial-pins.py write` and held by its `check`, as the
tutorial's are. The tables and the prose are not checked.

**Words.** A *judgment* is `Γ ⊢ φ`. A *move* is a rule with the formulas
that the goal does not give. An *attempt* is a derivation that may have
*open goals*, judgments still to be derived; a *derivation* has none. A
*script* is a list of moves, each with the number of the open goal it is
made at. A *query* is a line that shows something and makes no move. These
are the words of the library `proof-tools`.

## 1. Setting up

<!-- display -->

    (cd ~/Lean/Sources/lax-logic-in-lean && lake build PSTExplore)

A file that uses the tactic begins like `Play/PSTExercises.lean`:

<!-- display -->

    import LaxLogic.PLL.PST.ExploreTest

    open PLLFormula ProofTools PLLND PLLND.PST

    abbrev p : PLLFormula := .prop "p"
    abbrev q : PLLFormula := .prop "q"

The import `LaxLogic.PLL.PST.ExploreTactic` is enough for the tactic;
`ExploreTest` adds the facts about validity. The atoms are declared under
their own names because the tactic writes a move with the atom `.prop "p"`
as `p`: a line it suggests is then a line that Lean reads.

## 2. How a goal reads

| you type | it is |
|---|---|
| `Explore.Att sys true ⟨Γ, φ⟩` | an attempt at `Γ ⊢ φ`; goals may be left open |
| `Explore.Der sys ⟨Γ, φ⟩` | a derivation of `Γ ⊢ φ`; no goal may be left |
| `⟨[b, a], c⟩` | the judgment `a, b ⊢ c`: in the list the newest hypothesis is the head |
| `A ↠ B`, `A ∧ B`, `A ∨ B`, `◯A`, `⊥` | implication, conjunction, disjunction, the modality, falsity |
| `A ↠ ⊥` | the negation of `A` |

The infoview shows a goal as its judgment, the hypotheses oldest first, so
that a new hypothesis appears next to `⊢`. The statement
`Explore.Att sys true ⟨[q, p], ◯p⟩` is shown as

<!-- lean: hyps -->

    ⊢ Att sys   p, q ⊢ ◯p

The first `⊢` is Lean's. A formula is shown with every connective of two
places in parentheses, the outermost aside: `(p ∧ q) ↠ (q ∧ p)`.

A goal `Explore.Der …` is shown as Lean writes the term until the first
move is made, and as a judgment from then on:

<!-- lean: goal.der -->

    ⊢ Explore.Der sys { hyps := [], concl := p ↠ p }

    ⊢ Der sys   p ⊢ p

In a drawing (`pst where`, `render`, `#walk`), a judgment is on a line with
the move made there, and the premises of the move are one step in, below
it. `?` marks an open goal, `>` the goal that the next line acts on (or the
focus of a walk), and the last line gives the address: the numbers of the
premises from the root, with dots.

<!-- lean: msg.where.at -->

      ⊢ p ∧ p   by andIntro
        ? ⊢ p
    >   ? ⊢ p
      at 1: open goal 1; 2 open in all

## 3. The moves

`Γ` is the list of hypotheses of the goal. "Asks" is the condition under
which the move applies; a move that asks nothing applies at every goal.
The formulas after a move's name are the ones the goal does not give.

| move | at a goal | asks | leaves |
|---|---|---|---|
| `iden` | `φ` | `φ` is among the hypotheses | nothing |
| `impIntro` | `φ ↠ ψ` | the goal is an implication | `Γ, φ ⊢ ψ` |
| `impElim φ` | `ψ` | nothing | `Γ ⊢ φ ↠ ψ` and `Γ ⊢ φ` |
| `andIntro` | `φ ∧ ψ` | the goal is a conjunction | `Γ ⊢ φ` and `Γ ⊢ ψ` |
| `andElim1 ψ` | `φ` | nothing | `Γ ⊢ φ ∧ ψ` |
| `andElim2 φ` | `ψ` | nothing | `Γ ⊢ φ ∧ ψ` |
| `orIntro1` | `φ ∨ ψ` | the goal is a disjunction | `Γ ⊢ φ` |
| `orIntro2` | `φ ∨ ψ` | the goal is a disjunction | `Γ ⊢ ψ` |
| `orElim φ ψ` | `χ` | nothing | `Γ ⊢ φ ∨ ψ`, `Γ, φ ⊢ χ` and `Γ, ψ ⊢ χ` |
| `falsoElim` | `φ` | nothing | `Γ ⊢ ⊥` |
| `laxIntro` | `◯φ` | the goal begins with `◯` | `Γ ⊢ φ` |
| `laxElim φ` | `◯ψ` | the goal begins with `◯` | `Γ ⊢ ◯φ` and `Γ, φ ⊢ ◯ψ` |
| `ax .s` | an instance of the schema `s` | the form of `s` and its side condition | nothing |

A formula that is an argument is in parentheses unless it is an atom or
`⊥`: `pst impElim (◯p)`, `pst orElim p (q ∧ r)`. The premises a move
leaves take the goal's place in the list of goals, in the order of the
table.

No move uses a hypothesis by its position. A hypothesis is used by `iden`,
and an elimination names the formula it eliminates: to use a hypothesis
`A ↠ B` at the goal `B`, `impElim A`, and then `iden` at the first premise.

**The schemas.** The names for `ax`, the forms, and the side conditions:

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

`¬X` is `X ↠ ⊥`. A formula is *∨-free* if `∨` does not occur in it, and
*flat* if neither `∨` nor `◯` does. The schema's name is written with a
dot, `pst ax .linear`, or left out, `pst ax` (section 4). The calculus St
has six schemas; *wait* is a seventh name, for a schema derivable from
*bounded* (`waitDerivable`, in the tutorial, part 4).

## 4. The lines of the tactic

| line | what it does |
|---|---|
| `pst m` | makes the move `m` at goal 0 |
| `pst m at k` | makes it at goal `k`; the goals are numbered from 0 |
| `pst` | a query: prints the proposed moves that apply at goal 0, makes none |
| `pst at k` | the same query at goal `k` (shown below) |
| `pst im` | a query: the proposed moves that apply whose names begin with `im` |
| `pst laxElim`, `pst andElim1 _` | a pattern: a move's name with formulas left out, or `_` for one |
| `pst where` | a query: draws the attempt so far |
| `pst where at k` | the same, with goal `k` marked |
| `pst_mp A` | at a goal `B` with `A ↠ B` among the hypotheses: `impElim A`, `iden`, and `iden` again where `A` is a hypothesis |
| `apply_script ls` | makes the lines of the script `ls` |
| `leave_open` | leaves goal 0 of an attempt open, with no error |
| `all_goals leave_open` | leaves every open goal open |

`pst` is the tactic `apply_move` of `proof-tools` fixed to this calculus;
`apply_script`, `leave_open`, `#walk` and the motions are the library's.

**A query** prints its moves as lines to click: a click on `[apply]` writes
the line in place of the query.

<!-- lean: or.query#1 -->

    pst: at goal 0, 3 moves apply; no move is made. Try these:
      [apply] pst orIntro1
      [apply] pst orIntro2
      [apply] pst orElim p q

<!-- lean: swap#3 -->

    pst: at goal 0, 1 move whose name begins with `an` applies; no move is made. Try these:
      [apply] pst andElim1 q

At `p ⊢ q ∧ p`, after `pst andIntro`, the line `pst at 1` prints

<!-- lean: query.at -->

    pst: at goal 1, 1 move applies; no move is made. Try these:
      [apply] pst iden at 1

**A pattern** is matched against the moves a query would print. One match:
the move is made, and the line as filled is shown, to be clicked into the
file.

<!-- lean: swap#2 -->

    Try this:
      [apply] pst andElim2 p

Several matches: each is offered and none is made.

<!-- lean: msg.several -->

    pst: 2 moves of this form apply at goal 0; no move is made. Try these:
      [apply] pst laxElim q
      [apply] pst laxElim p

No match: an error (section 6). A move typed in full is made if it
applies, proposed or not.

**What a query proposes.** `impElim`, `andElim1`, `andElim2`, `orElim` and
`falsoElim` apply at every goal for every formula, so the moves that apply
are infinitely many and no query lists them. A query lists, in this order,
those of the following that apply:

1. `iden`, and `ax .s` for each schema `s`;
2. the introduction rule of the goal's connective (both for `∨`);
3. what the hypotheses lead to. An *end* of a hypothesis is the hypothesis,
   or an end of a conjunct of it, or an end of its consequent. For an end
   `A ↠ B` at the goal `B`: `impElim A`. For an end `A ∧ B` at the goal `A`:
   `andElim1 B`; at the goal `B`: `andElim2 A`. For an end `A ∨ B`:
   `orElim A B`. For an end `◯A` at a goal `◯ψ`: `laxElim A`. For an end
   `⊥` or `◯⊥` at a goal that is not `⊥`: `falsoElim`;
4. what a schema gives by one `impElim`: at the goal `⊥`, `impElim (◯⊥)`
   (*noFail*); at `◯A ∨ ◯B`, `impElim (◯(A ∨ B))` (*orDist*); at
   `(A ↠ B) ∨ (A ↠ C)` with `A` ∨-free, `impElim (A ↠ (B ∨ C))` (*split*).

A move one of whose premises has the goal's formula and no new hypothesis
leads back to its own goal. Such a move is set aside while another applies.
At `p ↠ p, p ⊢ p` the move `impElim p` is proposed by the hypothesis
`p ↠ p`, and its second premise is the goal again; the query prints

<!-- lean: query.aside -->

    pst: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pst iden

So "no move applies" in a message of the tactic is said of the proposed
moves. It never says that the goal has no derivation.

**Options.**

| option | default | what it does |
|---|---|---|
| `apply_move.tryThis` | `true` | a pattern with one match shows the line it was filled to |
| `apply_move.showWhere` | `false` | after each move, draws the attempt as `pst where` does |
| `walk.offer` | `true` | `#walk` and a walk block offer the motions that can be made |
| `linter.unusedTactic` | `true` | Lean's own; set it to `false` in a file where `all_goals leave_open` follows a goal that is closed |

With `set_option apply_move.showWhere true`, the two lines `pst impIntro`,
`pst iden` at `⊢ p ↠ p` print

<!-- lean: showWhere -->

      ⊢ p ↠ p   by impIntro
    >   ? p ⊢ p
      at 0: open goal 0; 1 open in all

    > ⊢ p ↠ p   by impIntro
        p ⊢ p   by iden
      at the root: 1 premise; no open goals

**Comments.** Write a comment on a line of its own, above the line of the
tactic it is about. A click on `[apply]` replaces the line of the tactic to
its end, and a comment after the tactic on that line is lost.

## 5. Leaving goals open

An attempt `Explore.Att sys true j` may end with open goals, by
`leave_open`. A proof block that ends with a goal neither closed nor left
open is an error of Lean's, which shows the goals:

<!-- lean: msg.unsolved -->

    error: unsolved goals
    ⊢ Der sys   p ⊢ p

A derivation `Explore.Der sys j` has no open goals, and `leave_open` there
is refused (section 6). To keep a part of a derivation for later, state it
as an attempt.

## 6. The messages

**A refusal** is an error at the line of the move. It names the goal and
gives the reason:

<!-- lean: refused -->

    error: the move does not apply to goal 0: the goal is not of the form ◯φ

The reasons, one for each move that asks something. `impElim`, `andElim1`,
`andElim2`, `orElim` and `falsoElim` ask nothing and are never refused.

<!-- lean: msg.refusals -->

    iden: the goal is not among the hypotheses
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

| the reason | what to do |
|---|---|
| the goal is not among the hypotheses | Read the goal: the formula may be a conjunct or the consequent of a hypothesis, to be reached by `andElim1`, `andElim2` or `impElim`. `pst` lists what the hypotheses lead to. |
| the goal is not an implication, a conjunction, a disjunction | The introduction rule is for another connective. `pst` prints the one for this goal. |
| the goal is not of the form ◯φ (`laxIntro`) | The goal does not begin with `◯`. |
| the goal is not of the form ◯ψ (`laxElim`) | A hypothesis `◯φ` can be used only on the way to a goal that begins with `◯`. If the goal is `⊥`, `impElim (◯⊥)` and `ax .noFail` change it to `◯⊥` (tutorial, part 4). If the goal is an atom, there may be no derivation (tutorial, part 6). |
| not an instance of *s*: it is not of the form … | The goal is not the schema's shape. `pst ax` finds the schema, if there is one. The hypotheses play no part: `ax` closes `Γ ⊢ φ` for an instance `φ`. |
| not an instance of *s*: it has the form, and the side condition fails (…) | A formula put for a letter of the schema has `∨` or `◯` where the schema forbids it. The formula is then, as a rule, not valid, and the goal is to be derived some other way or not at all. |

**The messages of the tactic.**

A query, with the moves it found (not an error):

<!-- lean: first#1 -->

    pst: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pst impIntro

A query that found no proposed move. A move typed in full may still apply:
see "What a query proposes" above.

<!-- lean: stops.query -->

    error: pst: no move applies at goal 0

A query by the start of a name, when no proposed move with such a name
applies:

<!-- lean: msg.prefix.none -->

    error: pst: no move whose name begins with `and` applies at goal 0

A pattern with no match. Write the move with its formulas, or ask `pst`
for the list:

<!-- lean: pattern.none -->

    error: pst: no candidate move of this form applies at goal 0; write its arguments out, or `pst` alone to see the moves that apply

A pattern with one match (not an error; the move is made):

<!-- lean: swap#4 -->

    Try this:
      [apply] pst andElim1 q

A pattern with several matches (not an error; no move is made): shown in
section 4.

A goal number that is not there. Goals are numbered from 0, and closing a
goal renumbers those after it:

<!-- lean: msg.at -->

    error: there is no goal 3: the open goals are 0 to 0

A name that is neither a move nor the start of one is read as a Lean term,
and the error is Lean's:

<!-- lean: msg.unknown -->

    error: Unknown identifier `zz`

A formula too many after a move is Lean's error too:

<!-- lean: msg.args -->

    error: Function expected at
      Move.impIntro
    but this term has type
      Move

    Note: Expected a function because this term is being applied to the argument
      p

A formula as an argument is in parentheses unless it is an atom or `⊥`:
`pst impElim (◯p)`. Without them the line is not read as it was meant,
and the error is again Lean's.

The tactic at a goal that is not an attempt or a derivation:

<!-- lean: msg.notAttempt -->

    error: pst: the goal is not an attempt `Att S o j` or a derivation `Der S j`

A line of the tactic after the last goal is closed:

<!-- lean: msg.noGoals -->

    error: pst: there are no goals

`leave_open` in a derivation:

<!-- lean: msg.leaveOpen -->

    error: leave_open: the goal is a derivation, which has no open goals

A line of a script that fails, under `apply_script`. The lines are numbered
from 0, and the reason is the refusal of the move:

<!-- lean: msg.script -->

    error: apply_script: line 1: the move does not apply to goal 0: the goal is not of the form ◯φ

`pst_mp A` where `A ↠ B` is not a hypothesis: the refusal of its second
line, `iden`.

<!-- lean: msg.mp -->

    error: the move does not apply to goal 0: the goal is not among the hypotheses

**Messages about the term, not about the calculus.** The tactic evaluates
the calculus on the goal's judgment, so the judgment, the move and a script
are closed terms: formulas built from atoms, with no variable of the
context in them. A judgment stated for an arbitrary formula `A`
(`example (A : PLLFormula) : Explore.Att sys true ⟨[A], A⟩`) gives

<!-- lean: msg.notClosed -->

    error: pst: the goal's judgment is not a closed term

and a script that is a variable gives

<!-- lean: msg.script.notClosed -->

    error: apply_script: the script is not a closed term

A statement about all formulas is proved in the family `CirND`, by Lean's
own tactics (the derivations of `ExploreExamples.lean` are of this kind),
and not by `pst`.

`leave_open` at a goal that is not an attempt:

<!-- lean: msg.leaveOpen.notAttempt -->

    error: leave_open: the goal is not an attempt `Att S true j`

**The messages of a walk.** `#walk` shows the view before the motion that
cannot be made, and then the error:

<!-- lean: msg.walk.root -->

    > ⊢ p ↠ ◯p   by impIntro
        0: p ⊢ ◯p   by laxIntro   [closed]
      at the root: 1 premise; no open goals

    error: #walk: this motion cannot be made: the focus is the root

<!-- lean: msg.walk.premise -->

    > ⊢ p ↠ ◯p   by impIntro
        0: p ⊢ ◯p   by laxIntro   [closed]
      at the root: 1 premise; no open goals

    error: #walk: this motion cannot be made: the focus has no premise 3: its premises are numbered 0 to 0

<!-- lean: msg.walk.goal -->

    > ⊢ p ↠ ◯p   by impIntro
        0: p ⊢ ◯p   by laxIntro   [closed]
      at the root: 1 premise; no open goals

    error: #walk: this motion cannot be made: there is no goal 4

<!-- lean: msg.walk.first -->

      ⊢ p ↠ ◯p   by impIntro
    >   p ⊢ ◯p   by laxIntro
          0: p ⊢ p   by iden   [closed]
      at 0: 1 premise; no open goals

    error: #walk: this motion cannot be made: the focus is the first premise of its node

A motion as a line of a proof block whose goal is not a walk:

<!-- lean: msg.walk.notWalk -->

    error: down 0: a motion is for a goal `Walk d`, and this goal is not one

## 7. Looking at a derivation

A derivation or an attempt with a name (`def d : Explore.Der sys ⟨…⟩ := by …`)
is a value.

| what | how |
|---|---|
| draw it | `#eval IO.println d.render` |
| its script | `d.script`; a line is `⟨k, m⟩`, goal number and move |
| its tree of moves | `d.cert`; drawn by `d.cert.drawWith (fun _ => "") Move.src` |
| walk it | `#walk d`, then motions after it, with commas |
| walk it in the infoview | `example : Explore.Walk d := by` and a motion to a line |
| does a script derive a judgment | `Explore.derives sys j ls`, a Boolean |
| run a script | `Explore.run sys j ls`: `.att` is the attempt it leaves, `.failed` the line that failed, if any, and why |
| a derivation from a script | `Explore.Der.ofScript j ls (by decide +kernel)` |

<!-- lean: unit.render -->

    ⊢ p ↠ ◯p   by impIntro
      p ⊢ ◯p   by laxIntro
        p ⊢ p   by iden

The motions of a walk: `down i` (to premise `i` of the focus), `up`,
`left`, `right` (to the premise before or after, of the same node), `top`,
`goal k` (to open goal `k` of an attempt).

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

The script of a derivation is read off its tree, from the left, so each of
its lines is at goal 0, whatever the order in which the lines of `pst` were
typed. Both orders derive the judgment.

A script cannot be printed by `#eval` as it stands, because the type of
moves has no instance of `Repr`. The files of the tutorial declare a small
printer, `showScript`, which writes a line of the script as `k: move`.

**Tactics of the calculus.** A value of `Explore.Tac sys` is a function from
a judgment to a script, or to nothing. `Explore.Tac.move m` is the script
of one line, where `m` applies; `Explore.Tac.orElse t u` is `t`, or `u`
where `t` gives nothing; `Explore.Tac.andThen t u` is `t`, then `u` at each
goal that `t` leaves, and nothing where either gives nothing;
`Explore.Tac.iterate n t` is `t` at every goal it leaves, at most `n` deep;
`Explore.Tac.first ts` is the first of a list that gives a script;
`Explore.Tac.skip` is the empty script. `introAll n`
and `modusPonens φ` are declared in `Explore.lean`, each with a proof that
no script it gives has a line that fails (`introAll_valid`,
`modusPonens_valid`). To use one in a proof block, give `apply_script` its
script at the judgment, written out:

<!-- display -->

    apply_script (introAll 5 ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩).getD []

## 8. Out to the mathematics

The calculus as mathematics is the inductive family `CirND Γ φ` of
`LaxLogic/PLL/PST/Statements.lean`. The explorer's derivations and the
family's are carried to each other:

<!-- lean: derivation -->

    @derivation : {j : CirJ} → Explore.Der sys j → CirND j.hyps j.concl

<!-- lean: toDer_mapOut -->

    @toDer_mapOut : ∀ {j : CirJ} (d : Explore.Der sys j), toDer (Explore.Der.mapOut soundND d) = d

<!-- lean: toDer_mapOut.axioms -->

    'PLLND.PST.toDer_mapOut' depends on axioms: [propext]

The step from one to the other is the soundness of the moves:

<!-- lean: soundND -->

    soundND : sys.SoundT CirJ.ND

<!-- lean: soundND.axioms -->

    'PLLND.PST.soundND' depends on axioms: [propext]

and the family derives what St derives, with the six schemas (`StD`) or the
seven (`CirD`):

<!-- lean: cirNDIff -->

    cirNDIff : ∀ (Γ : List PLLFormula) (φ : PLLFormula), Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ

<!-- lean: cirNDIff.axioms -->

    'PLLND.PST.cirNDIff' depends on axioms: [propext]

<!-- lean: sixSchemas -->

    sixSchemas : ∀ (Γ : Set PLLFormula) (φ : PLLFormula), StD Γ φ ↔ CirD Γ φ

<!-- lean: sixSchemas.axioms -->

    'PLLND.PST.sixSchemas' depends on axioms: [propext]

So a derivation built by `pst` gives a derivation in St, and the
completeness theorem of the campaign applies to it:

<!-- lean: stComplete -->

    stComplete : ∀ (φ : PLLFormula), StD ∅ φ ↔ UnboundedValid φ

<!-- lean: stComplete.axioms -->

    'PLLND.PST.stComplete' depends on axioms: [propext, Classical.choice, Quot.sound]

**That a judgment has no derivation** is never shown by the tactic. It is
proved from the semantics: a formula that is not valid has no derivation.

<!-- lean: noDer_explorer -->

    @ExploreTest.noDer_explorer : ∀ {φ : PLLFormula}, ¬UnboundedValid φ → IsEmpty (Explore.Der sys (ExploreTest.thm φ))

<!-- lean: noDer_explorer.axioms -->

    'PLLND.PST.ExploreTest.noDer_explorer' depends on axioms: [propext, Classical.choice, Quot.sound]

`ExploreTest.lean` has the formulas shown not valid (`somehowImp_not_valid`,
`delay_not_valid`, `splitBad_not_valid`, and others in its section 3). The
certificates against validity that the kernel checks quickly, and the
decision of validity that the kernel runs, are in the section "What runs" of
the tutorial page, and in `LaxLogic/PLL/PST/Run/`.

## 9. What is trusted

The tactic is code for the editor, and none of it is trusted. A node of an
attempt carries the equation that says the move applies and leaves these
premises, and Lean's kernel proves that equation by evaluating the
calculus's function `step`. A wrong suggestion, a wrong fill of a pattern,
or a wrong script costs an error at its line. A derivation that Lean
accepts is a derivation, and its axioms are those `#print axioms` gives.
