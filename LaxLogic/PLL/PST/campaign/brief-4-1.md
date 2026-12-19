# Brief: PST, stage 4 (Explore): the tutorial, its page, the user's guide

Written 2026-12-18, after 17:28 GMT (the clock, read in a call before this
file was written).

The target, the place of the files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md`, the first entry.  The rules for
every task of `brief-2-1.md` ("Rules for every task") hold for this task
word for word, with the changes this brief states: read them there first.

All paths below are from the root of the checkout you were started in,
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
You work in that checkout, beside the operator and another agent.  Do not
change directory.

## The task

The calculus St (propositional lax logic with six axiom schemas: the
family `CirND` of `LaxLogic/PLL/PST/Statements.lean`) is an instance of the
proof explorer of the library `proof-tools`
(`LaxLogic/PLL/PST/Explore.lean`, `ExploreTactic.lean`, built in stage 1 and
checked by the operator).  A person can build a derivation a move at a time
with the tactic `pst`.  Stage 4 writes what a new user needs:

1. **the tutorial**, `Play/PSTTutorial.lean`: a Lean file in the form of the
   exercises file `Play/PST.lean`, in no library, with its prose in comments,
   that takes a new user through building a derivation, a query, a pattern,
   an axiom by its name, a script, a tactic of the calculus, a walk, and one
   formula that has no derivation.  It explains each step and shows the
   answers.  Comments are on lines of their own, never after a line of the
   tactic;
2. **the tutorial page**, `LaxLogic/PLL/PST/campaign/tutorial.md`: the same
   road as a page to read, with graded exercises in parts;
3. **the exercises to type in**, `Play/PSTExercises.lean`, in no library: the
   page's exercises, each with the goal stated and the proof left to the
   reader (in the form the page says; it must elaborate as it stands, so an
   unfinished exercise is a comment or ends in the tactic's own way of
   leaving a goal open, never `sorry`);
4. **the solutions and the pins**, `LaxLogic/PLL/PST/TutorialTest.lean`, a
   module of the library: a solution of each exercise, and every output the
   page quotes, each pinned with `#guard_msgs`;
5. **the script that holds the page to the pins**,
   `scripts/pst-tutorial-pins.py` (below);
6. **the user's guide**, `LaxLogic/PLL/PST/campaign/users-guide.md`: how a
   goal reads, the moves with their rules, the lines of the tactic, the
   messages and what to do at each.

## Your files

The six above, all new.  Change no other file: not the lakefile (the
operator adds `LaxLogic.PLL.PST.TutorialTest` to the library `PSTExplore`
after checking it), not `Explore.lean`, `ExploreTactic.lean`,
`ExploreExamples.lean`, `ExploreTest.lean`, `Play/PST.lean`, not the
campaign's other documents.

## Read, in this order

1. `Play/PST.lean`: the exercises file of stage 1, the form of a file a
   person types in.
2. `LaxLogic/PLL/PST/campaign/rule-table.md`: the thirteen rules, what
   `#rules` prints for each, the moves.
3. `LaxLogic/PLL/PST/Explore.lean` (the moves, `step`, `soundND`, `toDer`,
   `derivation`, the tactics `modusPonens` and `introAll`),
   `ExploreTactic.lean` (the tactic `pst` and how a goal is shown),
   `ExploreExamples.lean` (fifteen derivations as terms), and
   `ExploreTest.lean`, which pins every message: it is your source for what
   Lean prints.
4. The method's text on this stage:
   `/Users/matthew/.claude/skills/calculus-campaign/reference/explore.md`,
   §5 to §11 (§11 above all: "The tutorial", "A tutorial page", "The user's
   guide").
5. The library's guide, `.lake/packages/proof-tools/docs/explore.md`: the
   sections "Scripts", "Lean tactics", "Looking at an attempt that is
   built".  Consult it; do not read it whole.
6. For the form of a page and of a user's guide, a worked case in another
   repository, to read and not to copy:
   `/Users/matthew/Lean/Sources/proof-tools/calculi/MALL/tutorial.md` (its
   first two hundred lines are enough) and
   `/Users/matthew/Lean/Sources/proof-tools/calculi/MALL/campaign/users-guide.md`.
   Read only: write nothing in that repository.
7. For what the calculus is about, so that the page can say it in three
   paragraphs: `LaxLogic/PLL/PST/campaign/record.md`, §1 to §3, and
   `PSTPaper/Sections/Introduction.lean` (the paper's introduction).

## What is decided

* **The page shows no statement and no output typed by hand.**  The method's
  pinned format uses a script and a command (`scripts/tutorial_pins.py`,
  `#statement`) that the commit of `proof-tools` pinned in this repository
  does not have, and the library is not to be changed.  So this campaign
  has a small stand-in of its own, with the same guarantee:
  - in `TutorialTest.lean`, each quoted output is a `#guard_msgs` test with
    a label on the line before it:

        -- pin: soundND
        /--
        info: PLLND.PST.soundND : PLLND.PST.sys.SoundT PLLND.PST.CirJ.ND
        -/
        #guard_msgs in
        #check @PLLND.PST.soundND

    so the build fails when what Lean prints changes.  A statement is pinned
    with `#check @Name`, its status with `#print axioms Name` (a second pin,
    label `Name.axioms`); the output of a step of the tutorial with the
    command or the example that prints it;
  - in `tutorial.md`, each displayed block of Lean output is an indented
    block (four spaces) under a comment line `<!-- lean: label -->`;
  - `python3 -I scripts/pst-tutorial-pins.py write` replaces each such block
    by the text of the pin's docstring (without the `info:` word), and
    `… check` exits 1, naming the labels, when a block differs from its pin,
    when a label has no pin, or when the page has an indented block that
    follows no label and looks like Lean output (say how you decide that,
    or mark the blocks that are meant to be typed by the reader with
    `<!-- input -->`).  The script reads the two paths from its arguments,
    with those two files as defaults.  Python 3, standard library only.
  - Watch `check` fail once (change one character of a block), and say in
    your report what it printed.
* **PROVED is never typed.**  Where the page says a theorem is proved, the
  line under it is the pin of `#print axioms` for that theorem.
* **The notation** is the library's, as the tactic shows a goal: `↠` for
  implication, `◯` for the modality, `⊥`, `Γ ⊢ φ`.  No TeX.  A displayed
  formula is an indented block.
* **The page's parts**, graded.  A proposal; change the cut where the
  material asks for it, and keep it to what a person does in an afternoon:
  1. a first derivation: `p ↠ p`, `p ↠ ◯p`, the goal, a move, `where`;
  2. the connectives: conjunction, disjunction, implication with a
     hypothesis used twice; a query for the moves that apply; a pattern;
  3. the modality: `laxIntro`, `laxElim`; `◯◯p ↠ ◯p`;
     `(p ↠ q) ↠ (◯p ↠ ◯q)`; what `◯p ↠ p` asks for and why it stops;
  4. the six schemas by name (`pst ax .orDist` and the others), one
     instance of each, with what the schema says about circuits in a
     sentence each (from the paper's introduction); *wait* as the seventh
     name, derivable from *bounded*;
  5. scripts and trees: a derivation kept as a script and replayed; the
     derivation as a term of the family (`derivation`, `toDer`); a tactic
     of the calculus (`modusPonens`, `introAll`); a walk through a finished
     derivation;
  6. a formula with no derivation: `◯p ↠ p` (`somehowImp_not_valid` and
     `noDer_explorer` of `ExploreTest.lean`), what the explorer shows when
     one tries, and that the absence of a derivation is a theorem about
     validity, not something a search found.  **Leave out** certificates
     against validity and the fast decision: they are stage 3, in progress
     beside you; the operator adds that section.
  Each part: two or three worked steps with pinned output, then exercises,
  the first ones easy.  Fifteen to twenty exercises in all.
* **Say on the page what is checked** (the statements, the outputs and the
  axioms of the pins, by the build and by `check`) and what is not (the
  prose that says how a proof goes).

## Style, for the page, the guide and the comments

Plain technical English, in the words of proof theory and of the paper.
No invented terms; where a word is the library's (`move`, `attempt`,
`script`), say once what it is.  Short sentences.  No sentence that praises
the tool.  Do not use the word "honest" or "honestly", and do not use a
dash with a space on each side: write a comma, a colon or a full stop.
Say "we" or address the reader as "you"; keep to one.

## Limits

* The rules for every task of `brief-2-1.md`: one command in each shell
  call (no `&&`, `;`, `||`, no `cd`), no `cp`; scratch under `_out/`; files
  written to disk early and grown; no commit and no `git` command that
  changes anything; the look at the machine before a check or a build.
* Check a file with
  `gtimeout 900 lake env lean -M 8000 -DautoImplicit=false <file>`.
  The modules you import are built.  Build yours by target only when you
  need its olean (`lake build LaxLogic.PLL.PST.TutorialTest`); never
  `lake build` with no target, and never the targets `PST`, `PSTExplore` or
  `LaxLogic`.
* Another agent of the campaign is working on stage 3 at the same time
  (files `LaxLogic/PLL/PST/Run/*.lean`, `tools/PSTRun.lean`,
  `campaign/measurements.md`): not yours, and do not import them.
* No `sorry`, no `native_decide`, no new `axiom`, in any of the three Lean
  files.
* Do not change the libraries (`.lake/packages/`).  What the tutorial needs
  and the library lacks is a finding: say it in your report, and work
  round it in your own files.
* **Stop and report after 120 minutes of your own work.**  The order, if
  time is short: the tutorial file; the test module with the pins; the
  page; the script; the exercises file; the user's guide.

## Done looks like

* `Play/PSTTutorial.lean`, `Play/PSTExercises.lean` and
  `LaxLogic/PLL/PST/TutorialTest.lean` elaborate from source with no error
  (and no warning that a reader would meet as a problem).
* `python3 -I scripts/pst-tutorial-pins.py check` exits 0, and was watched
  exiting 1.
* Every exercise of the page has its goal in `Play/PSTExercises.lean` and a
  solution in `TutorialTest.lean`.
* The user's guide covers every move of the rule table and every message
  the tactic can print (take them from `ExploreTest.lean`).

## Your report

The files and their lengths; what the last check of each Lean file printed;
what `check` printed, passing and failing; the list of pins (labels) and of
exercises by part; what you left out and why; every place where the method's
text (`reference/explore.md` §11) or the library's guide was wrong, silent
or unclear for this instance, and what you did there; what the library
lacks for a tutorial of this calculus; your times from the clock (start,
end).
