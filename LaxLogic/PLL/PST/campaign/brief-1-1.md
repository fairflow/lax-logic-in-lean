# Brief: PST, stage 1 (Adopt)

Written 2026-12-18 15:03 GMT.

The target, the place of the files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md`, the first entry.

All paths below are from the root of the checkout you were started in,
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
You work in that checkout, beside the operator and other agents.  Do not
change directory.

## The task

The stage: make the calculus of the campaign an instance of the proof
explorer of `proof-tools`, so that its derivations can be built a move at a
time, by script and by tactic, and mapped out to derivations of the family.
This is the method's "calculus already mechanised" path: the family of
rules exists (`CirND`, in `LaxLogic/PLL/PST/Statements.lean`, namespace
`PLLND.PST`), and Adopt is the proof system and the editor's part only.

"Done" is the list of stage 1 of the skill, less what needs a source:

1. `LaxLogic/PLL/PST/Explore.lean` (theory; namespace `PLLND.PST`, names of
   your own choice that do not clash with those of `Statements.lean`):
   * judgments as data: a list of formulas and a formula;
   * moves as data: one for each of the thirteen rules of `CirND`, carrying
     the formulas the goal does not give (the decision of 14:51, "the
     encoding for the explorer", says which);
   * a Boolean test `Schema.inst : Schema → PLLFormula → Bool` with
     `inst_iff : s.inst χ = true ↔ InstOf s χ` (the side conditions
     `OrFree`, `isIPL`, `Flat` need Boolean forms, with their own
     equivalences);
   * `step`, the proof system, and the two theorems:
     **S1**, the soundness of the moves for the family `CirND` (with the
     family into `Type` it is a definition: where a move applies and each
     premise has a derivation in `CirND`, so has the conclusion), and
     **S2**, `CirND Γ φ → Nonempty (Der S ⟨Γ, φ⟩)` (`step` refuses no
     instance of a rule);
   * the map out, from a derivation of the explorer to a term of `CirND`;
   * at the end, the bound on axioms.  The aim is `[propext, Quot.sound]`
     for this file (`#axioms_within_file`, from `ProofTools.Audit.FileBound`,
     as `LaxLogic/PLL/SubTab/Explore.lean` uses it).  If a declaration cannot
     meet it, say which and by what path (`#choice_path`); do not weaken the
     bound silently.
2. `LaxLogic/PLL/PST/ExploreTactic.lean` (code, no bound): the instance of
   `Explorable`, how a goal is shown (in the library's notation: `Γ ⊢ φ`
   with `↠`, `◯`, `⊥`, `∧`, `∨`), the candidates, the tactic (call it
   `pst`), by `declare_move_tactic`.  The candidates should make natural
   deduction usable from the hypotheses: for a hypothesis `A ↠ B` with `B`
   the goal, the move `impElim A`; for `A ∧ B`, `A ∨ B`, `◯A` among the
   hypotheses, the matching elimination; for a goal that is an instance of
   a schema, `ax`.
3. `LaxLogic/PLL/PST/ExploreTest.lean`: the tests, every message pinned
   (`#guard_msgs`); the list is `reference/explore.md` §10.
4. `LaxLogic/PLL/PST/ExploreExamples.lean`: worked derivations as terms of
   the family `CirND`, with their constructors, importing the theory file
   only.  The calculus has no source, so take derivations of what the
   record asserts (`record.md` §2, §5 and §9), each cited by that place:
   the three laws of `◯` of the 1997 paper (`φ ↠ ◯φ`, `◯◯φ ↠ ◯φ`,
   `(φ ↠ ψ) ↠ (◯φ ↠ ◯ψ)`), `◯p ↠ ¬¬p`, an instance of each of the seven
   schemas by `ax`, `◯(p ∨ q) ↠ ◯p ∨ ◯q`, `(¬¬p ↠ p) ⊢ ◯p ↠ p`, and
   `◯p ∧ ◯q ↠ ◯(p ∧ q)`.  The same judgments then go through the explorer
   by script in the tests.
5. `Play/PST.lean`: the exercises file (`templates/Play.lean.txt`), in no
   library; check that it elaborates.  Every exercise is also run in the
   tests, by script, with its outcome pinned.
6. `LaxLogic/PLL/PST/campaign/rule-table.md`, from `templates/rule-table.md`:
   each rule, the output of `#rules` for its constructor (run `#rules` on
   `CirND` and on `InstOf`, and `#slime` on `CirND`), and the column for the
   moves.  There is no source's figure: the "as stated" column is
   `record.md` §2, and the section on the second transcription says "does
   not apply: the rules have no source".

**Rules.**

* Write only the six files named.  Change no other file: not
  `Statements.lean`, not the lakefile (the operator adds the library
  `PSTExplore` when you report), not the documents of the campaign other
  than `rule-table.md`.  If something in `Statements.lean` looks wrong, say
  so in the report and go on.
* Do not change the libraries (`.lake/packages/proof-tools` and the rest).
  If the instance seems to need a change there, it is a finding: say it in
  the report and work round it in your files.
* Do not commit, and run no `git` command that changes anything.
* No `sorry`, no `native_decide`, no new `axiom`.
* Check a file with

      gtimeout 900 lake env lean -M 8000 <file>

  which writes nothing; a file that another imports is built by its module
  name, `lake build LaxLogic.PLL.PST.Explore` (never `lake build` with no
  target, and never the targets `PST` or `LaxLogic`).
* One command in each shell call: no `&&`, `;`, `||`, and no `cd`.  No `cp`.
  Scratch files go under `_out/` in the checkout, not in `/tmp`.
* Write your files to disk early and grow them: a session can end under a
  running command, and what is only in the conversation is then lost.  Run
  a long build in the background, with its output in a file.  Before any
  check or build, look at what is running and at the free memory:

      echo "lean $(pgrep -x lean | wc -l)  lake $(pgrep -x lake | wc -l)"; memory_pressure | tail -1; sysctl -n vm.swapusage

  Go ahead while the machine has room.  Hold back, and look again in a few
  minutes, when free memory is under 30%, or more `lean` processes are
  running than the machine has cores (14), or three or more `lake build`
  runs are going, or swap in use is beyond a gigabyte or two while free
  memory is under half.  Other agents of this campaign are checking files
  at the same time as you.
* A value a test is to pin comes from Lean: evaluate, read the output,
  paste it.  None is typed from expectation.

## Read, in this order

1. The skill, in `/Users/matthew/.claude/skills/calculus-campaign/`:
   `reference/explore.md` §1 (the third layout: a calculus inside a project
   of its own) and §2 to §10 and §12; `templates/Instance.lean.txt` and
   `templates/Play.lean.txt`; `reference/pitfalls.md`, the entries for
   Adopt and for every record; `reference/adopt.md` §4 (the rule table).
2. `LaxLogic/PLL/PST/campaign/record.md` (what exists; §2 the rules), and
   `decisions.md`.
3. `LaxLogic/PLL/PST/Statements.lean`: `Schema`, `InstOf`, `CirND`.
4. `LaxLogic/PLL/SubTab/Explore.lean`, `ExploreTactic.lean`,
   `ExploreTest.lean` and `Play/SubTab.lean`: the instance of the explorer
   that this repository already has, for the forms of the files and the
   imports (`ProofTools.Explore.Certify`, `ProofTools.Audit.FileBound`,
   `ProofTools.Explore`).
5. `LaxLogic/PLL/ND/NDCore.lean` (`LaxND`, `isIPL`),
   `LaxLogic/PLL/Semantics/CircuitLogic.lean` lines 38 to 82 (`OrFree`,
   `Flat`, `std`, `byCases'`, `CAx`).
6. The library, where a statement is needed:
   `.lake/packages/proof-tools/docs/explore.md`.

## What is decided

* What holds: the family `CirND`, as transcribed (`decisions.md`, 14:51).
* The encoding: judgments as a list and a formula; moves named by the
  formulas the goal does not give (`decisions.md`, 14:51).
* The axiom policy: the explorer's core within `[propext, Quot.sound]`
  (`decisions.md`, 14:51).

## What is not decided

* The names of the judgment type, the move type and the proof system:
  yours.  Recommendation: `CirJ`, `Move`, `sys`.
* Whether hypotheses are shown numbered and whether a move may name a
  hypothesis by its number: yours.  Recommendation: moves carry formulas,
  as decided; a number is a convenience of the tactic only.
* Derived tactics of the calculus (`reference/explore.md` §8): at least a
  modus ponens from a hypothesis; more is welcome if it costs little.

## Limits

This is the first instance, a probe.  The tutorial and the user's guide are
stage 4, not yours.  A need of the library is recorded and worked round.
Nothing here is a reason to stop and ask: decide, and say what you decided.

## Done looks like

The six files on disk; the three Lean modules and the examples building by
their module names, `Play/PST.lean` elaborating; the report: what each file
holds, what the last build of each printed, the axioms of the theory file,
what `#slime` said, every place where the skill's text or the library was
wrong, silent or unclear, and anything in `Statements.lean` that looked
wrong.
