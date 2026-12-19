# PST: campaign folder

The logic of all circuits with unbounded delays: M. Mendler's Propositional
Stabilisation Theory (PST, Logic J. IGPL 8(6), 2000) without the exclusion
axiom that its reading of the atoms adds.  The calculus is natural deduction
for propositional lax logic with seven axiom schemas; it was designed in
this repository on 2026-12-17 and proved sound and complete then.  One of
the seven, *wait*, is derivable from another (found in the campaign): the
calculus of the paper, St, has six.  The
target, the sources, the place of the files and the rules of the project:
[decisions.md](decisions.md), the first entry.

Operator: Claude (Fable 5.2), one session, all stages; agents as the cost
log lists them.  The method: the skill `calculus-campaign`, as it stood on
2026-11-28 (the date of its `SKILL.md`; the skill's folder is not a
repository).

Waiting on the reviewer: nothing.

## Status

Brought up to date on 2026-12-18 after 17:34 GMT.

| stage | state | the checks | where |
|---|---|---|---|
| 0. Survey | done, 14:54 | the record's choices recorded: 6; statements screened on designed cells: 24 cells, all as predicted | [record.md](record.md), [skeleton.md](skeleton.md), [decisions.md](decisions.md) |
| 1. Adopt | done; checked by the operator, 17:23 | `#rules` and `#slime` on the family: 13 rules and 7, no constructor with a computed index; worked derivations as terms: 15; the second transcription: does not apply (no source for the rules); S1, S2: PROVED | [rule-table.md](rule-table.md), `LaxLogic/PLL/PST/Explore.lean`, `Play/PST.lean` |
| 2. Prove | done, 16:30 | goals of the first act: 20, with 8 added in the stage; read back by a cold reader: the definitions and the 20 goals ([readback.md](readback.md)); PROVED: 27; REFUTED: 1 (`Independent .wait`); OPEN: 0 | [statements.md](statements.md), `LaxLogic/PLL/PST/Results.lean` |
| 3. Run | done; checked by the operator, 18:20 | R1 to R6: PROVED; a certifier within `[propext, Quot.sound]` and a decision; 50 facts of the corpus; 8 negative tests watched failing; level 3 (one side always answers) | [brief-3-1.md](brief-3-1.md), `LaxLogic/PLL/PST/RunStatements.lean`, `measurements.md` |
| 4. Explore | done; checked by the operator, 17:55; the section on stage 3 written 18:20 | the tutorial page: 100 pins, all shown and equal, 20 exercises; `scripts/pst-tutorial-pins.py check` watched failing | [tutorial.md](tutorial.md), [users-guide.md](users-guide.md), [brief-4-1.md](brief-4-1.md) |
| the paper | version 0.1 built and sent to the reviewer, 17:14 | 32 pages; TeX errors 0, missing glyphs 0, unresolved links 0 | `PSTPaper/`, `scripts/pst-paper.sh` |
| 5. The open items | done, 2026-12-19 05:29 GMT (the reviewer's "prove the remaining results"; plan in [decisions.md](decisions.md), entry of 2026-12-18 23:44 and after) | tasks 1 to 6, each rebuilt and checked by the operator: own inputs, narrowed pins watched failing, the independent axiom walk (0 under-reports); totals in [statements.md](statements.md), "Summary" | `LaxLogic/PLL/PST/CutFree/`, `CutFreeO/`, `Complexity/`, `Bounds/`, `LaxLogic/PLL/CircuitPLL/`, briefs 5-0 to 5-8 |
| the paper, again | version 0.5 built from `e825ca38` and sent to the reviewer, 2026-12-19 05:29 GMT | 52 pages; TeX errors 0, missing glyphs 0, unresolved links 0 | `PSTPaper/` |
| 6. Closure and core | done, 2026-12-19 09:44 GMT (the reviewer's question on St and Medvedev's logic; [decisions.md](decisions.md), entry of 2026-12-19 09:26) | L1 to L7 PROVED, checked by the operator (own inputs, narrowed pins failing, the independent axiom walk: 0 under-reports); [statements.md](statements.md), "Stage 5, task 9" | `LaxLogic/PLL/PST/Closure/`, brief 5-9 |
| the paper, 0.6 | built from `9f708722` and sent to the reviewer, 2026-12-19 09:44 GMT | 55 pages; TeX errors 0, missing glyphs 0, unresolved links 0 | `PSTPaper/` |
| 7. Undecidability of ML | begun 2026-12-19 11:56 GMT (the reviewer's word; [decisions.md](decisions.md), entry of 2026-12-19 11:56): U1, the canonical-formula criterion for our ML, stated (`5276b82b`) and proved by an Opus agent (brief 5-10), checked by the operator 12:11 GMT; joined to Almeida and Knudstorp's Lean 12:35 ([decisions.md](decisions.md)); tracking the join waits on their licence | U1 PROVED, checked by the operator (own input, narrowed pin failing, the independent axiom walk: 0 under-reports); U2, the tiling reduction for our ML, PROVED locally against Almeida and Knudstorp's Lean, built 12:30 at the reviewer's word (not tracked: their licence); [statements.md](statements.md), "Stage 5, task 10"; the undecidability of ML follows on paper with Gurevich–Koryakov, OPEN in Lean | `LaxLogic/PLL/PST/Undecidability/`, brief 5-10 |
| 8. Effective versions | begun 2026-12-19 13:10 GMT (the reviewer's word; [decisions.md](decisions.md), entries of 13:10 and 13:25): M1 to M5 stated (`34386b22`, there labelled E1 to E5), every definition a program within [propext]; proved by two Opus agents (brief 5-11) and checked by the operator; a producer of certificates; library `PSTUndec` | M1 to M5 PROVED; M2 (the checker's soundness) within [propext, Quot.sound] | `LaxLogic/PLL/PST/Effective/`, [statements.md](statements.md) |
| 9. The tiling reduction as a program | begun 2026-12-19 15:31 GMT (the reviewer's word; [decisions.md](decisions.md), entry of 15:31): T1 to T7 stated, every definition a program within [propext]; Almeida and Knudstorp's Propositions 8.5 and 9.4 as typed obligations; proved by two Opus agents (brief 5-12) and the operator (T6), checked by the operator 15:43; 8.5 and 9.4 derived from their Lean by a third agent, locally (15:50), so that `W ∈ PER ↔ Φ(W) ∉ ML` holds locally with nothing assumed; `atomName` rebuilt without `String.toList`, now within [propext] | T1 to T7 PROVED; T1, T2, T5, T7 within [propext, Quot.sound] | `LaxLogic/PLL/PST/Effective/Tiling.lean`, [statements.md](statements.md) |

## Files here

* [decisions.md](decisions.md): each choice of the operator, with what it
  costs to reverse, and each word of the reviewer; first, the target.
* [record.md](record.md): the five questions, what existed before the
  campaign, and the campaign's goals.  It stands in place of a plan: the
  calculus was mechanised, and designed, before the campaign.
* [skeleton.md](skeleton.md): the numbered results of Mendler's paper, each
  with what the Lean has for it; the sections of the 1997 paper.
* [rule-table.md](rule-table.md): the thirteen rules of the family, what
  `#rules` prints for each, the moves of the explorer.
* [statements.md](statements.md): every statement, PROVED, REFUTED or OPEN.
* [readback.md](readback.md), with [readback-extract.txt](readback-extract.txt):
  the cold reader's report on the definitions and the goals, and the
  operator's comparison.
* [cost-log.md](cost-log.md): one row for each stage and each agent.
* [method-notes.md](method-notes.md): where the skill was wrong, silent or
  unclear.
* The briefs: `brief-1-1.md` (the explorer instance), `brief-2-1.md` (six
  proof tasks, and the rules for every task), `brief-2-2.md` (Mendler's
  Theorem 4.10), `brief-2-3.md` (independence of *delay*), `brief-3-1.md`
  (stage 3), `brief-4-1.md` (the tutorial).
* To come: `measurements.md`, `tutorial.md`, `users-guide.md`, `report.md`
  (the closing page).

## Build

    (cd ~/Lean/Sources/lax-logic-in-lean && lake build PST)

The explorer: `lake build PSTExplore`.  Stage 3: `lake build PSTRun`.  The
paper: `scripts/pst-paper.sh`.

## Files of the development

Before the campaign, in `LaxLogic/PLL/Semantics/` (theory, within
`[propext, Classical.choice, Quot.sound]`, pins at the end of each file):

* `Circuits.lean`: executions, readings, the constraint model of a circuit;
  constant circuits and Medvedev's logic of finite problems.
* `CircuitsLax.lean`: solutions with delays (`LSol`, `LSolves`), what `◯`
  adds on circuits.
* `CircuitLogic.lean`: `UnboundedValid`, the schemas `CAx`, the calculus
  `CirD`, soundness.
* `CircuitFrames.lean`: frames; an ∨-free formula true in all frames is
  derivable.
* `CircuitComplete.lean`: the normal form, completeness, decidability, the
  disjunction property.
* `CircuitSchematic.lean`, `CircuitSchematicFrames.lean`: the
  substitution-closed part, Medvedev's logic, finite models for it.

The campaign's, in `LaxLogic/PLL/PST/`:

* `Statements.lean`: the goals as named propositions, with the definitions
  they need (theory; no theorem).
* `StatementsStandard.lean`, `StatementsSix.lean`: the goals added in stage
  2 (Mendler's Theorem 4.10; the calculus St on six schemas).
* `Clauses.lean`: the semantic clauses as equations, for the paper.
* `Results.lean`: one theorem for each statement, with its pin; the proofs
  are in `Results/` (`Basic`, `Wait`, `Exclusion`, `FiniteModel`,
  `Fragment`, `Standard`, `IndepInterp`, `IndepModels`, `IndepDelay`,
  `Examples`).
* `Explore.lean`, `ExploreTactic.lean`, `ExploreExamples.lean`,
  `ExploreTest.lean`: the explorer instance (library `PSTExplore`); the
  exercises are `Play/PST.lean`.
* `RunStatements.lean`: the certificate against validity, its check, and
  the statements of stage 3 (library `PSTRun`).
