# PST: campaign folder

The logic of all circuits with unbounded delays: M. Mendler's Propositional
Stabilisation Theory (PST, Logic J. IGPL 8(6), 2000) without the exclusion
axiom that its reading of the atoms adds.  The calculus is natural deduction
for propositional lax logic with seven axiom schemas; it was designed in
this repository on 2026-12-17 and proved sound and complete then.  The
target, the sources, the place of the files and the rules of the project:
[decisions.md](decisions.md), the first entry.

Operator: Claude (Fable 5.2), one session, all stages; agents as the cost
log lists them.  The method: the skill `calculus-campaign`, as it stood on
2026-11-28 (the date of its `SKILL.md`; the skill's folder is not a
repository).

Waiting on the reviewer: nothing.

## Status

| stage | state | the checks | where |
|---|---|---|---|
| 0. Survey | done, 2026-12-18 | the record's choices recorded: 6; statements screened on designed cells: 24 cells, all as predicted | [record.md](record.md), [skeleton.md](skeleton.md), [decisions.md](decisions.md) |
| 1. Adopt | not started | worked derivations as terms: 0; the second transcription: does not apply (no source for the rules); S2: OPEN | `rule-table.md`, `LaxLogic/PLL/PST/Explore.lean`, `Play/PST.lean` |
| 2. Prove | statements committed; no proof | goals: 20, and S1, S2; screened: 18 of 20 (G6.6 and G6.7 have no argument and no cell); read back: 0; PROVED: 0; OPEN: 22 | [statements.md](statements.md), `LaxLogic/PLL/PST/Statements.lean` |
| 3. Run | not started | | `measurements.md` |
| 4. Explore | not started | | |

## Files here

* [decisions.md](decisions.md): each choice of the operator, with what it
  costs to reverse, and each word of the reviewer; first, the target.
* [record.md](record.md): the five questions, what existed before the
  campaign, and the campaign's goals.  It stands in place of a plan: the
  calculus was mechanised, and designed, before the campaign.
* [skeleton.md](skeleton.md): the numbered results of Mendler's paper, each
  with what the Lean has for it; the sections of the 1997 paper.
* [statements.md](statements.md): every statement, PROVED, REFUTED or OPEN.
* [cost-log.md](cost-log.md): one row for each stage and each agent.
* [method-notes.md](method-notes.md): where the skill was wrong, silent or
  unclear.
* To come: `rule-table.md`, `measurements.md`, `users-guide.md`,
  `report.md` (the closing page), briefs and cold readers' reports.

## Build

    (cd ~/Lean/Sources/lax-logic-in-lean && lake build PST)

The explorer, when it exists: `lake build PSTExplore`.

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
