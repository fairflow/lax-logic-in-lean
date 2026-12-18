# PST: the cost log

Times come from the clock (`date`) or from the session's record.  A figure
the environment does not give is written "not known".

## Sessions

One session runs all stages; the rows are the stages.

| # | stage | operator | started cold, or went on in the session | began | ended | waiting at a stop | Lean lines added / removed | document lines |
|---|---|---|---|---|---|---|---|---|
| 1 | Survey | Claude (Fable 5.2), max effort | went on in the session: the operator had built the calculus (2026-12-17) and searched the literature (2026-12-18, 13:40 to 14:25, from the session's record) before the command | 2026-12-18 14:26 GMT | 2026-12-18 14:54 GMT | none | 233 / 0 (`Statements.lean`: definitions and named propositions, no proof) | about 900 |

Requests, tokens and cost: not known to the operator; not filled.

## Agents

| # | stage | task, in a few words | brief | began | ended | duration, as reported | tokens, as reported | result: what was kept, what was redone |
|---|---|---|---|---|---|---|---|---|
| 1 | 1 Adopt | the explorer instance, tests, exercises, rule table | `brief-1-1.md` | 15:04 | | | | |
| 2 | 2 Prove | task A: `InstOfIff`, `CirNDIff`, Mendler 4.1(ii), 4.2, soundness of his second scheme | `brief-2-1.md` | 15:04 | 15:12 (its report) | 452 s | 243,772 | kept whole: `Results/Basic.lean`, six goals. Operator's check 15:14: the file compiles (exit 0, no output); each theorem has its goal's type; axioms none, `[propext]` (three), `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`; the pin fails on a narrower bound |
| 3 | 2 Prove | task B: PST with exclusion | `brief-2-1.md` | 15:04 | 15:25 (its report) | 1,241 s | 332,841 | kept whole: `Results/Exclusion.lean`, two goals, and beyond the brief `validFor_iff` and `decValidFor` (validity under a reading reduces to validity, and is decidable). Operator's check, about 15:27 (from the session's record): built by target; each theorem has its goal's type; axioms `[propext, Classical.choice, Quot.sound]` for both; the pin fails on a narrower bound. The agent found a gap in the operator's checks: `lake env lean` does not apply the lakefile's `leanOptions` (`method-notes.md`) |
| 4 | 2 Prove | task C: the ◯-free fragment, Mendler's conjecture | `brief-2-1.md` | 15:04 | 15:36 (its report) | 1,884 s | 254,509 | kept whole: `Results/Fragment.lean` (803 lines), three goals, and beyond the brief: Mendler's second scheme is derivable in IPC from the ◯-free instances of split and linear (`lin_iax`), so the conjecture needs no soundness hypothesis (`mendlerConjecture_of_complete`), and the two presentations of the schemes derive the same (`max_iff_iax`). Operator's check 15:38 to 15:39: file read (the goals, the interpretation `T`, the induction); no `sorry`, `native_decide`, `axiom`; built by target; the three goals elaborate when closed with the operator's `pstComplete`, `pstCompleteInjective`, `mendlerLinSound`; axioms `[propext, Classical.choice, Quot.sound]` for the closed goals, `[propext, Quot.sound]` for `conservative`, `lin_iax`, `max_iff_iax`; a pin on a narrower bound fails |
| 5 | 2 Prove | task D: the finite model property | `brief-2-1.md` | 15:04 | 15:10 (its report) | 328 s | 276,740 | kept whole: `Results/FiniteModel.lean`, two goals. Operator's check 15:13: compiles (exit 0, no output); types as named; axioms `[propext, Classical.choice, Quot.sound]` for both; the pin fails on a narrower bound |
| 6 | 2 Prove | task E: independence of noFail, orDist, bounded | `brief-2-1.md` | 15:04 | | | | |
| 7 | 2 Prove | task F: independence of split, linear | `brief-2-1.md` | 15:04 | | | | |

## Time lost

* 2026-12-18 14:31 to 14:36: the session's context was summarised by the
  environment (from the session's record: the last tool call before the
  summary at 14:31:46, the first after it at 14:36).  No work was lost; one
  record was wrong afterwards (`method-notes.md`, 4).

## Words of the reviewer

One: the command (a command).  `decisions.md` has it, copied.

## By stage

| stage | from | to | elapsed | words of the reviewer |
|---|---|---|---|---|
| 0 Survey | 14:26 | 14:54 | 28 min | 1 (the command) |
| 1 Adopt | | | | |
| 2 Prove | | | | |
| 3 Run | | | | |
| 4 Explore | | | | |

## Errors of transcription

None found so far.  The rules have no source; the semantics was compared
with Mendler's §2.2 by the operator (`record.md` §3).

## What the operator did unaided, and what it did not

* Survey: unaided.  It knew, and the skill did not tell it: that the
  reviewer is a co-author of the base logic and of two of the papers
  consulted; that the logic's source was found only the same morning.
