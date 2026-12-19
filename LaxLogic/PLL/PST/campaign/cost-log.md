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
| 1 | 1 Adopt | the explorer instance, tests, exercises, rule table | `brief-1-1.md` | 15:04 | 16:23 (the session's record; its report says 16:22) | 4,656 s | 356,101 (438 tool calls) | kept whole: `Explore.lean` (651 lines), `ExploreTactic.lean` (200), `ExploreExamples.lean` (142), `ExploreTest.lean` (1,415), `Play/PST.lean` (246), `rule-table.md` (386).  Operator's check, 17:14 to 17:23: no `sorry`, `native_decide` or `axiom` in the five files; the four modules build by target and elaborate from source (exit 0, no output); `soundND : sys.SoundT CirJ.ND` and `famToDer` have the types of S1 and S2; `#print axioms`: `[propext]` for `soundND`, `famToDer`, the two round trips, `moves_inj`, `inst_iff`, `[propext, Quot.sound]` for `modusPonens_valid`, `introAll_valid`; the file's bound fails at `[propext]`, naming those two; the exercises file elaborates (exit 0, 38 lines of the tactic's own messages).  Nothing redone.  The agent rebuilt stale build products of the package `proof-tools` under `.lake/` (no source touched): `decisions.md`, 17:32 |
| 2 | 2 Prove | task A: `InstOfIff`, `CirNDIff`, Mendler 4.1(ii), 4.2, soundness of his second scheme | `brief-2-1.md` | 15:04 | 15:12 (its report) | 452 s | 243,772 | kept whole: `Results/Basic.lean`, six goals. Operator's check 15:14: the file compiles (exit 0, no output); each theorem has its goal's type; axioms none, `[propext]` (three), `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`; the pin fails on a narrower bound |
| 3 | 2 Prove | task B: PST with exclusion | `brief-2-1.md` | 15:04 | 15:25 (its report) | 1,241 s | 332,841 | kept whole: `Results/Exclusion.lean`, two goals, and beyond the brief `validFor_iff` and `decValidFor` (validity under a reading reduces to validity, and is decidable). Operator's check, about 15:27 (from the session's record): built by target; each theorem has its goal's type; axioms `[propext, Classical.choice, Quot.sound]` for both; the pin fails on a narrower bound. The agent found a gap in the operator's checks: `lake env lean` does not apply the lakefile's `leanOptions` (`method-notes.md`) |
| 4 | 2 Prove | task C: the ◯-free fragment, Mendler's conjecture | `brief-2-1.md` | 15:04 | 15:36 (its report) | 1,884 s | 254,509 | kept whole: `Results/Fragment.lean` (803 lines), three goals, and beyond the brief: Mendler's second scheme is derivable in IPC from the ◯-free instances of split and linear (`lin_iax`), so the conjecture needs no soundness hypothesis (`mendlerConjecture_of_complete`), and the two presentations of the schemes derive the same (`max_iff_iax`). Operator's check 15:38 to 15:39: file read (the goals, the interpretation `T`, the induction); no `sorry`, `native_decide`, `axiom`; built by target; the three goals elaborate when closed with the operator's `pstComplete`, `pstCompleteInjective`, `mendlerLinSound`; axioms `[propext, Classical.choice, Quot.sound]` for the closed goals, `[propext, Quot.sound]` for `conservative`, `lin_iax`, `max_iff_iax`; a pin on a narrower bound fails |
| 5 | 2 Prove | task D: the finite model property | `brief-2-1.md` | 15:04 | 15:10 (its report) | 328 s | 276,740 | kept whole: `Results/FiniteModel.lean`, two goals. Operator's check 15:13: compiles (exit 0, no output); types as named; axioms `[propext, Classical.choice, Quot.sound]` for both; the pin fails on a narrower bound |
| 6 | 2 Prove | task E: independence of noFail, orDist, bounded | `brief-2-1.md` | 15:04 | about 15:43 (from the duration; its report gives no time) | 2,318 s | 186,422 | kept whole: `Results/IndepInterp.lean` (517 lines), three goals, by reinterpreting ◯ (as truth, as double negation, erased), and beyond the brief a limit of the method: for a reading that sends flat formulas to flat formulas the images of *delay* are derivable from *linear*, and those of *wait* once those of *bounded* are (`delay_image_of_flat`, `wait_image_of_flat`), so this method cannot give the independence of *delay* or of *wait*. Operator's check 15:44: file read (the interpretation, the lemma `independent_of_map`); no `sorry`, `native_decide`, `axiom`; built by target (3089 jobs); the three goals have their named types; axioms `[propext, Classical.choice, Quot.sound]` for the three; a pin on a narrower bound fails |
| 7 | 2 Prove | task F: independence of split, linear | `brief-2-1.md` | 15:04 | 15:45 (its report) | 2,412 s | 201,289 | kept whole: `Results/IndepModels.lean` (421 lines), two goals: *split* by truth at each world of a frame (`𝒞 = {∅, {s}, {s,t}}`, `ℰ = {∅, {s}}`), *linear* by a constraint model on the five up-sets of a four-point order.  Beyond the brief, and the larger result: a derivation of *wait* from *bounded* in PLL, left as a scratch file; the operator made it `Results/Wait.lean` (below).  Operator's check 15:50 to 15:52 (from the session's record): header, `trueIn_inst`, `independent_split` read; no `sorry`, `native_decide`, `axiom`; built by target (3089 jobs); both goals have their named types; axioms `[propext, Classical.choice, Quot.sound]` for both; a pin on a narrower bound fails |
| 8 | 2 Prove | task G: Mendler's Theorem 4.10 under a fixed reading (`MendlerStandard`, added in stage 2) | `brief-2-2.md` | about 15:42 (between clock readings of 15:41 and 15:43) | 15:57 (its report) | 908 s | 318,685 | kept whole: `Results/Standard.lean` (306 lines), the goal, by a route other than the brief's (validity under a reading of renamed atoms is validity in all circuits, so no execution is built).  Beyond the brief: the second half of `ManySignals` (the constants have the value 1) is not used; the ◯-free instances suffice in `schemValid_iff_finiteProblem` (`instances_iff_finiteProblem`); each direction of the goal with the one hypothesis it uses.  Operator's check 15:58 to 15:59: header and sections 2, 3, 5 read; no `sorry`, `native_decide`, `axiom`; built by target (3091 jobs); the goal has its named type; axioms `[propext, Classical.choice, Quot.sound]`; a pin on a narrower bound fails |
| 9 | 2 Prove | the cold reader: the definitions and the goals read back from the Lean alone | none: the extract `readback-extract.txt` and a prompt of a few lines | about 15:12 (from the duration and the arrival of its report) | between 15:50 and 15:55 (two clock readings) | 2,382 s | 223,960 | kept whole: `readback.md`.  It found that *wait* is derivable from *bounded* (so `Independent .wait` is REFUTED), independently of the agent of task F; it gave the model for the independence of *delay* that task H formalises; it showed that "flat" cannot become "∨-free" in Mendler's second scheme (screened since by the decision procedure) |
| 10 | 2 Prove | task H: independence of *delay*, by the cold reader's model of seven points | `brief-2-3.md` | between 15:55 and 15:58 (two clock readings) | 16:15 (the session's record) | 1,160 s | 297,273 (36 tool calls) | kept whole: `Results/IndepDelay.lean`, the goal, by the model of the brief unchanged.  Operator's check before the commit of 16:17: the file compiles; `independent_delay : Independent .delay`; axioms `[propext, Classical.choice, Quot.sound]`.  Nothing redone |
| 11 | 3 Run | certificates against validity, the fast decision, the producer, the corpus, the measurements | `brief-3-1.md` | 17:28 | 17:56, stopped by the operator at the reviewer's word (credits); no report | not known | not known | its files committed as left (`a7e026d2`), not checked; `PAUSED.md` |
| 13 | 3 Run | the same task, finished: check the stopped agent's files, the measurements, the report (an agent on another model, Opus 5.5, at the reviewer's word) | `brief-3-1.md`, with a message that changes three points: start from the files as they are, check them first, 90 minutes | 18:00 (its report) | 18:18 (its report) | 1,146 s | 261,915 (131 tool calls) | kept whole, with its three repairs of the first agent's files (the comparison file of `pstrun` did not elaborate; two comments that claimed what was not so); `measurements.md` new.  Operator's check, 18:18 to 18:22: the seven modules and `pstrun` build by target (exit 0); each theorem has its statement's type; `#print axioms` as in `statements.md`; bounds narrowed on `refutesSound` and `fastDecision` fail; `pstrun write` regenerates both facts files identically; nine inputs of the operator's own by the kernel; the independent walk of the axioms finds no difference.  Nothing redone |
| 12 | 4 Explore | the tutorial, its page with pins, the exercises, the user's guide | `brief-4-1.md` | 17:30 (its report) | 17:53 (its report) | 1,459 s | 229,829 (175 tool calls) | kept whole: `Play/PSTTutorial.lean` (575 lines), `Play/PSTExercises.lean` (314), `LaxLogic/PLL/PST/TutorialTest.lean` (1,387; 89 pins, a solution of each of the 20 exercises), `tutorial.md` (1,234), `users-guide.md` (645), `scripts/pst-tutorial-pins.py` (350).  Operator's check, ended 17:55: no `sorry`, `native_decide` or `axiom` in the three Lean files; each elaborates from source (exit 0; the module prints nothing, the tutorial 109 lines and the exercises 41, no error and no warning); the module builds by target; the script reads text and runs nothing (read before it was run); `check` passes (128 blocks equal to their pins, 89 of 89 pins shown, 27 input blocks found, 20 exercises); with one pinned message changed in a copy of the module, `check` fails naming the page's line and Lean fails at the `#guard_msgs`.  Nothing redone.  The page's section on stage 3 is the operator's |

The operator's own proofs in stage 2, no agent: `Results.lean` (the goals
stated in full, and `validForIffCircuits`, `pstLocal`); `StatementsSix.lean`
and `Results/Wait.lean` (*wait* derivable from *bounded*, the calculus on six
schemas; the derivation is the scratch proof of the agent of task F, the
rest the operator's), written between 15:52 and 15:55, built by target (3091
jobs), probed at 15:55: `waitDerivable`, `not_independent_wait`,
`sixSchemas` within `[propext]`, `stComplete` within `[propext,
Classical.choice, Quot.sound]`; a pin on a narrower bound fails.

## Time lost

* 2026-12-18 14:31 to 14:36: the session's context was summarised by the
  environment (from the session's record: the last tool call before the
  summary at 14:31:46, the first after it at 14:36).  No work was lost; one
  record was wrong afterwards (`method-notes.md`, 4).
* 2026-12-18, between 17:04 and 17:12 (the stamp of the draft PDF and the
  commit of the paper): the context was summarised a second time.  No work
  was lost.  The summary could not see the last few messages, so the
  operator read the build's log again before going on.

## Words of the reviewer

One: the command (a command).  `decisions.md` has it, copied.

## By stage

| stage | from | to | elapsed | words of the reviewer |
|---|---|---|---|---|
| 0 Survey | 14:26 | 14:54 | 28 min | 1 (the command) |
| 1 Adopt | 15:04 (the agent's start) | 17:23 (the commit of the checked instance) | 2 h 19 min, of which the agent 1 h 18 min; the operator's check waited for the paper | 0 |
| 2 Prove | 15:04 (the agents' start) | 16:30 (the commit of the examples; the last goal was committed at 16:17) | 1 h 26 min | 0 |
| the paper (not a stage of the method; asked for in the command) | about 16:30 | 17:14 (the PDF sent) | about 44 min | 0 |
| 3 Run | 17:14 (the statements; the agent from 17:28) | | | 0 |
| 4 Explore | 17:28 (the brief; the agent from about 17:30) | | | 0 |

## Errors of transcription

None found so far.  The rules have no source; the semantics was compared
with Mendler's §2.2 by the operator (`record.md` §3).

## What the operator did unaided, and what it did not

* Survey: unaided.  It knew, and the skill did not tell it: that the
  reviewer is a co-author of the base logic and of two of the papers
  consulted; that the logic's source was found only the same morning.
