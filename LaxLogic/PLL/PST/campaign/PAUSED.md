# PST campaign: paused, 2026-12-18 17:56 GMT

**Resolved, 18:22 GMT**: resumed at 17:59 on Opus 5.5; stage 3 finished,
checked and committed (`3d0990f7`).  This note is kept as the record of the
pause.

Paused at the reviewer's word ("Please pause your agents as we are about to
run out of Fable credits").  The agent of stage 3 (`brief-3-1.md`) was
stopped at 17:56, about 28 minutes into its task, before it reported.
Nothing else was running.

## Where each stage stands

| stage | state |
|---|---|
| 0 Survey, 1 Adopt, 2 Prove | done and checked by the operator (`README.md`, `statements.md`) |
| 4 Explore: the tutorial, the page, the exercises, the user's guide | done and checked by the operator; commit `2b8d228d`.  The page's section on stage 3 is not written |
| the paper | version 0.1 sent; no paragraph yet on what runs |
| 3 Run | **in progress, NOT checked by the operator.  R1 to R6 are OPEN in the record until checked** |

## Stage 3: what the stopped agent left

Files, as it left them (committed with this note so that they are not
lost; none is in a library of the lakefile except through the entry
`pstrun`):

* `LaxLogic/PLL/PST/Run/Refute.lean` (R1 and the certifier `no`),
  `Run/Complete.lean` (R2, R3, R5), `Run/Decide.lean` (`validB`, R4, R6),
  `Run/Facts.lean` and `Run/FactsValid.lean` (generated), `Run/Gates.lean`
  (negative tests), `tools/PSTRun.lean` (the producer, core Lean).
* Not written: `campaign/measurements.md`.  The agent was measuring when
  it was stopped (its scratch folder `_out/run3/`, not tracked).

What its own logs in `_out/run3/` show (the agent's checks, not the
operator's): each of the six `Run` files elaborated with no output;
`#certify_structural` passed for `no` and for `validB`; a bound of
`[propext]` on `Refute.lean` failed as it should (`refutesSound → Quot.sound`);
`#print axioms` gave `[propext, Classical.choice, Quot.sound]` for
`refutesComplete`, `fastDecision`, `refutesNoDerivation`,
`oneSideAnswers`.  No `sorry`, `native_decide` or `axiom` in the files
(grep by the operator, 17:56).

## To resume

1. Read `brief-3-1.md`, then this note.
2. The operator's checks of stage 3, none yet run: build each `Run/*.lean`
   by target and elaborate it from source; probe that each theorem has its
   statement's type (`refutesSound : RefutesSound`, and so on for R2 to
   R6); `#print axioms`; watch the bound of `Refute.lean` fail on a
   narrower list; `lake build pstrun`, run it, and compare its output with
   the two generated files; run the negative tests; inputs of the
   operator's own.
3. What the agent had not done: the measurements (`measurements.md`: the
   timings, the frontier), and its report.  Either a new agent from the
   same brief, told to start from the files as they are, or the operator.
4. Then: add the `Run` modules to the globs of `PSTRun`; enter R1 to R6 in
   `statements.md`; the tutorial page's section on stage 3 (with pins);
   the paragraph of the paper; the closing page `report.md`; the record
   corrections (HANDOFF, TOOLS, calculus-map, pins, the module headers);
   the full builds and `scripts/check-imports.py`; the push with
   `scripts/campaign-push.sh medvedev-circuits`; the PDF from a clean tree.

Local commits not yet pushed when this was written: `12db55cb` and those
after it (the explorer instance, the records, stage 4, this note).
