# PST, stage 3 (Run): measurements

Written 2026-12-18, 18:16 GMT onwards (the clock), by the agent that resumed
stage 3 after the pause (`PAUSED.md`).  Every number below was measured by
that agent between 18:00 and 18:16 GMT; none is copied from the first
agent's logs.

**Machine**: Apple M4 Pro, 14 cores, 48 GB (`sysctl`: `machdep.cpu.brand_string`,
`hw.ncpu`, `hw.memsize` = 51539607552).  **Toolchain**: `leanprover/lean4:v4.31.0`.
Nothing else was building (`pgrep`: no `lean`, no `lake`; 71% of memory free).

## How it was measured

* **Producer**: `lake exe pstrun write` (`tools/PSTRun.lean`, compiled),
  its own clock (`IO.monoNanosNow`) around the search for one formula; the
  column "producer, µs".  Families: `lake exe pstrun time FAMILY N`, each
  under `gtimeout 60`.
* **Kernel**: the profiled copies of the facts files, `lake exe pstrun write
  _out/run3v/prof --profile`, checked with
  `gtimeout 600 lake env lean -M 8000 -DautoImplicit=false -DElab.async=false`;
  the time is the profiler's "type checking" between the marks before and
  after the fact (steps under 1 ms are not printed by the profiler, so the
  smallest times are lower bounds).  A fact of the "no" side is
  `no.verdict φ cs`, whose default argument is `by decide +kernel`; a fact of
  the "yes" side is `(fastDecision φ).1 (by decide +kernel)`.  Single facts of
  the families: `lake exe pstrun fact FAMILY N > F.lean`, checked the same
  way under `gtimeout 120`.
* **Comparison with `decide (UnboundedValid φ)`** (the instance
  `decUnboundedValid`): `lake exe pstrun compare 0 2 OUT` and `compare 3 3
  OUT` print a Lean file with one `#eval` for each formula of the corpus with
  that many atoms; the file was run with `gtimeout 600 lake env lean -M 8000`
  (`#eval`: Lean's evaluator, not the kernel; this is evidence, not a proof).
  The column "decUnboundedValid" gives the agreement and the time of the
  `#eval`.  The two formulas of four atoms were not compared: the instance
  goes through all pairs of sets of the 16 states (2³² pairs).

## The corpus: 50 formulas, 28 valid, 22 not valid, none flagged

"cert." is points / states / waiting worlds of the certificate (summed over
its points); "decision" means the kernel ran `validB`.  Every verdict below
is a theorem of `Facts.lean` (`Refutable φ`, within `[propext, Quot.sound]`)
or `FactsValid.lean` (`UnboundedValid φ`, within `[propext, Classical.choice,
Quot.sound]`): PROVED, both files elaborated from source with no output.

| name | formula | atoms | members of `nf` | verdict | cert. | producer, µs | kernel, ms | decUnboundedValid |
|---|---|---|---|---|---|---|---|---|
| `axNoFail` | `¬◯⊥` | 0 | 1 | valid | decision | 16 | 1.9 | agree, 1 ms |
| `axOrDist` | `◯(p ∨ q) ↠ ◯p ∨ ◯q` | 2 | 4 | valid | decision | 62 | 74.7 | agree, 7 ms |
| `axOrDistC` | `◯((p ↠ q) ∨ ◯q) ↠ ◯(p ↠ q) ∨ ◯◯q` | 2 | 4 | valid | decision | 118 | 85.6 | agree, 14 ms |
| `axSplit` | `(p ↠ q ∨ r) ↠ (p ↠ q) ∨ (p ↠ r)` | 3 | 4 | valid | decision | 1141 | 1330 | agree, 792 ms |
| `axSplitC` | `((p ↠ q) ↠ q ∨ ◯p) ↠ ((p ↠ q) ↠ q) ∨ ((p ↠ q) ↠ ◯p)` | 2 | 4 | valid | decision | 265 | 126 | agree, 31 ms |
| `axLinear` | `((p ↠ q) ↠ r) ↠ ((q ↠ p) ↠ r) ↠ r` | 3 | 1 | valid | decision | 1198 | 1330 | agree, 777 ms |
| `axLinearC` | `((¬p ↠ q) ↠ ◯r) ↠ ((q ↠ ¬p) ↠ ◯r) ↠ ◯r` | 3 | 1 | valid | decision | 1636 | 1800 | agree, 1066 ms |
| `axDelay` | `((◯p ↠ ◯q) ↠ r) ↠ (((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r` | 3 | 1 | valid | decision | 1440 | 1510 | agree, 1104 ms |
| `axDelayC` | `((◯¬p ↠ ◯q) ↠ ◯q) ↠ (((◯¬p ↠ ◯q) ↠ ◯¬p) ↠ ◯q) ↠ ◯q` | 2 | 1 | valid | decision | 258 | 130 | agree, 45 ms |
| `axWait` | `◯p ↠ (p ↠ r) ↠ ((¬¬q ↠ ◯q) ↠ r) ↠ r` | 3 | 1 | valid | decision | 1563 | 1600 | agree, 1302 ms |
| `axWaitC` | `◯(p ↠ q) ↠ ((p ↠ q) ↠ ◯q) ↠ ((¬¬p ↠ ◯p) ↠ ◯q) ↠ ◯q` | 2 | 1 | valid | decision | 227 | 155 | agree, 62 ms |
| `axBounded` | `((¬¬q ↠ ◯q) ↠ p) ↠ p` | 2 | 1 | valid | decision | 121 | 87.9 | agree, 17 ms |
| `axBoundedC` | `((¬¬(p ↠ ◯q) ↠ ◯(p ↠ ◯q)) ↠ ¬p) ↠ ¬p` | 2 | 1 | valid | decision | 204 | 107 | agree, 27 ms |
| `exSomehowElim` | `◯p ↠ p` | 1 | 1 | not valid | 1 / 2 / 0 | 4 | 4.4 | agree, 0 ms |
| `exStd` | `¬¬p ↠ ◯p` | 1 | 1 | not valid | 1 / 2 / 1 | 10 | 7.5 | agree, 1 ms |
| `exNotNotStd` | `¬¬(¬¬p ↠ ◯p)` | 1 | 1 | valid | decision | 19 | 10.7 | agree, 1 ms |
| `exSomehowNotNot` | `◯p ↠ ¬¬p` | 1 | 1 | valid | decision | 13 | 8.6 | agree, 1 ms |
| `exEM` | `p ∨ ¬p` | 1 | 2 | not valid | 2 / 2 / 0 | 2 | 4.2 | agree, 0 ms |
| `exDNE` | `¬¬p ↠ p` | 1 | 1 | not valid | 1 / 2 / 0 | 7 | 4.7 | agree, 0 ms |
| `exWEM` | `¬p ∨ ¬¬p` | 1 | 2 | not valid | 2 / 2 / 0 | 3 | 5.0 | agree, 0 ms |
| `exLinearOr` | `(p ↠ q) ∨ (q ↠ p)` | 2 | 2 | not valid | 2 / 2 / 0 | 3 | 5.7 | agree, 1 ms |
| `exSomehowImp` | `(◯p ↠ ◯q) ↠ ◯(p ↠ q)` | 2 | 1 | not valid | 1 / 3 / 1 | 52 | 13.2 | agree, 4 ms |
| `exLinModal` | `((◯p ↠ q) ↠ ◯r) ∧ ((q ↠ ◯p) ↠ ◯r) ↠ ◯r` | 3 | 1 | not valid | 1 / 3 / 2 | 603 | 20.0 | agree, 530 ms |
| `exFm4` | `(((p ↠ ◯q) ↠ ◯q) ↠ ◯r) ∧ ((p ↠ ◯q) ↠ ◯r) ↠ ◯r` | 3 | 1 | valid | decision | 1315 | 1640 | agree, 1235 ms |
| `nvPeirce` | `((p ↠ q) ↠ p) ↠ p` | 2 | 1 | not valid | 1 / 2 / 0 | 13 | 5.2 | agree, 1 ms |
| `nvSomehowImpElim` | `◯(p ↠ q) ↠ p ↠ q` | 2 | 1 | not valid | 1 / 2 / 0 | 17 | 6.4 | agree, 2 ms |
| `nvSplitOr` | `(p ∨ s ↠ q ∨ r) ↠ (p ∨ s ↠ q) ∨ (p ∨ s ↠ r)` | 4 | 16 | not valid | 16 / 16 / 0 | 546 | 56.2 | not compared (4 atoms) |
| `vSomehowIdem` | `◯◯p ↠ ◯p` | 1 | 1 | valid | decision | 6 | 7.3 | agree, 0 ms |
| `vSomehowMap` | `(p ↠ q) ↠ ◯p ↠ ◯q` | 2 | 1 | valid | decision | 79 | 68.2 | agree, 8 ms |
| `vSomehowUnit` | `p ↠ ◯p` | 1 | 1 | valid | decision | 6 | 6.1 | agree, 0 ms |
| `vNotNotSomehow` | `¬¬◯p ↠ ◯¬¬p` | 1 | 1 | valid | decision | 20 | 11.8 | agree, 1 ms |
| `laxAnd1` | `◯p1 ↠ ◯p1` | 1 | 1 | valid | decision | 6 | 6.6 | agree, 1 ms |
| `laxAnd2` | `◯p1 ∧ ◯p2 ↠ ◯(p1 ∧ p2)` | 2 | 1 | valid | decision | 45 | 58.9 | agree, 5 ms |
| `laxAnd3` | `◯p1 ∧ ◯p2 ∧ ◯p3 ↠ ◯(p1 ∧ p2 ∧ p3)` | 3 | 1 | valid | decision | 481 | 917 | agree, 608 ms |
| `height1` | `p1 ∨ ¬p1` | 1 | 2 | not valid | 2 / 2 / 0 | 2 | 4.5 | agree, 0 ms |
| `height2` | `p2 ∨ (p2 ↠ p1 ∨ ¬p1)` | 2 | 3 | not valid | 3 / 3 / 0 | 6 | 7.7 | agree, 1 ms |
| `height3` | `p3 ∨ (p3 ↠ p2 ∨ (p2 ↠ p1 ∨ ¬p1))` | 3 | 4 | not valid | 4 / 4 / 0 | 17 | 12.3 | agree, 251 ms |
| `height4` | `p4 ∨ (p4 ↠ p3 ∨ (p3 ↠ p2 ∨ (p2 ↠ p1 ∨ ¬p1)))` | 4 | 5 | not valid | 5 / 5 / 0 | 42 | 18.2 | not compared (4 atoms) |
| `orPow1` | `p ∨ q` | 2 | 2 | not valid | 2 / 2 / 0 | 1 | 2.6 | agree, 0 ms |
| `orPow2` | `(p ∨ q) ∧ (p ∨ q)` | 2 | 4 | not valid | 4 / 4 / 0 | 3 | 4.7 | agree, 0 ms |
| `orPow3` | `(p ∨ q) ∧ (p ∨ q) ∧ (p ∨ q)` | 2 | 8 | not valid | 8 / 8 / 0 | 6 | 8.4 | agree, 1 ms |
| `orPow4` | `(p ∨ q) ∧ … ∧ (p ∨ q)`, 4 times | 2 | 16 | not valid | 16 / 16 / 0 | 14 | 16.0 | agree, 1 ms |
| `orChoice1` | `p ∨ q ↠ p ∨ q` | 2 | 4 | valid | decision | 53 | 58.2 | agree, 4 ms |
| `orChoice2` | `(p ∨ q) ∧ (p ∨ q) ↠ p ∨ q` | 2 | 16 | valid | decision | 102 | 105 | agree, 6 ms |
| `nest1` | `◯p ↠ ◯p` | 1 | 1 | valid | decision | 6 | 6.5 | agree, 0 ms |
| `nest2` | `◯(◯p ↠ ◯p) ↠ ◯p` | 1 | 1 | not valid | 1 / 1 / 0 | 2 | 3.1 | agree, 0 ms |
| `nest3` | `◯(◯(◯p ↠ ◯p) ↠ ◯p) ↠ ◯p` | 1 | 1 | valid | decision | 14 | 10.4 | agree, 1 ms |
| `nest4` | `◯(◯(◯(◯p ↠ ◯p) ↠ ◯p) ↠ ◯p) ↠ ◯p` | 1 | 1 | not valid | 1 / 1 / 0 | 3 | 4.1 | agree, 0 ms |
| `nest5` | `nest 5` | 1 | 1 | valid | decision | 21 | 15.0 | agree, 2 ms |
| `nest6` | `nest 6` | 1 | 1 | not valid | 1 / 1 / 0 | 4 | 5.0 | agree, 0 ms |

Compared with `decUnboundedValid`: all 48 formulas of at most three atoms,
48 agreements, no disagreement.  Not compared: `nvSplitOr`, `height4`.

The two questions of the brief: the instance of *split* with `p ∨ s` for the
antecedent is **not valid** (`nvSplitOr_refutable`, 16 worlds; and the
`#eval` of the decision was not run on it, four atoms); `¬¬◯p ↠ ◯¬¬p` is
**valid** (`vNotNotSomehow_valid`, and the `#eval` agrees).

Whole files, elaborated from source (`gtimeout 900 lake env lean -M 8000
-DautoImplicit=false`, wall clock with `/usr/bin/time -p`, about 10 s of which
is loading the imports): `Facts.lean` 13.2 s, `FactsValid.lean` 24.3 s,
`Gates.lean` 14.0 s, `Refute.lean` 12.0 s, `Complete.lean` 12.2 s,
`Decide.lean` 12.7 s.

## Kernel time against the size of the certificate

The "no" side (`refutes`), the family `orPow` (two atoms, one world of one
state per member):

| points | kernel |
|---|---|
| 2 | 2.6 ms |
| 16 | 16.0 ms |
| 1024 | 1.5 s (parsing 0.8 s, elaboration 0.5 s besides) |
| 4096 | 7.0 s (parsing 3.4 s, elaboration 2.1 s; the whole file 26 s) |
| 8192 | not settled: Lean stopped at the memory cap of 8000 MB (`excessive memory consumption detected at 'interpreter'`), 30 s after the start |

About 1.5 to 1.7 ms a point up to 4096 points: linear.  On the other
families the certificates are small (at most 22 points of one state each)
and the kernel takes under 0.6 s (`height21`: 22 points, 559 ms).

The "yes" side (`validB`) has no certificate; its cost is the number of
frames on the atoms of the member: under 0.2 s on two atoms, 0.9 to 1.8 s on
three, and on four atoms (`laxAnd4`) Lean stopped at the memory cap of
8000 MB after 20 s (maximum resident set 8.39 GB, `/usr/bin/time -l`).  No
kernel check in this file came near `kernelTimeFlagSec = 60`; the two that
failed failed on memory, under the cap that the rules impose, and were not
retried with more.

## The families, and the frontier

Limit 60 s for the producer and for the kernel (`kernelTimeFlagSec`), and the
memory cap of 8000 MB on every check.

| family | grows in | producer: largest settled | producer: first not settled | kernel: largest settled | kernel: first not settled |
|---|---|---|---|---|---|
| `laxAnd n`: `◯p1 ∧ … ∧ ◯pn ↠ ◯(p1 ∧ … ∧ pn)`, valid | atoms | 7 (48.8 s, 10 348 892 frames) | 8 (`gtimeout 60` expired) | 3 (0.92 s) | 4 (memory cap) |
| `height n`: `bd n`, not valid | atoms | 21 (32.8 s, 4 194 303 frames) | 22 (`gtimeout 60` expired) | 21 (0.56 s); not the limit | not reached |
| `orPow n`: `(p ∨ q)` n times, not valid | members (2ⁿ) | 17 (0.31 s, 131 072 members) | 18 (flag: 262 144 members, above the producer's cap of 200 000) | 12 (7.0 s, 4096 points) | 13 (memory cap) |
| `orChoice n`: `orPow n ↠ p ∨ q`, valid | members (2^(2ⁿ)) | 4 (34 ms, 65 536 members) | 5 (flag: 2³² members, above the cap) | 5 (0.93 s; the fact written by hand, the producer flags it); not the limit | not reached |
| `nest n`: `◯(nest (n-1)) ↠ ◯p`, one atom | nesting of `◯` and `↠` | 201 (0.9 ms); not the limit | not reached | 201 (1.54 s); not the limit | not reached |

**The frontier**: the kernel decides validity (`validB`) on three atoms and
not on four (memory, 8000 MB; one four-atom valid formula tried, `laxAnd 4`); it checks certificates against validity of up
to 4096 worlds and not 8192 (memory); the producer finds certificates on up
to 21 atoms for `height` and decides `laxAnd` on up to 7 atoms; nesting is no
limit up to depth 201 on either side.  The lower bounds marked "not the
limit" were not pushed further (budget).

Why the producer's times grow as they do: for `height n`, every member is
false at a frame of ONE state (the certificates show it), but the search tries
states in the order of their numbers, so a member that is false only at a
state with many atoms is reached after up to 2ⁿ frames: the cost is the
order of the search, not the problem.  For `laxAnd n` (valid) the producer
must go through every frame on n atoms before it can say "valid".

## Negative tests (`Gates.lean`), and what Lean printed

Each corrupted certificate was first given to the certifier as a term
`no.verdict φ cs`, in the scratch file `_out/run3/GatesWatch.lean` (the
first agent's file, re-run by the resuming agent at about 18:03; the three
genuine certificates beside them elaborated with no error).  For each of the
eight, Lean printed `error: could not synthesize default value for parameter
'h' using tactics` and then `Tactic 'decide' proved that the proposition …
= true is false`, for example, for `worldNotInFrame`:

    error: Tactic `decide` proved that the proposition
      no.check fEM
          [{ states := [["p"]], waiting := [], running := true, state := [] },
            { states := [["p"]], waiting := [], running := true, state := ["p"] }] =
        true
    is false

| test | the corruption | watched failing as `verdict` | in `Gates.lean` |
|---|---|---|---|
| `worldNotInFrame` | the world's state is not a state of the frame | yes (line 35) | `refutes … = false`, `decide +kernel`: passes |
| `noWaitingWorld` | a waiting world at a state that has none | yes (line 41) | passes |
| `waitingNotAState` | a waiting world whose state is not a state | yes (line 47) | passes |
| `notAChain` | the states are not a chain | yes (line 51) | passes |
| `tooShort` | right for the first member, one world short | yes (line 57) | passes |
| `tooLong` | right for the one member, one world too many | yes (line 62) | passes |
| `validNotAChain` | a valid formula, false at the least state of a family that is not a chain | yes (line 68) | passes |
| `validUnderNotNot` | a valid formula, with the certificate against the formula under its `¬¬` | yes (line 73) | passes |

`Gates.lean` also proves, in the kernel, that `validB` answers `false` on
four formulas that are not valid and `true` on the two valid ones above.

## The bounds, watched failing

`Refute.lean` with every `[propext, Quot.sound]` narrowed to `[propext]`, in
the scratch copy `_out/run3v/RefuteNarrow.lean`:

    error: 'PLLND.PST.Run.refutesSound' depends on Quot.sound, which the bound does not allow.
      declared: [propext]
    error: 'PLLND.PST.Run.no' depends on Quot.sound, which the bound does not allow.
      declared: [propext]
    error: 3 declarations of this file depend on axioms outside the bound [propext]:
      PLLND.PST.Run.no  → Quot.sound
      PLLND.PST.Run.refutesSound  → Quot.sound
      PLLND.PST.Run.Point.refutes_frame  → Quot.sound

The pins of `Complete.lean` and `Decide.lean` narrowed to `[propext,
Quot.sound]` (`_out/run3v/PinsNarrow.lean`): `refutableIff` and
`fastDecision` each fail with "depends on Classical.choice, which the bound
does not allow".

## Skips and caps

* Not compared with `decUnboundedValid`: the two formulas of four atoms.
* The producer's member cap (200 000) flags `orPow 18` and `orChoice 5`;
  `orChoice 5` was checked by the kernel from a fact written by hand.
* Two kernel checks stopped at the memory cap (`laxAnd 4`, `orPow 13`;
  also `orPow 14`); not retried with a larger cap.
* `#eval` times are the evaluator's, not compiled native code.
* Measuring took about 15 minutes of the 30 allowed.
