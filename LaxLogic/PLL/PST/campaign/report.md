# PST: the closing page

Written 2026-12-18, 18:05 to 18:25 GMT.
Branch `medvedev-circuits` (pull request 132).

To build, in the reviewer's clone after pulling the branch:

    (cd ~/Lean/Sources/lax-logic-in-lean && lake build PST PSTExplore PSTRun)
    (cd ~/Lean/Sources/lax-logic-in-lean && scripts/pst-paper.sh)

## 1. What was adopted, proved, and runs

The logic of all circuits with unbounded delays, `UnboundedValid`: M.
Mendler's Propositional Stabilisation Theory (Logic J. IGPL 8(6), 2000)
without the exclusion axiom that his reading of the atoms adds.  The
calculus St: natural deduction for PLL (Fairtlough and Mendler, I&C 137,
1997) with six axiom schemas, each with a side condition.  The calculus was
designed in this repository on 2026-12-17; Mendler's paper has the
semantics and leaves an axiomatisation open.  The paper written with the
campaign: "An Axiomatisation of Propositional Stabilisation Theory"
(`PSTPaper/`, version 0.1, 32 pages).

**The goals**, each PROVED: checked by the kernel, no `sorry`, within the
axioms named (`C` is `Classical.choice`).  Every statement, with its
screening, is in [statements.md](statements.md).

    StD ∅ φ ↔ UnboundedValid φ                                   stComplete          [propext, C, Quot.sound]
    StD Γ φ ↔ CirD Γ φ                     (six schemas suffice)  sixSchemas          [propext]
    CirD (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ                 pstComplete         [propext, C, Quot.sound]
    Injective lit → (CirD (Excl lit) φ ↔ ValidFor lit φ)          pstCompleteInjective
    isIPL φ → (IpcD IAx ∅ φ ↔ UnboundedValid φ)                   fragmentComplete
    Injective lit → isIPL φ → (IpcD MAx (Excl lit) φ ↔ ValidFor lit φ)
                                       (Mendler's conjecture)     mendlerConjecture
    ManySignals lit → isIPL φ → (StandardFor lit φ ↔ FiniteProblemValid φ)
                                       (Mendler's Theorem 4.10)   mendlerStandard
    ¬ UnboundedValid φ → a finite constraint model refutes φ     finiteModelProperty
    UnboundedValid (◯φ) → UnboundedValid φ                        somehowAdmissible   [propext, Quot.sound]
    CirD ∅ (◯φ ↠ ¬¬φ)                                             somehowNotNot       [propext]
    Independent s ↔ s ≠ .wait                                     independenceClassified

and with them `cirNDIff`, `instOfIff` (the family of the explorer is the
calculus), `conservative`, `mendlerSchemes`, `validForOr`,
`validForSomehow`, `canonicalModel`, `waitDerivable`, `fm4Derivable`,
`validFm4`, `fm4NeedsDelay`.  Unmarked lines are `[propext, C,
Quot.sound]`.  All are joined in `LaxLogic/PLL/PST/Results.lean`.

The explorer instance: `soundND` (the moves are sound for the family) and
`famToDer` with the two round trips (a derivation of the explorer is a
derivation of the family, and back), all `[propext]`.

From the standing list: the finite model property, PROVED (above); the
deduction theorem and the disjunction property, PROVED before the campaign
(`record.md` §1); cut elimination, normalisation, Church–Rosser and the
existence property do not apply (no cut-free calculus, no term calculus, a
propositional logic).

**REFUTED**: `Independent .wait`.  Every instance of *wait* is derivable in
PLL from instances of *bounded* (found by the cold reader of the statements
and by a proving agent, separately): `waitNotIndependent`, `[propext]`.  The
calculus of the paper has six schemas in place of seven.  One wrong
prediction of the operator's is recorded beside it: formula (4) of
Fairtlough and Mendler 2003 was expected not to be valid; it is valid and
derivable, and needs *delay*.

**OPEN**: a cut-free calculus; proof search for St (completeness is by
maximal theories and gives none); the complexity of validity; a proof
system that computes bounds (Mendler's §5).  None was a goal; each is said
in the paper.

**Runs** (stage 3, PROVED; `RunStatements.lean`, `Run/`, level 3: one of
the two sides always answers):

    refutes φ cs = true → Refutable φ                 Run.refutesSound      [propext, Quot.sound]
    Refutable φ ↔ ¬ UnboundedValid φ                   Run.refutableIff
    ¬ UnboundedValid φ → ∃ cs, refutes φ cs = true     Run.refutesComplete
    validB φ = true ↔ UnboundedValid φ                 Run.fastDecision
    refutes φ cs = true → ¬ StD ∅ φ                    Run.refutesNoDerivation
    (validB φ = true ∧ StD ∅ φ) ∨ ((∃ cs, refutes φ cs = true) ∧ ¬ StD ∅ φ)
                                                       Run.oneSideAnswers

where a certificate `cs` is a list of worlds of frames, one for each member
of the normal form, and `Refutable φ` says that no member is true in all
frames.  The certifier `Run.no` is within `[propext, Quot.sound]`; the
others use the completeness theorem, so `Classical.choice`.  The producer
`pstrun` (core Lean, untrusted) wrote 50 facts of the corpus, each checked by
the kernel when the module is built; 8 negative tests are refused.  The
frontier ([measurements.md](measurements.md)): the kernel decides validity
on three atoms and not on four within 8000 MB; it checks certificates of
up to 4096 worlds; the producer finds certificates for one family on 21
atoms.  No proof search for St exists: derivations are built by hand, with
the explorer.

## 2. What to read

No tool checks that these say what is meant.  About 200 lines in all.

| definition | file, lines | length | the source's item |
|---|---|---|---|
| formulas | `LaxLogic/PLL/Syntax/Formula.lean` 6–13 | 8 | Mendler 2000 §2.1, without `true` |
| executions, shift, readings | `LaxLogic/PLL/Semantics/Circuits.lean` 35, 38, 46 | 3 | Mendler 2000 §2.2 |
| solutions with delays, what solves what | `LaxLogic/PLL/Semantics/CircuitsLax.lean` 26–42 | 15 | Mendler 2000 §2.2 |
| validity; the side conditions; `std` | `LaxLogic/PLL/Semantics/CircuitLogic.lean` 23–53 | 11 | Mendler 2000: `φ ∈ PST` |
| the schemas `CAx`, the calculus `CirD` | `CircuitLogic.lean` 60–83 | 22 | none: designed |
| St on six schemas | `LaxLogic/PLL/PST/StatementsSix.lean` 50–55 | 3 | none |
| the family of the explorer, schemas by name | `LaxLogic/PLL/PST/Statements.lean` 32–93 | 45 | none |
| validity under a reading; exclusion | `Statements.lean` 103–114 | 7 | Mendler 2000 |
| the ◯-free schemes | `Statements.lean` 136–157 | 12 | Mendler 2000 §4.3 |
| independence | `Statements.lean` 227–231 | 3 | none |
| the standard part, Medvedev's logic | `StatementsStandard.lean` 35–42; `Circuits.lean` 138 | 7 | Mendler 2000 Thm 4.10 |
| frames, truth at a world | `LaxLogic/PLL/Semantics/CircuitFrames.lean` 27–64 | 14 | none |
| the moves and `step` (S1, S2 tie them to the family) | `LaxLogic/PLL/PST/Explore.lean` 370–421 | 37 | none |
| a certificate against validity, its check | `LaxLogic/PLL/PST/RunStatements.lean` 50–90 | 15 | none |

## 3. The checks of meaning

| check | run? | what it found |
|---|---|---|
| `#rules` and `#slime` on the family | yes (stage 1) | 13 rules, no constructor with a computed index; pinned in `ExploreTest.lean` |
| worked derivations as terms and by script | yes | 15 derivations as terms of the family (`ExploreExamples.lean`); the tutorial's 20 exercises solved by script in `TutorialTest.lean`.  No source has derivations: Mendler gives none |
| the second transcription | does not apply | no source for the rules |
| the reading back of the definitions and the statements, by a cold reader | yes (stage 2) | the definitions as meant; one statement false (`Independent .wait`, now REFUTED); the model for independence of *delay* came from the reader ([readback.md](readback.md)) |
| soundness and completeness first | yes, before the campaign (`cirD_iff`, 2026-12-17) | |
| S2: `step` refuses no instance of a rule | PROVED (`famToDer`), `[propext]` | |
| the semantics against Mendler's §2.2 | by the operator (`record.md` §3) and by the cold reader | no difference |
| the axioms reported by `collectAxioms` | an independent walk, no cache: at 17:32 on 1993 constants, and at 18:21 on all 1704 constants of `LaxLogic.PLL.PST.*` (stage 3 and the tutorial included) | no difference; Lean v4.30+ can under-report (lean4 issue 15226) |

What these checks do not show: the rules have no source, so nothing checks
them against an author's intent; what is checked is that they are sound
and complete for Mendler's semantics.

## 4. The decisions

The costliest to reverse first; each is an entry of
[decisions.md](decisions.md).

| decided | not taken | cost to reverse | doubt |
|---|---|---|---|
| the target: the logic without exclusion; Mendler 2000 for the semantics, F&M 1997 for the base logic and the style | PST with exclusion as the base (it is a corollary, `pstComplete`) | the campaign | none |
| what holds: validity in all circuits (`UnboundedValid`), and the family `CirND` for the explorer | validity under one fixed reading | the campaign | none |
| the axiom policy: theory within three axioms; the explorer and the certifier within `[propext, Quot.sound]`; no `native_decide` | | the campaign | |
| St has six schemas; `CAx` keeps seven and `sixSchemas` carries every theorem across | removing *wait* from `CAx` | a stage | |
| stage 3: the certifier certifies `Refutable` (a statement about frames), the tie to validity is a theorem of its own | an exception to the repository's certifier axiom list | a stage | |
| the tutorial page held by a script of the campaign's own | raising the pin of `proof-tools` | little | |
| the paper's authors: Matthew Fairtlough and Michael Mendler (the reviewer's word, 18:05) | | little | |

Exceptions to the axiom policy: none.

## 5. The reviewer's

* **Only the reviewer may**: decide whether and where the paper goes;
  contact M. Mendler about it, since he is named as an author; merge pull
  request 132.
* **To try, at any time**: the exercises (`Play/PST.lean`), the tutorial
  (`Play/PSTTutorial.lean`), the tutorial page (`tutorial.md`, with
  `Play/PSTExercises.lean`) and the user's guide (`users-guide.md`).
  Every exercise was run by script in the tests; no person has typed them.
* **To fill, if the method is to be costed**: requests and cost in
  `cost-log.md`.
* **Words of the reviewer during the campaign**: three: the command; the
  pause (credits); the restart on another model.  None was a stop.

## 6. Cost, and the method

From the command (14:26) to this draft: about 3 h 40 min of clock time, one
session, the context summarised twice, the model changed once (Fable 5.2 to
Opus 5.5) at 17:58.  Thirteen agents ([cost-log.md](cost-log.md)).  No time
waiting at a stop.

Findings about the library (none was changed): the build products of
`proof-tools` in this checkout were stale; the pinned commit lacks the
tutorial-pin script, `#statement` and `Certify.axiomsOf`; a query with no
candidate says "no move applies"; no printer of a script; no tactic that
applies a `Tac` at the goal ([method-notes.md](method-notes.md)).

Changes proposed to the skill, from `method-notes.md`: both shorter paths
at once (note 1); a semantics with a source and a calculus with none (2);
open problems of the source as goals (3); check a summary's claims of a
sent message against the session's record (4); a place for a paper (5); a
certifier whose bridge to "what holds" is classical certifies the finite
statement (6); measure the axioms of a check when it is stated (7); what to
do when the pinned library is older than the tutorial format (8); check an
agent's result as it arrives (10); and the agents' notes K1–K7, T1–T7.

## 7. Stage 5: the open items (added 2026-12-19 05:29 GMT)

The reviewer asked, after this page was written, for the results it left
OPEN to be proved.  Each task was checked by the operator before it was
recorded (`statements.md`, sections "Stage 5" to "Stage 5, task 6").

* **A cut-free calculus.**  For the `◯`-free fragment (G, C1 to C5) and
  for St with `◯` (H, D1 to D5): sound, complete, cut admissible,
  analytic, decidable by a choice-free procedure.  PROVED.
* **Complexity.**  Small countermodels (n + 1 states, attained) and the
  negative translation: PROVED.  Validity of `∨`-free formulas is
  coNP-complete by an argument on paper; the class is OPEN in the
  register.  With `∨`: OPEN.
* **Circuit-PLL, `◯`-free, in the word semantics of F&M's Proposition
  7.3.**  IPC sound, F&M's schemes valid, decidable, incomparable with St:
  PROVED; *split* and closure under substitution: REFUTED.  The reduction
  from timing diagrams to words is F&M's, not mechanised; a complete
  axiomatisation, and the logic with `◯`: OPEN.
* **Mendler's conjecture on bounds.**  PROVED for the Horn fragment, in the
  form of uniform validity, by PLL with *join* and *race*; REFUTED for that
  calculus on his elementary formulas (discrete time); PLL's own extraction
  is sound and intensionally incomplete.  A realiser for *delay*, and a
  calculus with extraction for all of St: OPEN.
* **Schematic decidability.**  Not attempted: for `◯`-free formulas it is
  the decidability of Medvedev's logic, claimed refuted by two preprints of
  September 2026 that are not peer reviewed.

The paper is at version 0.5 with all of this (§5.8, §6, §11, §12).  What
to read first: the rules of H (`CutFreeO/Statements.lean`), the word
semantics (`CircuitPLL/Statements.lean`), and Mendler's order and `BND`
(`Bounds/Statements.lean`).  Method: note 14 (times written without the
clock, four times in one night; the remedy is mechanical).

## 8. Closure and core under substitution (added 2026-12-19 09:39 GMT)

The reviewer read the paper's account of St and Medvedev's logic as
incoherent: St is finitely axiomatised, and ML, which has no finite
axiomatisation, was described as obtained from St by substitution.  The
mathematics was sound and the exposition at fault: the paper defined ML as
the *core* of St (the formulas all of whose instances are valid) and never
contrasted it with the *closure* (St with the rule of substitution).  Now
PROVED (`statements.md`, "Stage 5, task 9", L1 to L7): the closure is
Dummett's LC with `◯` read as `¬¬`, and on `◯`-free formulas
`ML ⊊ St₀ ⊊ LC`.  The paper (0.6, §8, "Closure and core" and
"Axiomatisation and decision") adds the recursion-theoretic step, not
mechanised: ML is co-r.e., so it has an effective axiomatisation of any
kind exactly when it is decidable.  The preprints that claim ML
undecidable report formalisations in Lean; whether to fetch and read them
is the reviewer's to say.

