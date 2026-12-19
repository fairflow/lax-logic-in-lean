# PST: the decisions

One entry for each choice the operator made, in order, and one for each
word of the reviewer.  The cost to reverse is one of **little** (a name,
the place of a file), **a stage** (the form of a goal, an encoding, which
results are goals), **the campaign** (the source, the system, what "holds"
means, the axiom policy).

## 2026-12-18 14:31 GMT. The target

* **The command's words**: "on this logic and write the paper in the style
  of the original I&C PLL paper reference that paper of course".
* **What "this logic" is**: the logic of all circuits with unbounded
  delays, `UnboundedValid` of `LaxLogic/PLL/Semantics/CircuitLogic.lean`,
  the subject of the session's work of 2026-12-17 and of the literature
  search of 2026-12-18.  It is M. Mendler's Propositional Stabilisation
  Theory (PST) without the axiom `¬(a = 1 ∧ a = 0)` that PST's reading of
  its atoms adds.
* **The paper and its version**.  Two sources, of different kinds.
  * For the semantics: M. Mendler, "Characterising combinational timing
    analyses in intuitionistic modal logic", Logic Journal of the IGPL
    8(6), 821–853, 2000.  Read: the author's preliminary version (32
    pages), the fullest public one; the journal's text is behind a
    paywall.  Its numbering is the one cited.
  * For the calculus: none.  The seven axiom schemas over PLL were
    designed in this repository on 2026-12-17.  Mendler's paper defines
    PST by its semantics and leaves an axiomatisation open (§5).
  * For the base logic and for the style of the paper to be written:
    M. Fairtlough and M. Mendler, "Propositional Lax Logic", Information
    and Computation 137(1), 1–33, 1997 (the preprint, 36 pages).
  * Not taken: Mendler, "Timing analysis of combinational circuits in
    intuitionistic propositional logic", Formal Methods in System Design
    17(1), 2000 (a `◯`-free language with another implication, the theory
    LJS); Fairtlough and Mendler, "Intensional completeness in an
    extension of Gödel/Dummett logic", Studia Logica 73, 2003 (the
    `∨`-free calculus iLC-h, over models in which a step may take infinite
    time: a different logic, see record.md §1.5).
  * Could not be got: Ferrari, Fiorentini and Ornaghi (LNCS 2372, 2002);
    Avellone et al. (ENTCS 153, 2006); Mendler, Shiple and Berry (2012);
    Punčochář (2016, 2019); Ferguson and Punčochář (2023, 2025).
* **The system**: `CirD`, natural deduction for PLL (`LaxND`) with the
  seven axiom schemas `CAx`.  Left out as systems: the `◯`-free calculus
  for PST-I (it enters as a goal, Mendler's conjecture); the
  substitution-closed part `SchemValid` (in Lean already, recorded, not
  the campaign's calculus).
* **The results aimed at**.  Of the standing list: the finite model
  property, the disjunction property (both in Lean), a deduction theorem.
  Cut elimination: no cut-free calculus is known for this logic, so it is
  reported, not aimed at.  Normalisation, Church–Rosser and the existence
  property do not apply.  Beyond the list: soundness, completeness and
  decidability (in Lean); Mendler's Propositions 4.1 and 4.2; his
  conjecture on PST-I; PST itself, with the exclusion axiom.  The request
  adds: a paper in the style of the 1997 paper.
* **The path**: both shorter paths at once.  The calculus is already
  mechanised, and it was designed, not adopted.  `record.md` stands in
  place of `plan.md`.
* **The place and the name**: inside lax-logic-in-lean (the third layout).
  The theory stays in `LaxLogic/PLL/Semantics/Circuit*.lean`; what the
  campaign adds goes in `LaxLogic/PLL/PST/`, with this folder inside it.
  Short name: `PST`.
* **The library**: `proof-tools` as this repository pins it,
  `3fa25c01debd98ad751233e194ea56b6f2e666d2` (2026-11-22); it has
  `ProofTools/Explore/Cert.lean` and `Session.lean`.  The remote's `main`
  is at `bfee195206b62f73d4bf26ab18b923f05a0bea47`.  Not updated: the pin
  is the whole repository's, and the subframe tableau's instance is built
  against it.
* **The source's files**: `/Users/matthew/Downloads/papers/pst-campaign/`.
  Fetched 2026-12-18 from the author's pages at uni-bamberg.de
  (`…/grundlagen_informatik/papersMM/`): `ljigpl00.pdf` (818917 bytes),
  `fmsd00.pdf` (1566368), `interface-types.pdf` (2030536, slides of
  2005), `FDL23-PhD-School-2-print.pdf` (1215851, slides of 2023).  On
  disk from 2026-12-17: the preprints of the 1997 paper (1146101) and of
  the 2003 paper (209098).  No LaTeX archive exists for any of them; the
  text was extracted with `pdftotext -layout`.
* **Pushing**: `scripts/campaign-push.sh medvedev-circuits` (CLAUDE.md,
  rule 5).  Pull request 132 is open from that branch.
* **Not touched**: the files of other campaigns; the branches `main` and
  `frjw-dev`; the pinned libraries.  Only the reviewer contacts Mendler.
* **Told to the reviewer**: 2026-12-18 14:43 GMT, in the session's
  output, in these words: "Campaign started on the logic of all circuits
  (Mendler's PST without its exclusion axiom).  This is the first-act
  notice; it asks nothing.  Sources: Mendler, Logic J. IGPL 8(6), 2000
  (author's preliminary version) for the semantics; no source for the
  calculus, which was designed here on 2026-12-17; Fairtlough and Mendler,
  I&C 137(1), 1997, for the base logic and the paper's style.  System:
  `CirD`, natural deduction for PLL with the seven schemas, already in
  Lean.  So a record stands in place of a plan.  What holds: a derivation
  of the family of rules as transcribed, not validity; the two are tied by
  `cirD_iff`.  Goals: the finite model property in its standard form;
  Mendler's Propositions 4.1(ii) and 4.2; his conjecture on the ◯-free
  fragment (IPC with his two schemes); PST itself, with the exclusion
  axiom, for any reading of the atoms; then the explorer, certified
  countermodels, and the paper.  Place: `LaxLogic/PLL/PST/`, pushed to
  `medvedev-circuits`.  I take the command as your yes to recording the
  literature finding in the repository."
  *Corrected 14:43*: this item first carried the time 14:40 and another
  wording, written at 14:31 before any message was sent.  The session's
  record shows that no such message had gone out (the session's context
  was summarised at 14:34, and the summary said it had).  The message was
  sent at 14:43, as above.
* **Before this text was read**: the whole development (five Lean files,
  2026-12-17, all PROVED, pushed) and the literature search (2026-12-18,
  reported in the session).  The operator did not start cold.

## 2026-12-18 14:51 GMT. Stage 0: what "holds" means

* **Decided**: a judgment `Γ ⊢ φ` holds when the family `CirND Γ φ` is
  inhabited: the twelve rules of `LaxND` and the rule `ax` (an instance of
  one of the seven schemas, named).  The family is into `Type`
  (`LaxLogic/PLL/PST/Statements.lean`).  It is tied to the calculus that the
  theorems are about by the goal `CirNDIff`:
  `Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ`.
* **Not taken**: validity (`UnboundedValid`) as what holds.  The moves would
  then be sound for the semantics and tied to no family; the family is what
  the paper presents, and `cirD_iff` already ties it to validity.  Also not
  taken: `CirD` itself as the family.  It is a proposition ("there is a list
  of axiom instances and a `LaxND` derivation"), so a derivation of the
  explorer would map out to no data.
* **Why**: the method's default for a calculus with rules.  Screened: the
  file compiles (`lake env lean`, 2026-12-18 14:50), `Schema` derives
  `DecidableEq`, `Repr` and `Inhabited`.
* **Rests on it**: the explorer instance, S1, S2, the certifier of
  derivations.
* **Cost to reverse**: the campaign (what "holds" means); in practice a
  stage, since no theorem of the theory files is stated about `CirND`.

## 2026-12-18 14:51 GMT. Stage 0: which results are goals

* **Decided**: the goals are the named propositions of
  `LaxLogic/PLL/PST/Statements.lean`, in this order: `InstOfIff` and
  `CirNDIff`; `PSTComplete` and `PSTCompleteInjective`; `FragmentComplete`,
  `FragmentCompleteFor`, `MendlerLinSound`, `MendlerConjecture`;
  `CanonicalModel` and `FiniteModelProperty`; `SomehowAdmissible`,
  `SomehowNotNot`, `ClassicalCollapse`; then `Independent s` for the five
  schemas for which an argument is in hand (`noFail`, `orDist`, `bounded`,
  `split`, `linear`).  `Independent delay` and `Independent wait` are
  entered OPEN, with no argument either way.
* **Not taken**: a cut-free sequent calculus and the complexity of the
  decision problem (no route; reported OPEN, not goals); Mendler's Theorem
  4.5 and §4.4 (about PST with one or two signals, not about the calculus);
  his §3 (applications).
* **Why**: soundness, completeness, decidability, the disjunction property
  and a deduction theorem are proved.  Of the standing list only the finite
  model property is missing in its usual form.  The rest are the source's
  own open questions (§5: an axiomatisation of PST; §4.3: the conjecture on
  the `◯`-free fragment) and two of its propositions.  Independence is
  what a reader of a seven-schema axiomatisation asks first.
* **Rests on it**: `statements.md`, the briefs of stage 2, the paper.
* **Cost to reverse**: a stage.

## 2026-12-18 14:51 GMT. Stage 0: the reading of atoms, and exclusion

* **Decided**: atoms stay names with a reading (`Reading S = String → S ×
  Bool`), as in the Lean of 2026-12-17, and Mendler's exclusion axiom
  `¬(a = 1 ∧ a = 0)` is a hypothesis that a reading contributes (`Excl
  lit`), not an eighth schema.  PST itself is the instance of `PSTComplete`
  at his reading.  A reading may also give two atoms the same statement;
  `Same lit` then adds `p ↠ q`.
* **Not taken**: atoms `a = 1`, `a = 0` built into the formulas.  It would
  change `PLLFormula`, which every file of the repository uses.
* **Why**: the logic of all circuits is then closed under renaming of atoms
  and has the disjunction property with no side condition; exclusion is a
  theory over it.
* **Rests on it**: `ValidFor`, `Excl`, `Same`, `PSTComplete`,
  `MendlerConjecture`.
* **Cost to reverse**: a stage.

## 2026-12-18 14:51 GMT. Stage 0: Mendler's schemes, as transcribed

* **Decided**: his two schemes of §4.3 are `MAx.kp` and `MAx.lin`, with `γ`
  flat (his "{∨}-free", in a language without `◯`) and `φ`, `ψ` any
  `◯`-free formulas; "axiomatised" is read as derivability in IPC
  (`IPLND`) from instances, with modus ponens the only rule.  The
  conjecture is stated for a reading that gives no two atoms the same
  statement, with `Excl lit` as hypotheses.
* **Not taken**: reading his `γ` as ∨-free with `◯` allowed (the fragment
  has no `◯`).
* **Why**: the preliminary version's text at the conjecture; the symbols of
  the displayed schemes are lost in the extracted text, and were restored
  from the sentence after them ("if we would allow arbitrary instantiations
  for γ, then the second axiom is interderivable with" linearity) and from
  the first scheme being called a variant of KP.  This reading is the
  operator's; a cold reader checks it at stage 2.
* **Rests on it**: `MAx`, `MendlerConjecture`.
* **Cost to reverse**: a stage.

## 2026-12-18 14:51 GMT. Stage 0: the axiom policy

* **Decided**: theory files of the campaign are within `[propext,
  Classical.choice, Quot.sound]`, as the semantics files they rest on
  (completeness is by Zorn's lemma; the semantics quantifies over all
  executions).  The explorer's core (`step`, the soundness of the moves,
  S2) and each certifier's soundness are held to `[propext, Quot.sound]`
  where the statement does not mention validity; a certifier whose
  conclusion is about `UnboundedValid` inherits `Classical.choice` from
  `unboundedValid_iff_frames`, and is listed as an exception with its
  path.  No `native_decide`.  Pins by `#axioms_within`.
* **Not taken**: a choice-free development.  It would mean a constructive
  completeness proof, which is not known.
* **Cost to reverse**: the campaign.

## 2026-12-18 14:51 GMT. Stage 0: the encoding for the explorer

* **Decided**: formulas are `PLLFormula`; a judgment is a structure of a
  list of formulas and a formula; a move is a rule of `CirND` named by the
  formulas the goal does not give (`impElim φ`, `andElim1 ψ`, `orElim φ ψ`,
  `laxElim φ`) or, for `ax`, by the schema's name, with a Boolean test of
  `InstOf` in `step`.  A countermodel is data: for each disjunct of the
  normal form a frame as two lists of lists of atoms, and a world.
* **Why**: the subframe tableau's instance in this repository
  (`LaxLogic/PLL/SubTab/Explore.lean`) has the same shapes and derives
  `DecidableEq` and `Lean.ToExpr` for them.
* **Cost to reverse**: a stage.

## 2026-12-18 14:56 GMT. Stage 0: a library `PST` in the lakefile

* **Decided**: the campaign's theory files are a `lean_lib` named `PST`
  with an explicit list of modules, in `defaultTargets`; the explorer will
  be `PSTExplore`, not in `defaultTargets`.
* **Not taken**: importing the files from the `LaxLogic` root module.
* **Why**: the subframe tableau's layout in this repository (`SubTab`,
  `SubTabExplore`); the pull request's check then builds the campaign's
  proofs.
* **Cost to reverse**: little.

## 2026-12-18 15:05 GMT. Stages 1 and 2 handed to agents, side by side

* **Decided**: seven agents were started at 15:04, each from a written
  brief: one for the explorer instance (`brief-1-1.md`), six for the goals
  of Prove (`brief-2-1.md`, tasks A to F).  Each writes files of its own
  and no others; each works in the operator's tree and commits nothing.
  The operator builds and checks every result before anything is entered
  PROVED.  The proofs run beside the explorer instance and before the
  reading back, at this risk: a fault found in a statement means the proof
  that rests on it is done again.
* **Not taken**: agents in worktrees of their own.  A worktree of this
  repository is cut from the main checkout's branch (`lax-proof-tools`),
  which has none of the campaign's files, and would need a copy of the
  build.  The reviewer's standing note of 2026-07-19 asks for isolation
  when an agent edits files the operator is editing; here every agent
  creates new files only, and the skill's rule 5 is followed.
* **Not taken**: soundness and completeness before every other goal.
  Both were proved before the campaign (`cirD_iff`), so the fourth check of
  meaning has been run on the rules as they stand.
* **Cost to reverse**: little (an agent can be stopped; its files are its
  own).

## 2026-12-18 17:34 GMT. Entered afterwards: stage 2, goals added

Entered at 17:34 from the commits and the session's record; the decisions
were taken between 15:42 and 16:30.

* **Decided, 15:42** (commit `fa20ac9f`): Mendler's Theorem 4.10,
  `S(PST-I) = MV`, is a goal (`MendlerStandard`,
  `StatementsStandard.lean`), stated under a reading with constants for
  infinitely many signals.  *Why*: the literature search of the morning
  found that the standard part of the fragment is Mendler's theorem, and
  the paper has to credit it and prove it anew.  *Cost to reverse*: little.
* **Decided, 15:54** (commit `26259939`): the calculus of the paper, St,
  has six schemas.  The cold reader of the statements and the agent of task
  F each found that every instance of *wait* is derivable in PLL from
  instances of *bounded*.  So `Independent .wait` is REFUTED, and four
  statements were added (`StatementsSix.lean`): `WaitDerivable`,
  `SixSchemas`, `StComplete`, `IndependenceClassified`.
  *Not taken*: removing *wait* from `CAx`.  The modules of 2026-12-17 and
  every proof of stage 2 are stated for `CAx` with seven schemas;
  `sixSchemas : StD Γ φ ↔ CirD Γ φ` carries every theorem across.
  *Cost to reverse*: a stage (the paper is written for St).
* **Decided, 15:55**: independence of *delay* (task H, `brief-2-3.md`) by
  the model the cold reader proposed, checked by hand by the operator
  before the brief was written.  *Cost to reverse*: little.
* **Decided, 16:17 to 16:30**: for the paper, the theorems of stage 2 are
  joined in `Results.lean` under the names of their statements, with the
  consequences the paper states (`boundedSound`, `validForOr`,
  `validForSomehow`, `conservative`, `mendlerSchemes`) and a file of
  examples (`Results/Examples.lean`).  Formula (4) of Fairtlough and
  Mendler 2003 was predicted by the operator not to be valid; it is valid
  and derivable (`fm4Derivable`), and is not derivable without *delay*
  (`fm4NeedsDelay`).  The wrong prediction is in `statements.md`.

## 2026-12-18 17:34 GMT. Entered afterwards: the paper

Entered at 17:34; the paper was written between about 16:30 and 17:12
(commit `f24e62c9`) and its PDF, version 0.1, sent to the reviewer at 17:14.

* **Decided**: title "An Axiomatisation of Propositional Stabilisation
  Theory"; the library `PSTPaper`, built by `scripts/pst-paper.sh` with the
  kit of the repository's other papers (skill `verso-paper`); eleven
  sections in the order of Fairtlough and Mendler 1997 (semantics, calculus,
  soundness, completeness and decidability, then the theory with exclusion,
  the fragment, independence, special classes, related work); every
  displayed statement printed from the compiled declaration, each result
  marked PROVED with its declaration and its axioms.
* **Decided**: the paper has no author line and no acknowledgements.  The
  kit prints none for any paper of the repository; who the authors are is
  the reviewer's to settle.  *Cost to reverse*: little.
* **Decided: what is cited, and on what basis.**
  * Read, and cited by the numbering of the copy read: Fairtlough and
    Mendler 1997 (the preprint); Mendler 2000, Logic Journal of the IGPL
    (the author's preliminary version); Fairtlough and Mendler 2003 (the
    preprint).  The journals' numbering was not compared.
  * Mendler 2000, Formal Methods in System Design: cited for the
    companion analysis; read in part.
  * Maksimova, Skvortsov and Shehtman 1979 (Medvedev's logic has no finite
    axiomatisation): cited as a theorem of the literature and used as a
    hypothesis; not mechanised, and the paper says so.
  * Punčochář 2016 and 2019, Ferguson and Punčochář 2023: could not be
    got; the one sentence about them rests on bibliographic data.
  * Pawlowski 2026 and Almeida and Knudstorp 2026 (preprints on the
    undecidability of Medvedev's logic): from the arXiv listings only;
    not read.  The title of the first is as the listing has it.
  * Miglioli et al. 1989: not read; cited for the logic it names.
  * Not cited: the docstring of `CircuitSchematic.lean`, written on
    2026-12-17, attributes to Grilletti (AiML 2022) the theorem that
    Medvedev's logic is the logic of the finite distributive lattices
    without top element.  The attribution was written from memory and was
    not confirmed in the literature search of 2026-12-18.  The paper does
    not make it; the docstring is to be corrected (a comment).
  Two sentences of the paper compare definitions and are not mechanised:
  that support in inquisitive logic is forcing in the frames of Section 7,
  and that the axioms of iLC-h are theorems of St.
* **Decided: changes to shared files of the paper kit**, each without
  effect on the other papers unless they use it: `PaperKit/Math.lean` (a
  notation case `"pst"`; script capitals set with `\mathcal`; braces round
  the atom of a stable signal, which TeX refused without),
  `PaperKit/Blocks.lean`, `CLPPaper/Cite.lean` (a command `#cite_suffix`
  for two works of one author in a year; a role `{ncite}` for a citation
  without parentheses), `scripts/verso-tex-pdf.sh` (four script capitals in
  the glyph fallback), `docs/references.bib` (fifteen entries, by
  `scripts/bib-sync.py`).  *Cost to reverse*: little.
* **The first build's faults**, found by reading the draft: four TeX
  errors (a double subscript) and eighteen missing glyphs (script capitals
  in code lines); two works printed as "Mendler (2000)"; citations in
  nested parentheses; an abstract that said all results are mechanised.
  All repaired before version 0.1.

## 2026-12-18 17:34 GMT. Stage 1 checked; two libraries; the package's build

* **Decided, 17:14 to 17:23**: the explorer instance of the agent of stage
  1 is kept whole, after the operator's check (`cost-log.md`, agent 1).
  It is the library `PSTExplore`; stage 3 is `PSTRun`; neither is a default
  target.  The executable `pstrun` is the producer of stage 3.
* **Recorded**: the agent found the build products of the package
  `proof-tools` under `.lake/packages/proof-tools/.lake/build/` out of
  date and rebuilt them (`lake build ProofTools.Explore
  ProofTools.Audit.Rules ProofTools.Audit.Slime`, then `ProofTools.Audit
  LeanCertify`).  No source of the package was touched (its commit is
  `3fa25c0`, as pinned).  It reports `LaxLogic.PLL.SubTab.Explore`, another
  campaign's module, as out of date in this checkout: not rebuilt, not
  ours.
* **Recorded**: the examples of the explorer are in the namespace
  `PLLND.PST.Examples`, which `Results/Examples.lean` also uses.  The two
  files declare different names; a clash would be an error at the first
  file that imports both.

## 2026-12-18 17:34 GMT. Stage 3: what runs, what is certified, and at what level

* **Decided** (statements committed 17:23, `12db55cb`): the "no" side is a
  certificate against validity, a world of a frame for each member of the
  normal form, with the Boolean check `refutes`
  (`LaxLogic/PLL/PST/RunStatements.lean`).  The "yes" side is a Boolean
  decision of validity over the frames only (`FastDecision validB`), run by
  the kernel.  Derivations stay checkable through the explorer's
  certifier, and have no producer: there is no proof search for St.
* **Decided: the certifier certifies a statement about frames**,
  `Refutable φ` (no member of the normal form is true in all frames), and
  not "φ is not valid" or "φ has no derivation".  *Why*: `lean-certify`
  holds every `Certifier` to the list `Harness.config.axioms`, which in
  this repository is `[propext, Quot.sound]`, and the one `Harness.config`
  is in another campaign's file.  The passage from frames to validity is
  the completeness theorem, which uses `Classical.choice`; it is a theorem
  of its own (R2), outside the certifier.  *Not taken*: an exception for
  this certifier in the repository's configuration (it would weaken a
  shared gate); the library's `engine`, which wants a certifier against
  derivability.  *Cost to reverse*: a stage.
* **Decided: the check is built with `toFin` and `finDecEq`** of
  `LaxLogic/PLL/Syntax/FinsetKit.lean`.  Measured at 17:20: the first
  form, with Mathlib's `List.toFinset`, had `Classical.choice` among the
  axioms of the *definition* of the check; with the kit's conversions the
  check, `Refutable` and the six statements are within `[propext,
  Quot.sound]`.  The kernel checks a certificate on a chain of four states
  over three atoms at once.
* **Decided: the level** (in the sense of the method's `certify.md` §3) is
  3 for validity: one of the two sides always answers (R6).  For
  derivations it is 1.
* **Decided: the producer is a program of its own in core Lean**
  (`tools/PSTRun.lean`), which imports nothing of the library: every
  module of the library imports Mathlib, and an executable linked against
  Mathlib is not wanted.  It has its own copy of the normal form; what it
  gets wrong the kernel refuses.

## 2026-12-18 17:34 GMT. Stages 3 and 4 handed to agents; the tutorial's pins

* **Decided, 17:28**: stage 3 to one agent (`brief-3-1.md`), stage 4 (the
  tutorial, its page, the exercises, the user's guide) to another
  (`brief-4-1.md`), side by side, each with files of its own; the look at
  the machine before each was started showed no build running and 70% of
  memory free.  The tutorial page's section on stage 3 is the operator's,
  written when stage 3 is checked.
* **Decided: the tutorial page's pins are held by a script of the
  campaign's own.**  The method's pinned format uses
  `scripts/tutorial_pins.py` and the command `#statement`
  (`ProofTools/Audit/Statement.lean`).  The commit of `proof-tools` pinned
  in this repository (`3fa25c0`) has neither, and the newer `#statement`
  needs `Certify.axiomsOf`, which that commit also lacks.  The library is
  not changed and its pin is not raised by this campaign.  The stand-in:
  each quoted output is a `#guard_msgs` test with a label in a module of
  the library, and `scripts/pst-tutorial-pins.py` writes the page's blocks
  from those tests and checks that they agree.  *Cost to reverse*: little
  (when the pin is raised, the page can be taken over by the library's
  script).

## 2026-12-18 17:34 GMT. The axioms: an independent walk

* **Recorded**: every pin of the campaign is computed by Lean's
  `collectAxioms` (through `#axioms_within`, `#axioms_within_file`,
  `#print axioms`).  From Lean v4.30 on that function can report too few
  axioms for a declaration (lean4 issue 15226: a per-module cache of
  axioms that can be incomplete for an imported inductive type).  The
  repository's toolchain is v4.31.0.  A narrow pin (`[propext]`, or
  `[propext, Quot.sound]`) could in principle be wrong.
* **Checked, 17:30 to 17:32**: an independent walk over the environment,
  with no cache and an inductive block taken as one unit (the audit
  command written for the repository on 2026-11-29, run from a scratch
  file), against `collectAxioms`, for every constant declared in the
  modules `LaxLogic.PLL.PST.*` (1166 constants: the statements, the
  results, the explorer's theory and examples, the statements of stage 3),
  `LaxLogic.PLL.Semantics.*` (772) and `LaxLogic.PLL.Syntax.FinsetKit`
  (55).  Result: the two agree on every constant; no declaration is within
  `[propext, Quot.sound]` by `collectAxioms` and outside it by the walk.
  To be run again on the modules of stage 3 when they are checked.

## 2026-12-18 18:00 GMT. Paused, and resumed on another model

* **The reviewer's words**, 17:56: "Please pause your agents as we are
  about to run out of Fable credits. We will switch to Opus until
  tomorrow when we reset."  Then, about 17:58: "Can you start the effort
  again with Opus agents not Fable please".
* **Done, 17:56**: the agent of stage 3 was stopped before it reported;
  its files were committed as it left them, with `PAUSED.md` (`a7e026d2`),
  and pushed to `medvedev-circuits`.  The agent of stage 4 had already
  reported and been checked.
* **Done, 17:59**: stage 3 handed to a new agent on Opus 5.5, from the
  same brief, told to start from the files as they are, check them before
  building on them, write `measurements.md`, and stop at 90 minutes.  The
  operator from here on is also Opus 5.5 (the session's model changed at
  the reviewer's word).  What a check by the operator is does not change.
* **Cost to reverse**: little.

## 2026-12-18 18:05 GMT. The paper's authors

* **The reviewer's words**: "add me and Mendler as authors".
* **Done**: `authors := ["Matthew Fairtlough", "Michael Mendler"]` in the
  metadata of `PSTPaper/Paper.lean`; Verso prints them on the title page of
  the PDF and the HTML.  No affiliations.  Version 0.2.  This reverses the
  entry of 17:34 ("the paper has no author line").
* **Not done**: contact with M. Mendler; that is the reviewer's.

## 2026-12-18, 23:44 GMT — stage 5: the results left OPEN

The reviewer's words: "No leave it prove the remaining results please"
(in answer to whether to rewrite the description of pull request 132: it
is left as it is).

The results left OPEN by the closing page and the paper, and what is done
with each (the operator's decision; reversible at a word):

| item | decision | why |
|---|---|---|
| decidability of schematic validity | not attempted | for ◯-free formulas it is the decidability of Medvedev's logic (Theorem 7.7 of the paper), open since the 1960s |
| complexity of validity | the reductions and size bounds in Lean; the class on paper, OPEN in the register | Lean and Mathlib have no complexity classes |
| a cut-free calculus and proof search for St | designed and proved in Lean; the ◯-free fragment first (CLAUDE.md rule 8) | brief-5-1.md |
| Circuit-PLL (F&M 1997 §7.1) | after the calculus, ◯-free fragment first | a different logic; *split* fails in its ◯-free fragment (hand check, three-step timing diagram: ¬p, p, ¬p with q at the first step and r at the last) |
| a calculus whose proofs compute bounds | after the calculus | it builds on one |
| literature for all five | brief-5-0.md | before designs are fixed |

Cost to reverse: little (an order of work).

## 2026-12-19, 00:10 GMT — stage 5: what the literature changed

`open-items-literature.md` (agent, 23:46 to 00:03; every citation marked
full text, abstract or memory).  Changes to the entry of 23:44:

* **Schematic validity.**  The decidability of Medvedev's logic is no
  longer simply open: two preprints of September 2026 (Pawlowski, arXiv
  2609.11576; Almeida and Knudstorp, arXiv 2609.13359) claim it is
  undecidable; neither is peer reviewed, and neither proof was assessed.
  The decision not to attempt it stands.
* **Complexity.**  The result on inquisitive logic the brief cited from
  memory does not exist in that paper (method note 13).  On paper, from the
  agent: St⁰ validity is coNP-hard and in AEXPTIME(poly), by the
  translation `p ↦ ¬¬p` of InqB and model checking at a universal model;
  the class stays OPEN in the register.  Not re-checked by the operator.
* **The cut-free calculus.**  A designed witness refutes the operator's
  rule list of `brief-5-1.md`:
  `((p ∨ q) → r) → (s ∨ t) ⇒ (((p ∨ q) → r) → s) ∨ (((p ∨ q) → r) → t)`
  is valid and no rule of the list derives it.  Candidate repair:
  Fjellstad's `HSplitL` (Harrop antecedent).  *Lin* restricted to the
  atoms and implication subformulas of a flat sequent is argued complete
  (the agent's proof, checked by the operator on paper; to be
  mechanised).  Both forwarded to the agent of brief-5-1 at 00:08; the
  design stays its to fix, with reasons in `cutfree-notes.md`.
* **The ◯-free fragment of St** is the inquisitive extension of LC of
  Punčochář (2016) and Ferguson–Punčochář (WoLLIC 2023): to be cited
  beside Theorem 7.7 in the paper.

## 2026-12-19, 03:28 GMT — stage 5, task 2: what was proved, and the next attempt at D2

The agent of `brief-5-2.md` (01:07 to 03:08) stopped under the brief's
five-hour rule with D2 not in sight.  Checked by the operator (register:
`statements.md`, "Stage 5, task 2"): D1, D4, D5 PROVED; C5 of task 1
PROVED (choice-free); flat cut PROVED; D2 and D3 PROVED from the statement
`ClaimW2` about PLL, which is OPEN; its first form `ClaimW` REFUTED.  One
repair by the operator: a definition of `Route.lean` renamed (`DecidesW`),
since it clashed with one of `Reduce.lean`.

**Decision: a second attempt at D2, with *Delay* generalised** to pairs of
`∨`-free formulas that need not be flat.  Why: the agent's account of the
block (`cutfreeo-notes.md`, 03:07) is that the *Delay* comparisons order
only flat formulas at the waiting points, while the waiting chain of a frame
must be ordered on every subformula; its candidate witness O6 needs
`◯ nn c ⊢ ◯c` for the non-flat `c = p ↠ ◯q`.  The generalised schema

    (◯α ↠ ◯β ↠ D) ↠ (((◯α ↠ ◯β) ↠ ◯α) ↠ D) ↠ D      α, β, D ∨-free

is valid on frames (operator's hand proof: by cases on the values of `α`,
`β` at the top running point; when both hold there, the sets of waiting
points where `◯α`, `◯β` hold are up-sets of one chain, hence comparable).
Untrusted evidence: `Run.validB` gives `true` on eight instances with
non-flat bodies and `◯`-goals, and `false` on the control, *Lin* on the
non-flat pair `◯p`, `q` with goal `◯r` (the operator's frame
`𝒞 = {∅, {q,r}, {p,q,r}}`, `ℰ = {∅, {q,r}}`, root the waiting point `∅`).
The results for the calculus with flat *Delay* stay as they are.  Brief:
`brief-5-3.md`.

**Decision: complexity ingredients in parallel** (`brief-5-4.md`): small
countermodels for `∨`-free formulas (chains of subsets of `n` atoms have at
most `n + 1` members), and the reduction of classical validity by
`p ↦ ¬¬p` (Gödel and Gentzen) for `∨`-free, `◯`-free formulas, proved on
frames (every point sees the one top running point).  Together, on paper:
validity of `∨`-free formulas of St is coNP-complete.  The class stays
OPEN in the register.

Cost to reverse: little (an order of work; the design change lives in new
statements, committed before any proof).

## 2026-12-19, 03:47 GMT — stage 5, tasks 4 and 5

Task 4 (complexity ingredients) checked and committed (`statements.md`,
"Stage 5, task 4"): X1, X2 PROVED; coNP-completeness of `∨`-free validity
on paper, the class OPEN in the register.  Task 5 started: the `◯`-free
fragment of Circuit-PLL (`brief-5-5.md`), the item of the 23:44 entry,
begun beside task 3 since it shares no files with it.  Its definition is
the word semantics of F&M's proof of their Proposition 7.3; the reduction
from timing diagrams stays F&M's.  Cost to reverse: little.

## 2026-12-19, 04:09 GMT — stage 5, task 3: completeness and cut PROVED

The agent of `brief-5-3.md` proved D2 and D3 for the calculus `H` of task 2
unchanged, by a canonical frame built from `H` itself (saturated
underivable sequents; running nodes with flat goals, waiting nodes with
goals `◯B`), not through PLL.  The operator's proposed generalisation of
*Delay* was not adopted: the proof does not need it (the agent's choice,
which the brief allowed; recorded in `Statements2.lean` and the notes).
Checked by the operator (register: `statements.md`).  So the calculus `H`
for St is sound, complete, cut-free with cut admissible, analytic, and
decidable by a choice-free proof.  `ClaimW2` stays OPEN; nothing rests on
it.

## 2026-12-19, 04:12 GMT — stage 5, task 5: the ◯-free fragment of Circuit-PLL

E1 to E6 PROVED, *split* REFUTED for it, in the word semantics of F&M's
Proposition 7.3 (`statements.md`, "Stage 5, task 5").  No scheme of F&M's
list failed.  What stays open about Circuit-PLL: a complete axiomatisation
of the `◯`-free fragment (F&M's "L* + ¬¬A ⊃ A for atoms", L* not
obtained), the mechanisation of the reduction from timing diagrams to
words, and all of Circuit-PLL with `◯` (F&M state its axiomatisation as
open).  Next: the bounds calculus (Mendler's conjecture), then the paper.

## 2026-12-19, 04:57 GMT — stage 5, task 6: bounds; the paper at 0.4 (first written as 04:58, not read from the clock; corrected)

Task 6 checked (`statements.md`, "Stage 5, task 6"): Mendler's conjecture
PROVED for the Horn fragment by the calculus `BND` (PLL with *join* and
*race*), and REFUTED for `BND` on his elementary formulas (discrete time:
the least bound of `◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)` is `s ↦ s ∸ 1`).  Open: a
calculus complete for the elementary formulas, a realiser for *delay*, a
calculus with extraction for all of St.  The brief's phrase "for an
injective reading" in B2 was too weak (REFUTED as worded); the agent
proved the version with distinct signals, which is what was meant.

The paper at 0.4 (`a4e3dac4`): two changes of the operator to the agent's
text, Cook (1971) cited for the hardness argument, and the remark that
*Delay* restricted to atoms suffices made OPEN (no Lean check).  The
bounds results go into 0.5.  Cost to reverse: little.

## 2026-12-19, 09:26 GMT — stage 5, task 9: closure and core under substitution (the reviewer's word)

The reviewer's words (2026-12-19, copied): "There's something incoherent
about the way you present the relationship. Between ST and Medvedev logic.
You say, you give an axiomatization of ST, which is not closed under
substitution, and then you say that Medvedev's logic is the one that you
get by adding all substitution instances. But that would give an
axiomatization of Medvedev's logic, which we know doesn't have an
axiomatization. So the characterization of Medvedev's logic must be a
semantic one, and indeed you give one, but you don't tie it in the way I
would expect. [...] So you need to sharpen that one up and explain it
better, I think. Whether there's a lean proof, I'm not sure. Have you
formalized Medvedev's logic in lean? So a report on all of those, please,
and an explanation of the apparent contradiction."

Decided: the paper is at fault in exposition, not in mathematics.  ML is
the *core* of St₀ (largest substitution-closed subset), never contrasted in
the paper with the *closure* (St with a rule of substitution).  The closure
is LC with ◯ read as ¬¬ (argued on paper: the instance `[p ↠ q | q ↠ p] r`
of *linear* with `r := (p ↠ q) ∨ (q ↠ p)` gives Dummett's formula; *bounded*
with `α := std C` gives `¬¬C ↠ ◯C`; every schema of St under `nn` is a
theorem of LC).  So ML ⊊ St₀ ⊊ LC.  Statements C1–C7 in
`LaxLogic/PLL/PST/Closure/Statements.lean`; an Opus agent proves them
(brief-5-9).  The paper (0.6) gets a subsection "Closure and core" in §8,
the recursion-theoretic tie (ML co-r.e., so r.e.-axiomatisable iff
decidable), the Lean status of the two undecidability preprints, and
"members of ML" for "theorems of ML".  Whether to download and read the
preprints' Lean is put to the reviewer (a download; building it runs
untrusted code, which stays the reviewer's).  Cost to reverse: little.

## 2026-12-19, 11:56 GMT — stage 5, task 10: the undecidability of ML (the reviewer's word)

The reviewer's words (2026-12-19, copied), answering "Want me to download
Pawłowski's Lean repository from GitHub, and the Almeida–Knudstorp
documentation zip from Almeida's website, and read them (not build them)?":
"Yes read and if possible build on the formalisation you have already built
this should be a relatively small modification and may just go via an
intermediate correspondence theorem. That would be best. Simplify the
original proof as far as you can. Use the Utrecht code"

Downloaded, 2026-12-19 11:47 GMT, into
`/Users/matthew/Downloads/papers/pst-campaign/` (outside the repository;
nothing run from there):

| file | source | size |
|---|---|---|
| `abs/2609.13359.pdf` | arxiv.org/pdf/2609.13359 (Almeida, Knudstorp, v1) | 284382 |
| `abs/2609.11576.pdf` | arxiv.org/pdf/2609.11576 (Pawłowski, v1) | 553244 |
| `abs/*.html`, `abs/undmed.html` | the two arXiv abstract pages; rodrigonalmeida.github.io/blog/undmed | 39673, 40661, 15763 |
| `almeida-knudstorp-zip/Undecidability_of_Medvedev_documentation.zip` | rodrigonalmeida.github.io/projects/Undecidability_Documentation/ | 1765170 |
| `medvedev-lean-src/medvedev-lean/` | git clone of github.com/Haptism89/medvedev-lean, head `516e30a2` (2026-09-11) | 716K |

The zip holds notes, two transcripts and `medvedev-undecidability-lean.tar.gz`
(13 Lean files, 4339 lines, Lean v4.33.0, core only, no Mathlib), unpacked
into `almeida-knudstorp-zip/lean/ml/`.

* **"The Utrecht code"** is read as Almeida and Knudstorp's.  Neither
  preprint is from Utrecht: Almeida and Knudstorp are at the ILLC,
  University of Amsterdam (the Dutch one); Pawłowski is at Ghent.  Cost to
  reverse: little.
* **What their Lean proves.**  For a tile set `W`: `W` tiles a torus iff
  some nonempty `W' ⊆ W` has `NotML (P_{W'}) (D_{W'})`, where `NotML` is an
  opaque predicate and the canonical-formula criterion (their Theorem 2.16,
  from Bezhanishvili–Bezhanishvili, their Theorem 2.12) is a hypothesis
  `IsCanonicalCriterion NotML`.  No formulas, no ML, no computability.  The
  missing piece is exactly the correspondence theorem the reviewer
  expected: U1, `¬ KripkeValid α(P, r, D) ↔ Cover P D`, for our ML.
* **Scan of their files** (bytes read by a script, not grep): UTF-8, no NUL
  bytes; the only executable construct is a `by_contra` tactic macro; no
  `#eval`, `IO`, `elab`, `initialize`, `sorry`, `axiom`, `native_decide`.
* **Licence.**  None in the archive; the project page says "All right
  reserved".  Pawłowski's repository is Apache-2.0.  So their files are not
  put into this public repository, and nothing derived from them is pushed,
  until the reviewer decides (asking the authors is the reviewer's act).
  U1 and its proof are ours and are pushed.  Cost to reverse: little.
* **Building their code** was refused by the session's permission check
  (11:52 GMT): building downloaded code stays the reviewer's.  It is put to
  the reviewer; nothing that needs it is started before the answer.
* **The simplification asked for**, in the part that is ours: U1 goes from a
  countermodel straight to a cover on a whole Medvedev frame (a countermodel
  at a world `E` is cut down to the frame on the points of `E`), so their
  closed upset `S`, Theorem 2.12 in its general form, Lemma 4.1 and
  Corollary 4.2 are not needed.  Simplifying their tiling proof waits for
  their code to be built.
* **The reduction to one formula.**  With U1, Theorem 10.1 reads: `W` tiles a
  torus iff `⋀_{∅≠W'⊆W} α(P_{W'}, D_{W'}) ∉ ML` (ML is closed under ∧ both
  ways).  Its computability, and Gurevich–Koryakov's undecidability of
  periodic tiling, stay unmechanised.

Statement U1 in `LaxLogic/PLL/PST/Undecidability/Statements.lean`; an Opus
agent proves it (brief-5-10).

## 2026-12-19, 12:35 GMT — stage 5, task 10: the join to Almeida and Knudstorp's Lean

**The reviewer's word**, given through the permission prompt for the one
command that builds their code: "Permission granted for this exact command
only".  Asked before it, whether moving to Apache-2.0 on the remote branch
would allow the build at once: answered that the licence governs pushing
their code, not building it, and that their code (core Lean only) is the
short route.

**Done.**

- Their sources (`_out/akport`, a copy of the zip's `lean/ml/` with our
  `lean-toolchain`; zip sha256 prefix `66eb98e07f21a392`) build unchanged
  under v4.31.0: 12 jobs, no errors.  Scan before: no `axiom`, `sorry`,
  `native_decide`, `implemented_by`, `extern`, `unsafe`.
- U1 was checked before the join (statements.md, "Stage 5, task 10").
- The join, `_out/akbridge/Bridge.lean` (about 260 lines, ours), compiled
  against their built modules (`LEAN_PATH` extended; nothing of theirs
  copied into the repository).  It skips their Corollary 4.2, Lemma 4.1 and
  the hypothesis `IsCanonicalCriterion`: U1 already has their `EPD` form,
  so `epd_iff_cover` (a dictionary, condition by condition) and U1 give
  `notML_iff_epd`, and with their Lemmas 6.1 and 7.1 and Propositions 8.5
  and 9.4, `tiling_iff_not_ML` (U2 in statements.md).
- Checks: `#print axioms` [propext, Classical.choice, Quot.sound]; the
  narrowed pin `[propext, Quot.sound]` fails; the independent axiom walk
  agrees with `collectAxioms` on the join and on all 776 constants of
  their modules and ours (111 outside [propext, Quot.sound] both ways, 0
  false greens); own inputs: one tile coloured 0 on every edge tiles the
  1 × 1 torus, so some canonical formula is not in ML; one tile with west 0
  and east 1 has no tiling, so the canonical formula of the whole set is
  valid, a theorem of ML got through the reduction.

**Not tracked, and why.**  The join imports their code, which has no
licence ("All right reserved" on the project page).  The bridge, the test
file and the audit file are kept in `_out/akbridge/` and copied to
`~/Downloads/papers/pst-campaign/ak-bridge/` beside the downloads, so that
they survive the worktree.  Whether to track the bridge (it contains none
of their code), to vendor their code, or to ask the authors for a licence
is the reviewer's.  Cost to reverse: little.

**Still not mechanised**: the undecidability of periodic tiling (Gurevich
and Koryakov 1972, cited by both preprints) and the computability of the
map from tile sets to formulas; so "ML is undecidable" follows on paper
from U2 and a cited theorem, and is not stated in Lean.

## 2026-12-19, 13:10 GMT — stage 5, task 11: effective versions

**The reviewer's word**, copied: "What can you do to reduce the dependency of
theorems or definitions on choice, as per standing style guides? Pavel wil be
interested in effective procedures as I am."

**Where choice entered** (`#axiom_path`, before 13:10): St's decision procedure
`Run.validB` is within [propext].  Everything about ML carries choice, for three
reasons: (1) `canon` is not a program (`Finite.equivFin` to number the subsets,
`Classical.dec` on `D` and on `IsUpperSet`); (2) U1's proof picks an enumeration
(`Nonempty.some`); (3) the semantics splits cases on forcing
(`medvedev_force_iff`, `cax_sound`: `Classical.propDecidable`).  And a finding:
`atomName` reaches `Classical.choice` through core's `String.toList` (a proof
about UTF-8 decoding in `Init.Data.String.Decode`), so every formula built with
it does, whatever the mathematics.  `String.ofList` and `"u" ++ Nat.repr m` do
not.

**Decided**: statements M1 to M5 in `Effective/Statements.lean` (the file's
header lists them, with the axioms each is to be proved within).  Every
definition is a program within [propext] (the file bound; [] was tried first and
failed: the bit operations of core `Nat` use `propext`).  The classical steps are
isolated in M3 to M5: a world of `KripkeValid` is an arbitrary set, and from
"not valid" to a certificate is `¬ ∀ → ∃`.  The checker's soundness, M2, is to
be within [propext, Quot.sound], the standing set for certifiers.  Cost to
reverse: a stage.

**Screen** (`_out/op6/EffScreen.lean`, designed cells): p ∨ ¬p has the
certificate (2 points, p at {0}, world {0,1}), checked by `decide` in the
kernel; `mlCheckN` gives (valid, refuted) on 1 and 2 points; p → p valid on 1
and 2; the canonical formulas of the 1-point poset and the 2-chain are refuted
on 1 and 2 points respectively (and the 2-chain's survives on 1), as A–K's
theory predicts; a certificate for the first checked by `decide`.  One fault
found and repaired before the commit: `mlCheckN` enumerated valuations per
occurrence of an atom (4^30 on the 1-point canonical formula, the interpreter
hit its memory cap); it now takes each atom once.

**Next**, not begun: the tile side as our own program (Φ(W), one formula per
tile set, W tiles a torus iff Φ(W) ∉ ML), which would remove the dependence
on Almeida and Knudstorp's unlicensed code except for their Propositions 8.5 and
9.4; and `atomName` rebuilt without `String.toList`.

## 2026-12-19, 13:25 GMT — stage 5, task 11: results; labels; a library

**M1 to M5 PROVED** (`statements.md`, "Stage 5, task 11", with the
operator's checks).  M2, the soundness of the checker, is within
[propext, Quot.sound]; the others carry choice where the statements file put
it.

**Relabelled.**  The statements were E1 to E5 in the files of 13:10, and in
the messages of commits `34386b22` and `6c2c4d56`; task 5 already has E1 to
E6.  They are M1 to M5 from now on (the Lean files, brief 5-11, this file's
entry of 13:10, the board).  The commit messages keep the old labels.  Cost
to reverse: little.

**A library, `PSTUndec`**, not in defaultTargets, for the modules of tasks 10
and 11: the Undecidability modules had been built only through `PSTPaper`'s
imports, so the nightly integrity build (every `[[lean_lib]]`) did not check
them on their own.  Cost to reverse: little.

**Found on the way.**  (1) The end-to-end refutation `¬ KripkeValid φ` from a
certificate carries choice through M3, though the check does not: the
choice is in `KripkeValid`'s worlds being arbitrary sets.  A statement of ML
over masks only (or over decidable sets) would remove it; not done.  (2) The
instance trap on `Q.Pt` (`statements.md`).

## 2026-12-19, 15:31 GMT — stage 5, task 12: the tiling reduction as a program; `atomName` rebuilt (the reviewer's word)

**The reviewer's word**, copied: "Y", answering "Shall I go on with step 4 and
the `atomName` rebuild here?" (step 4: the tile side of the reduction as our own
program, `W ↦ Φ(W)`, so that the dependence on Almeida and Knudstorp's code
shrinks to their Propositions 8.5 and 9.4).

**`atomName` rebuilt** (`LaxLogic/PLL/Semantics/Circuits.lean`).  By recursion,
`atomName a 0 = "b" ++ a`, `atomName a (i + 1) = "a" ++ atomName a i`: the same
strings as before, built by `++` and not through `String.toList`.  Its
injectivity is proved by `String.append_right_inj` and the first byte
(`atomName_head_ne`).  Pins: `atomName` within [propext], `atomName_inj` within
[propext, Quot.sound]; before, both carried `Classical.choice` (the finding of
13:10).  Found on the way, core v4.31: `String.ofList_injective`,
`String.ext`, `String.toList_injective` carry choice; `String.append_right_inj`,
`String.append_left_inj` do not; `String.ofList` uses no axiom.  Checked: the
105 modules that import `Circuits` (directly or not), less the two Verso papers
and `Audit.Production` (the nightly build has them), rebuilt by target, 79
modules, exit 0; the three `Play/` files elaborated, no errors.  No proof
unfolded `atomName` but `atomName_inj`'s own.  Cost to reverse: little.

**Task 12, statements** (`LaxLogic/PLL/PST/Effective/Tiling.lean`, T1 to T7;
the labels B, C, D, E, L, M, R, U, X are taken).  A tile is four colours, a tile
set a list without repetitions; `P_W` a Boolean table on `19 + 4 |W|` points;
`D_W` the list of pairs of masks of the cuts of the notes' §7.2–§7.4;
`ρ_W = canonE (P_W) 0 (D_W)`; `Φ(W) = ⋀_{∅ ≠ W' ⊆ W} ρ_{W'}`.  Their
Propositions 8.5 and 9.4 are typed obligations (`Prop85`, `Prop94`), parameters
of T6 (rule lean-2: an open case is a parameter, never a sorried theorem).
Decided:

* **The source of record is their notes** (`notes_on_undecidability_medvedev_logic
  (2).pdf`, 8 September 2026, 35 pages, in the documentation archive of 11:47),
  which their Lean follows, numbering included.  Their arXiv preprint (v1, §3)
  differs: tile points only for `t ∈ W_{ij}`, four tile sets by parity.  Cost to
  reverse: a stage.
* **A tile set is a list without repetitions** (`W.Nodup` in `Prop94` and T6).
  Found from the structure before any proof: with a tile listed twice, `P_W` has
  a tile point for each copy, and a cover (onto) needs a tiling that uses both
  copies; their Proposition 9.4 is about a set.  For any list, apply `Φ` to
  `W.eraseDups`.  Cost to reverse: little.
* **Φ is a program and not a feasible one**: for one tile `P_W` has 23 points and
  86 630 upsets, so `ρ_W` has about `1.5 · 10¹⁰` conjuncts (two tiles: 27 points,
  1 341 230 upsets).  So the screen tests the parts (`P_W`, `D_W`, the grid
  checker) and not `Φ`.
* **T7**, `PER` as `Σ⁰₁` with a decidable matrix (`checkGrid`), added so that both
  sides of the reduction are effective: with T6 and M5, and Gurevich–Koryakov
  (not mechanised), ML is `Π⁰₁`-complete, on paper.

**Screen** (`_out/op7/TileScreen.lean`, three designed cells: one tile
coloured 0, which tiles the 1 × 1 torus; one tile with west 0 and east 1,
which tiles nothing; two tiles that tile the 2 × 1 torus).  `P_W` a partial
order rooted at 0 on all three (a Boolean check over all triples); the covers
of `g_{H₀}`, `R₀₀`, `T_{10,0}`, `T_{11,0}` as in §7.1; `6 + 4 + 8 |W|` cuts; every
pair of `D_W` a pair of upsets; each cut's `U ∖ V`, `V ∖ U` and complement as
the notes state them (serial `H₀ → H₁`: `{g_{H₁}}`, `{R₀₀, R₁₀}`, `{r, R₀₁}`;
compatibility, horizontal `(0, 0, 0)`: `{R₀}`, `{T_{00,0}}`,
`{r, d_{H₀}, g_{H₀}} ∪ G^H`, with `G^H = {T_{10,0}}` for the first cell, empty for
the second, `{T_{10,1}}` for the third); the grid checker accepts the 1 × 1 and
2 × 1 tilings (one by `decide`) and rejects four wrong rectangles.

**Next**: three Opus agents from brief 5-12, side by side: A, T1 to T4
(`Effective/TilingFormula.lean`); B, T5 and T7 (`Effective/TilingGrid.lean`);
C, `Prop85` and `Prop94` from Almeida and Knudstorp's Lean, local only
(`_out/akbridge/TilingBridge.lean`).  T6 is the operator's, joining them.

## 2026-12-19, 15:50 GMT — stage 5, task 12: results; the local join

**T1 to T7 PROVED** (`statements.md`, "Stage 5, task 12", with the operator's
checks of 15:43): two Opus agents (A: T1 to T4; B: T5, T7) and the operator
(T6).  T1, T2, T5 and T7 are within [propext, Quot.sound].  Both agents had
proved `testBit_maskOf` and `maskOf_lt`, the same statements, in the same
namespace; the operator kept B's and made `TilingFormula` import `TilingGrid`
(found before the join would have failed on import).  Cost to reverse: little.

**Their Propositions 8.5 and 9.4 for our objects, locally** (agent C;
`_out/akbridge/TilingBridge.lean`, about 800 lines, ours, not tracked: it
imports their unlicensed Lean; copied to
`~/Downloads/papers/pst-campaign/ak-bridge/` beside the earlier join).
`prop85 : Prop85` from their `epd_to_tiling`, `prop94 : Prop94` from their
`prop_9_4`, with their tile type `{i : Nat // i < |W|}` (not `Fin`).  The
dictionary: an order isomorphism between their `Pt` and our `(PW W).Pt`
(their `ple` is our `leW` exactly, under the numbering of the statements
file); `Cover` transported along an order isomorphism (a general lemma,
`cover_map`); their `DW` against our `decodeD (DW W)`, cut by cut in both
directions; their tilings against ours.  The agent found no mismatch between
our `P_W`, `D_W` and theirs.  With T6, the operator's
`tiling_iff_not_ML_program`:

    W.Nodup → (Tiles W ↔ ¬ KripkeValid (Phi W))

PROVED locally, [propext, Classical.choice, Quot.sound], with nothing assumed.
Checked: compiled against their built modules (exit 0, no errors; 16 lint
warnings); a byte scan (no `sorry`, `native_decide`, `axiom`,
`implemented_by`); an independent walk of the axioms of `prop85`, `prop94`
and the join (cones 5949, 6098, 10160 constants) agreeing with
`collectAxioms` on each; own inputs: one tile coloured 0 has `Φ` outside ML,
one tile with west 0 and east 1 has `Φ` in ML, both now with no hypotheses.

So, of Almeida and Knudstorp's work, our public repository uses nothing; the
local join uses their Propositions 8.5 and 9.4 and nothing else (not their
`P_W`, `D_W`, Lemma 6.1, Lemma 7.1, Corollary 4.2 or the criterion).
Tracking the join waits, as before, on their licence (the reviewer's).  Still
not mechanised: the undecidability of `PER` (Gurevich and Koryakov 1972).

## 2026-12-19, 17:36 GMT — paper 0.8 (the reviewer's word)

The reviewer's words, to "Shall I add this to the paper as version 0.8?":
"Y, make it 0.8".

Decided: the results of tasks 11 and 12 enter Section 8, "Axiomatisation
and decision", as Theorems 8.12 (the criterion, numbered now), 8.13 (ML is
`Π⁰₁`; the check), Proposition 8.14 (PER is `Σ⁰₁`), Proposition 8.15 (the
lemmas of the reduction) and Theorem 8.16 (their Theorem 10.1 given 8.5 and
9.4); the local join is described and not printed, as in 0.7.  The theorems
are restated with their types written out in `Effective/Results.lean`
(for `{stmt}`, as `Undecidability/Results.lean`), each with an `example`
against the named statement and its pin.  The paper's notation table
(`PaperKit/Math.lean`, `pstCase?`, under `"pst"` only) prints `Φ(W)`,
`ρ_W`, `P_W`, `Cover(P_W, D_W)`, `W ∈ PER`, `W|_s`.  Abstract, table of
results, the paragraph on choice and "Related work" brought into line.
Cost to reverse: little (text).
