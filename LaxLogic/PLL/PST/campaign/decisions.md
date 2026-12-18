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
