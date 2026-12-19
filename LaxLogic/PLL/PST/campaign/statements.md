# PST: the statements

Every statement the campaign cites, with its status.  Status is exactly one
of **PROVED** (checked by the kernel, no `sorry`, within the bound of its
file), **REFUTED** (the negation is proved, or a countermodel is checked by
the kernel), **OPEN** (everything else; in Lean as a named proposition, never
as a theorem with `sorry`).

Brought up to date on 2026-12-18 after 17:32 GMT, at commit `12db55cb` of
the campaign's branch; the entries of S3 (stage 3) were entered before their
proofs and are OPEN until the operator has checked them.

The statements are named propositions, each committed before its proof:
`LaxLogic/PLL/PST/Statements.lean` (the first act's goals),
`StatementsStandard.lean` and `StatementsSix.lean` (added in stage 2),
`RunStatements.lean` (stage 3).  The proofs are joined in
`LaxLogic/PLL/PST/Results.lean`, one theorem for each statement, each with
its pin (`#axioms_within`).  What was proved before the campaign is in
`record.md` §5 and is not repeated here.

The axiom policy: theory files within `[propext, Classical.choice,
Quot.sound]`; the explorer's core and the certifier of stage 3 within
`[propext, Quot.sound]`; no `native_decide` (`decisions.md`, 14:51).  The
axioms given below are those `#axioms_within` allows and `#print axioms`
printed.  Both rest on Lean's `collectAxioms`, which can report too few
axioms from Lean v4.30 on (lean4 issue 15226); on 2026-12-18 an independent
walk over the environment, with no cache and an inductive block taken as
one unit, gave the same axioms as `collectAxioms` for every constant of the
modules `LaxLogic.PLL.PST.*` (1166 constants), `LaxLogic.PLL.Semantics.*`
(772) and `LaxLogic.PLL.Syntax.FinsetKit` (55): no difference
(`decisions.md`, 17:32).

Notation: `↠` implication, `◯` the modality, `¬A` is `A ↠ ⊥`; `std C := ¬¬C ↠
◯C`; `[X | Y] D := (X ↠ D) ↠ ((Y ↠ D) ↠ D)`.  ∨-free: no `∨`.  Flat: no `∨`,
no `◯`.  ◯-free: no `◯`.

"Screened by `decide`" means: the proved decision procedure `decide
(UnboundedValid …)`, evaluated compiled.  That is evidence, not a kernel
check.

## Definitions the statements are about

Read these first: no tool checks that they say what is meant.  "Read back"
is the cold reader's report, `readback.md`, with the operator's comparison
at its end.

| definition | Lean name, file | the source's item | read back |
|---|---|---|---|
| formulas | `PLLFormula`, `LaxLogic/PLL/Syntax/Formula.lean` | Mendler 2000, §2.1, without `true` and with named atoms | yes; no difference |
| judgments | a list of formulas and a formula | none | |
| the family of rules | `CirND`, with `Schema`, `InstOf`, `Statements.lean` | none: designed | yes; `InstOf` and `CAx` agree constructor by constructor |
| the calculus the theorems are about | `CAx`, `CirD`, `LaxLogic/PLL/Semantics/CircuitLogic.lean`; `StD`, `StatementsSix.lean` | none: designed | `CAx`, `CirD` yes; `StD` not read back |
| executions, readings, solutions | `Exec`, `shift`, `Reading`, `LSol`, `LSolves`, `Circuits.lean`, `CircuitsLax.lean` | Mendler 2000, §2.2 | yes; no difference |
| validity | `UnboundedValid`, `CircuitLogic.lean`; `ValidFor`, `Statements.lean` | Mendler 2000: `φ ∈ PST` | yes; no difference |
| what a reading says of its atoms | `Excl`, `Same`, `Statements.lean` | Mendler 2000: `¬(a = 1 ∧ a = 0)` | yes; the reader shows that `Same` is needed when the reading is not injective |
| the ◯-free schemes | `IAx`, `MAx`, `IpcD`, `Statements.lean`; `IPLND`, `LaxLogic/PLL/ND/NDCore.lean` | Mendler 2000, §4.3 | yes; no difference |
| constraint models, forcing | `ConstraintModel`, `force`, `LaxLogic/PLL/Semantics/Kripke.lean` | Fairtlough and Mendler 1997, §3 | yes; no difference |
| frames, truth at a world | `Tr`, `IsFrame`, `TrueIn`, `CircuitFrames.lean` | none | yes; no difference |
| the finite model | `canonVal`, `canonModel`, `Statements.lean`; `upModel`, `CircuitSchematicFrames.lean` | none | yes; no difference |
| Medvedev's logic, the standard part | `FiniteProblemValid`, `LaxLogic/PLL/Semantics/Circuits.lean`; `ManySignals`, `StandardFor`, `StatementsStandard.lean` | Mendler 2000, §4.3, Theorem 4.10 | not read back |
| a certificate against validity | `Point`, `Point.refutes`, `refutes`, `Refutable`, `RunStatements.lean` | none | not read back (no item of a source) |

## The statements

### S1. The soundness of the moves

    soundND : sys.SoundT CirJ.ND

where a move applies at a judgment and each of its premises has a derivation
in the family `CirND`, so has the judgment.  `LaxLogic/PLL/PST/Explore.lean`.
Source: none.  Status: **PROVED**, `[propext]`.

### S2. Every derivation of the family is a derivation of the proof system

    famToDer : ∀ {Γ φ}, CirND Γ φ → Nonempty (Explore.Der sys ⟨Γ, φ⟩)

`LaxLogic/PLL/PST/Explore.lean`, with the two round trips `mapOut_toDer` and
`toDer_mapOut` (the passage between a derivation of the explorer and a
derivation of the family is a bijection).  Source: none.  Status:
**PROVED**, `[propext]`.

### G1. The schemas by name are the axioms; the family is the calculus

    InstOfIff :  ∀ χ, CAx χ ↔ ∃ s, InstOf s χ
    CirNDIff  :  ∀ Γ φ, Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ

Source: none.  Screened: by inspection, constructor against constructor.
Status: **PROVED**: `instOfIff`, no axioms; `cirNDIff`, `[propext]`.

### G2. PST is axiomatised

    PSTComplete :
      ∀ S (lit : Reading S) φ,  CirD (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ
    PSTCompleteInjective :
      ∀ S (lit : Reading S), Function.Injective lit →
        ∀ φ,  CirD (Excl lit) φ ↔ ValidFor lit φ

where `ValidFor lit φ := ∃ d : LSol φ, ∀ V : Exec S, LSolves lit φ d V`,
`Excl lit` is the set of `¬(p ∧ q)` for atoms `p`, `q` that give one signal
the two values, and `Same lit` the set of `p ↠ q` for atoms read alike.

Source: Mendler 2000, §5, where a complete axiomatisation of PST is left as
future work; no theorem to compare with.  Screened: at the reading `pos`
(each atom its own signal) the statement is `cirD_iff` with
`unboundedValid_iff_universal`.  With `E := ¬(p ∧ q)`, by `decide`:
`E ↠ (¬¬p ↠ ¬q)` valid; `E ↠ [¬p | ¬q] r` valid; `E ↠ ¬p ∨ ¬q` not valid;
`[¬p | ¬q] r` not valid.  All four as predicted.  Status: **PROVED**:
`pstComplete`, `pstCompleteInjective`, `[propext, Classical.choice,
Quot.sound]`.

### G3. The ◯-free fragment

    FragmentComplete :
      ∀ φ, isIPL φ → (IpcD IAx ∅ φ ↔ UnboundedValid φ)
    FragmentCompleteFor :
      ∀ S (lit : Reading S) φ, isIPL φ →
        (IpcD IAx (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ)
    MendlerLinSound :
      ∀ γ φ ψ, Flat γ → UnboundedValid ((((φ ↠ ψ) ↠ γ) ∧ ((ψ ↠ φ) ↠ γ)) ↠ γ)
    MendlerConjecture :
      ∀ S (lit : Reading S), Function.Injective lit →
        ∀ φ, isIPL φ → (IpcD MAx (Excl lit) φ ↔ ValidFor lit φ)

where `IpcD Ax Γ φ` is: `φ` has an `IPLND` derivation from a list of formulas
each in `Γ` or an instance of `Ax`;

    IAx   split   (A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ)      A flat; φ, ψ ◯-free
          linear  [α ↠ β | β ↠ α] D                     α, β, D flat
    MAx   kp      (γ ↠ φ ∨ ψ) ↠ (γ ↠ φ) ∨ (γ ↠ ψ)      γ flat; φ, ψ ◯-free
          lin     (((φ ↠ ψ) ↠ γ) ∧ ((ψ ↠ φ) ↠ γ)) ↠ γ    γ flat; φ, ψ ◯-free

Source: Mendler 2000, §4.3, the conjecture after Theorem 4.10 (page 26 of
the preliminary version).  Screened, by `decide`, thirteen cells for the
translation on which the proof is planned (the images of the schemas with
`◯`, of four theorems of PLL and of two other valid formulas are valid; the
translation is the identity on a ◯-free formula), and: `lin` with `◯` inside
`φ` and `γ` an atom, valid; `lin` with `φ := std r`, `γ := std q`, not valid
(so flatness of `γ` is needed once `φ` is not flat); `kp` with `γ := ¬p`,
valid; `lin` with `γ := (p ↠ q) ∨ (q ↠ p)`, not valid.  All as predicted.
Status: **PROVED**: `fragmentComplete`, `fragmentCompleteFor`,
`mendlerLinSound`, `mendlerConjecture`, each `[propext, Classical.choice,
Quot.sound]`; with them `conservative` (St is conservative over the ◯-free
calculus) and `mendlerSchemes`, `mendlerLinDerivable` (the two schemes of
Mendler and the two of `IAx` derive each other), `[propext, Quot.sound]`.

### G4. The finite model property

    CanonicalModel :
      ∀ 𝒱 φ, Over 𝒱 φ → (UnboundedValid φ ↔ ∀ w, (canonModel 𝒱).force w φ)
    FiniteModelProperty :
      ∀ φ, ¬ UnboundedValid φ →
        ∃ M : ConstraintModel, Finite M.W ∧
          (∀ ψ, UnboundedValid ψ → ∀ w, M.force w ψ) ∧ ∃ w, ¬ M.force w φ

Source: none for this logic; the form is that of Theorem 4.6 of Fairtlough
and Mendler 1997.  Screened: by the argument from `IsTruth.force_iff` at the
identity substitution, `exists_derivable` and `frameValid_of_proper`; no
cell.  Status: **PROVED**: `canonicalModel`, `finiteModelProperty`,
`[propext, Classical.choice, Quot.sound]`.

### G5. Mendler's Propositions 4.1 and 4.2

    SomehowAdmissible :  ∀ φ, UnboundedValid (◯φ) → UnboundedValid φ
    SomehowNotNot     :  ∀ φ, CirD ∅ (◯φ ↠ ¬¬φ)
    ClassicalCollapse :  ∀ φ, CirD {¬¬φ ↠ φ} (◯φ ↠ φ)

Source: Mendler 2000, Proposition 4.1(ii); Proposition 4.2 and the sentence
after it.  Screened: `◯(p ∨ q) ↠ ¬¬(p ∨ q)` valid, by `decide`.  Status:
**PROVED**: `somehowAdmissible`, `[propext, Quot.sound]`; `somehowNotNot`,
`classicalCollapse`, `[propext]`.  Added in stage 2, for an arbitrary
reading (Proposition 4.1 as Mendler states it, for PST): `validForOr`, no
axioms (the disjunction property of `ValidFor lit`), and `validForSomehow`,
`[propext, Quot.sound]`; with `validForIffCircuits` (validity under a
reading is validity in every circuit), and `validForIff` and `pstLocal`
(validity under a reading is the validity, and the derivability, of one
formula with finitely many hypotheses), three axioms.

### G6. Independence

    Independent s :=
      ∃ χ, InstOf s χ ∧ ¬ DerivableWithout s χ

where `DerivableWithout s φ` is: `φ` has a `LaxND` derivation from a list of
instances of the schemas other than `s`.

| | statement | how it was proved | the instance | status |
|---|---|---|---|---|
| G6.1 | `Independent .noFail` | read `◯X` as `⊥ ↠ ⊥` (`Results/IndepInterp.lean`) | `¬◯⊥` | PROVED, `noFailIndependent` |
| G6.2 | `Independent .orDist` | read `◯X` as `¬¬X` | `◯(p ∨ q) ↠ ◯p ∨ ◯q` | PROVED, `orDistIndependent` |
| G6.3 | `Independent .bounded` | erase `◯` | `(std p ↠ δ) ↠ δ`, `δ := ¬¬p ↠ p` | PROVED, `boundedIndependent` |
| G6.4 | `Independent .split` | truth at each world of a frame is closed under the rules and holds of the other schemas (`Results/IndepModels.lean`) | `(std s ↠ s ∨ std t) ↠ (std s ↠ s) ∨ (std s ↠ std t)`, false at the waiting world `∅` of `𝒞 = {∅, {s}, {s,t}}`, `ℰ = {∅, {s}}` | PROVED, `splitIndependent` |
| G6.5 | `Independent .linear` | a constraint model on the five nonempty up-sets of the order `r < m₁, m₂ < t` | `[p ↠ q | q ↠ p] s` | PROVED, `linearIndependent` |
| G6.6 | `Independent .delay` | a constraint model on the twelve nonempty up-sets of seven points, four running and three waiting; the model was proposed by the cold reader of the statements (`Results/IndepDelay.lean`) | `α := p`, `β := q`, `D := ◯r` | PROVED, `delayIndependent` |
| G6.7 | `Independent .wait` | | | **REFUTED**: see below |

Each PROVED entry is within `[propext, Classical.choice, Quot.sound]`.
Source: none.

### G7. Six schemas (added in stage 2, `StatementsSix.lean`)

    WaitDerivable :
      ∀ χ, InstOf .wait χ →
        ∃ Δ, (∀ χ' ∈ Δ, InstOf .bounded χ') ∧ Nonempty (LaxND Δ χ)
    SixSchemas :  ∀ Γ φ, StD Γ φ ↔ CirD Γ φ
    StComplete :  ∀ φ, StD ∅ φ ↔ UnboundedValid φ
    IndependenceClassified :  ∀ s : Schema, Independent s ↔ s ≠ .wait

where `StD Γ φ` is: `φ` has a `LaxND` derivation from members of `Γ` and
instances of the six schemas other than *wait*.  Source: none; the cold
reader's derivation of *wait* from *bounded* (`readback.md`, 3.3).
Screened: the reader's derivation, checked by hand before it was built.
Status: **PROVED**: `waitDerivable`, `sixSchemas`, `[propext]`; `stComplete`,
`independenceClassified`, three axioms.  With them `boundedSound` (the schema
*bounded* is valid for every `C`, not only for an ∨-free one), three axioms.

### G8. Mendler's Theorem 4.10 (added in stage 2, `StatementsStandard.lean`)

    MendlerStandard :
      ∀ S (lit : Reading S), ManySignals lit →
        ∀ φ, isIPL φ → (StandardFor lit φ ↔ FiniteProblemValid φ)

where `StandardFor lit φ` is: every instance of `φ` by ◯-free formulas is
valid under `lit`; `ManySignals lit`: the reading has constants `a = 1` for
infinitely many signals `a`; `FiniteProblemValid`: Medvedev's logic of
finite problems.  Source: Mendler 2000, Theorem 4.10, `S(PST-I) = MV`.
Status: **PROVED**: `mendlerStandard`, with `instancesIffFiniteProblem`,
three axioms.

### G9. Formula (4) of Fairtlough and Mendler 2003

    fm4 := ((((p ↠ ◯q) ↠ ◯q) ↠ ◯r) ∧ ((p ↠ ◯q) ↠ ◯r)) ↠ ◯r

    fm4Derivable   :  CirD ∅ fm4
    validFm4       :  UnboundedValid fm4
    fm4NeedsDelay  :  ¬ DerivableWithout .delay fm4

`LaxLogic/PLL/PST/Results/Examples.lean`.  Source: Fairtlough and Mendler
2003, formula (4).  Status: **PROVED**: `fm4Derivable`, `[propext]` (the
derivation uses one instance of *delay*); `validFm4`, `fm4NeedsDelay`, three
axioms.  The operator's
prediction, before the check, was that the formula is not valid: see
"Refuted".

### S3. Stage 3: certificates against validity, and a fast decision

`LaxLogic/PLL/PST/RunStatements.lean`, committed at `12db55cb` before any
proof.  A certificate is a list of worlds of frames, as data:

    structure Point where
      states  : List (List String)    -- the states of the frame, each the list of its true atoms
      waiting : List (List String)    -- the states that have a waiting world
      running : Bool                  -- the world is the running one of its state, or the waiting one
      state   : List String           -- its state

    c.refutes α :=  (c.frameC, c.frameE) is a frame, the world is in it,
                    and α is false at it                       (a Boolean)
    refutes φ cs :=  cs has one point for each member of nf φ, in order,
                     and each point refutes its member         (a Boolean)

What a certificate shows (the property the certifier carries):

    Refutable φ :=  ∀ α ∈ nf φ, ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ ¬ TrueIn 𝒞 ℰ α

The statements:

    R1  RefutesSound :         ∀ φ cs, refutes φ cs = true → Refutable φ
    R2  RefutableIff :         ∀ φ, Refutable φ ↔ ¬ UnboundedValid φ
    R3  RefutesComplete :      ∀ φ, ¬ UnboundedValid φ → ∃ cs, refutes φ cs = true
    R4  FastDecision validB :  ∀ φ, validB φ = true ↔ UnboundedValid φ
    R5  RefutesNoDerivation :  ∀ φ cs, refutes φ cs = true → ¬ StD ∅ φ
    R6  OneSideAnswers validB :
          ∀ φ, (validB φ = true ∧ StD ∅ φ) ∨ ((∃ cs, refutes φ cs = true) ∧ ¬ StD ∅ φ)

R1 is to be proved within `[propext, Quot.sound]` (it is the soundness of a
`Certify.Certifier`, which `lean-certify` holds to that list); the others
within the three axioms.  Measured before any proof: `Point.refutes`,
`refutes`, `Refutable` and the six propositions are within `[propext,
Quot.sound]`.  A first form of the check, with Mathlib's `List.toFinset`,
carried `Classical.choice` in its definition and was replaced before the
file was committed (`decisions.md`, 17:32).

Screened by the operator, evaluated compiled, and the first three also by
the kernel (`decide +kernel`):

| cell | expected | got |
|---|---|---|
| `◯p ↠ p` at the running world `∅` of `∅ ⊂ {p}` | refuted | `true` |
| `¬¬p ↠ ◯p` at the waiting world `∅` of `∅ ⊂ {p}`, `ℰ = {∅}` | refuted | `true` |
| `¬¬p ↠ ◯p` at the running world `∅` of the same chain | not refuted | `false` |
| `p ↠ p` at either point | not refuted | `false` |
| a certificate with no point, or with two, for a normal form of one member | rejected | `false` |
| states `{p}`, `{q}`: not a chain | rejected | `false` |
| a world whose state is not in the frame | rejected | `false` |
| a waiting state that is not a state | rejected | `false` |
| `p ∨ ¬p`, two members, each at the running world `∅` | refuted | `true` |
| the same frame written with repeated atoms and repeated states | refuted | `true` |
| a chain of four states on three atoms, all waiting, `◯r ↠ r` at the waiting world `∅` | refuted, and the kernel checks it at once | `true` |

For the three formulas of one atom the proved procedure agrees: `decide
(UnboundedValid …)` is `false` for each.  Source: none.

Status: **PROVED**, all six, checked by the operator at 18:20 (the agent's
report, and then the operator's own build by target, type probes,
`#print axioms`, two narrowed bounds watched failing, the facts files
regenerated by `pstrun` and compared, inputs of the operator's own checked
by the kernel, and an independent walk of the axioms of all 1704 constants
of `LaxLogic.PLL.PST.*` with no difference from `collectAxioms`):

| | theorem, file | axioms |
|---|---|---|
| R1 | `Run.refutesSound`, `Run/Refute.lean`; the certifier `Run.no` | `[propext, Quot.sound]` |
| R2 | `Run.refutableIff`, `Run/Complete.lean` | `[propext, Classical.choice, Quot.sound]` |
| R3 | `Run.refutesComplete`, `Run/Complete.lean` | the same |
| R4 | `Run.fastDecision`, `Run/Decide.lean`, for `Run.validB` (`[propext]`) | the same |
| R5 | `Run.refutesNoDerivation`, `Run/Complete.lean` | the same |
| R6 | `Run.oneSideAnswers`, `Run/Decide.lean` | the same |

The corpus: 50 formulas, 28 facts of validity (`Run/FactsValid.lean`, by the
kernel running `validB`) and 22 certificates (`Run/Facts.lean`, the latter
file within `[propext, Quot.sound]`), each PROVED when the module is built.
Measurements and the frontier: `measurements.md`.

## Refuted

| statement | the proof of the negation | where it is checked | what replaced the statement |
|---|---|---|---|
| `Independent .wait` (G6.7) | every instance of *wait* is derivable in PLL from instances of *bounded*: the cold reader's derivation (`readback.md`, 3.3) | `waitNotIndependent : ¬ Independent .wait`, `[propext]`, `Results.lean`; the derivation is `Wait.waitDerivable`, `Results/Wait.lean` | `IndependenceClassified` (G7): a schema is independent of the other six iff it is not *wait*.  The calculus St of the paper has six schemas |

A prediction of the operator's that was wrong, recorded here because the
paper cites the fact: formula (4) of Fairtlough and Mendler 2003 (G9) was
expected not to be valid.  It is valid, and derivable in St: `validFm4`,
`fm4Derivable`.

## Stage 5: a cut-free calculus for the ◯-free fragment

The calculus `G` and the goals: `CutFree/Statements.lean` (committed
before the proofs, `5d5d24cf`).  `G Γ C` is derivability with the
comparison set `linSet Γ C` of the end sequent; the rules are G3ip, *Split*
(a context formula with `∨` is replaced, in one premise each, by the
members of its normal form `dnf`) and *Lin* (the schema *linear* as a
rule on a flat conclusion, `α`, `β` in the comparison set).  The design
and its history: `cutfree-notes.md`.

| | statement | status | theorem | axioms |
|---|---|---|---|---|
| C1 | `G Γ C → IpcD IAx {x ∣ x ∈ Γ} C` | PROVED | `CutFree.c1` | `[propext, Quot.sound]` |
| C2 | `Γ, C ◯-free → IpcD IAx {x ∣ x ∈ Γ} C → G Γ C` | PROVED | `CutFree.c2` | `[propext, Classical.choice, Quot.sound]` |
| C3 | cut admissible on ◯-free sequents | PROVED | `CutFree.c3` | `[propext, Classical.choice, Quot.sound]` |
| C4 | every formula of a derivation of `Γ ⇒ C` is in `cl Γ C` | PROVED | `CutFree.c4` | `[propext, Quot.sound]` |
| C5 | a Boolean decision of `G`, by a choice-free proof | PROVED (2026-12-19, task 2) | [propext, Quot.sound] | `CutFreeO.DecideG.c5`, `decG_iff`: a bounded backward search whose fuel is the number of normalised sequents over `cl`; a decidability theorem, not a usable procedure |

Beside the goals: `decides` (`CutFree/Decide.lean`), `Run.validB`
applied to the sequent decides `G` on ◯-free sequents, with choice.

Checked by the operator (2026-12-19, 00:50 GMT): the build by target
(8608 jobs); each theorem typed by its statement; the pins, and two
narrowed pins that fail; seven inputs of the operator's through
`decides` and the kernel (`linear` on three atoms, `¬¬(p ∨ ¬p)`, *split*
with antecedent `¬p` derivable; Peirce's law, `¬p ∨ ¬¬p`,
`(p → q) ∨ (q → p)` and *split* with antecedent `p ∨ q` not derivable);
the independent axiom walk over `LaxLogic.PLL.PST` (2106 constants,
differ 0, false green 0).

## Stage 5, task 2: a cut-free calculus for St with ◯

Statements: `LaxLogic/PLL/PST/CutFreeO/Statements.lean` (committed 680f695b,
43704c11, before any proof).  The calculus `H`: G3iLL (`SCh`) with
left rules that keep their principal formula, the rule `◯∨R`, and *Split*
(by `dnf`, now on every formula with a `∨`), *Lin* (flat `α`, `β` of the
comparison set `K`, `∨`-free conclusion), *Delay* (the same pairs),
*Bounded* (`std c` for `c` of the bound set `K'`, flat goals only) and
*NoFail*; `K`, `K'` computed from the end sequent.  The rules are displayed
in the module docstring.

| | statement | status | axioms | where |
|---|---|---|---|---|
| D1 | `H Γ C → StD Γ C` | PROVED | [propext, Classical.choice, Quot.sound] | `CutFreeO.d1` (Sound.lean); choice through `CirD.split_bigOr` |
| D2 | `StD Γ C → H Γ C` | PROVED (task 3) | [propext, Classical.choice, Quot.sound] | `CutFreeO.d2₂` (Results2.lean, statement `D2₂` of Statements2.lean, the same as `D2` with `H₂ := H`): an `H`-based canonical frame of saturated underivable sequents (Saturate.lean, Canonical.lean) |
| D3 | `H Γ A → H (A :: Γ) C → H Γ C` | PROVED (task 3) | [propext, Classical.choice, Quot.sound] | `CutFreeO.d3₂`, through `d3_of_oleaf` and the leaf completeness `oleaf` |
| D4 | every formula of a derivation of `Γ ⇒ C` is in `clO Γ C` | PROVED | [propext, Quot.sound] | `CutFreeO.d4` (Results.lean) |
| D5 | a Boolean decision of `H` | PROVED | [propext, Quot.sound] | `CutFreeO.Decide.d5`; fuel the number of normalised sequents over `clO`: a decidability theorem, not a usable procedure |

Further results of the task:

| statement | status | axioms | where |
|---|---|---|---|
| flat cut: `α` flat, `Der K K' Γ α`, `Der K K' (α :: Γ) C` give `Der K K' Γ C` (same `K`, `K'`) | PROVED | [propext, Quot.sound] | `CutFreeO.FlatCut.flat_cut` |
| `ClaimW`: a decided leaf `F ⇒ ◯D` valid in St is derivable in PLL from `¬◯⊥`, the decisions `Θ` and `F` | REFUTED | [propext, Classical.choice, Quot.sound] | `CutFreeO.claimW_refuted` (Route.lean); witness `std p ↠ q ⇒ ◯q`, a two-world constraint model with `◯` the identity |
| `ClaimW2`: the same with the flat St-consequences `Φ` of `F` in `K` added | OPEN | | `CutFreeO.ClaimW2` (Reduce.lean); nothing rests on it since task 3 |
| `LeafCounter`: an underivable leaf `F ⇒ ◯D` has a frame and a waiting point where `F` holds and `◯D` does not | PROVED (task 3) | [propext, Classical.choice, Quot.sound] | `CutFreeO.leafCounter` |
| `LeafO`: completeness at the leaves `F ⇒ ◯D` | PROVED (task 3) | [propext, Classical.choice, Quot.sound] | `CutFreeO.leafO`; with it task 2's obligation `OLeaf` (`CutFreeO.oleaf`) |

Checked by the operator, 2026-12-19, 03:10 to 03:28 GMT:
- build by target of Reduce, Route, Decide, DecideG: exit 0;
- each theorem against the committed statement (`example : D1 := d1`, and
  the same for D4, D5, C5, the two reductions and `¬ ClaimW`);
- `#print axioms` as in the table; three narrowed pins (`d5` within
  `[propext]`, `c5` within `[Quot.sound]`, `d1` within
  `[propext, Quot.sound]`) fail, as they should;
- three hand derivations of the operator's own (`⇒ ¬◯⊥`;
  `◯(p ∨ q) ⇒ ◯p ∨ ◯q`; `◯p ↠ ◯◯q, ◯(p ↠ ¬¬q) ⇒ ◯(p ↠ ◯q)`) as terms of
  `Der`, and one refutation (`(◯p ↠ ◯q) ↠ ◯(p ↠ q)` is not in `H`, by `d1`,
  `stComplete` and the frame decision);
- the independent axiom walk over `LaxLogic.PLL.PST` (2761 constants, cone
  19873): 224 outside `[propext, Quot.sound]` by the walk and by
  `collectAxioms`, 0 differ, 0 false greens.
- One repair: `Route.lean` and `Reduce.lean` both defined
  `CutFreeO.Decides`, so the two could not be imported together; the
  definition of `Route.lean` is renamed `DecidesW`.

Task 3 (`brief-5-3.md`; agent 03:37 to 04:06 GMT): the calculus was kept
unchanged.  The operator's proposed generalisation of *Delay* to non-flat
bodies was not needed: the proof uses *Lin* on pairs of `compSet` and
*Delay* only on pairs of atoms of `compSet` (or an atom and `⊥`), both at
the root of the canonical construction, and *Bounded*, *NoFail* through
`nn` (the agent's account, `cutfreeo-notes.md`, 03:56 and 04:06; a calculus
with *Delay* restricted to atoms and `⊥` would then be complete by the same
proof, not checked in Lean).  Checked by the operator, 04:07 to 04:09 GMT:
build by target of Results2 (exit 0); `example : D2 := d2₂`,
`example : D3 := d3₂` (the statements committed in task 2) and the same for
D1, D4, D5, `OLeaf`; `#print axioms` as in the table; two narrowed pins
(`d2₂` within `[propext, Quot.sound]`, `d5₂` within `[propext]`) fail;
own inputs through `Run.validB`, `stComplete` and `d2₂`: the witness of
`claimW_refuted` (`(std p ↠ q) ↠ ◯q`), an instance of *wait* with a
`◯`-goal, and the generalised *Delay* on `p ↠ ◯q`, `r` with goal `◯r`, all
in `H`; the independent axiom walk (3030 constants, cone 20165): 276
outside `[propext, Quot.sound]` by the walk and by `collectAxioms`, 0
differ, 0 false greens.

## Stage 5, task 4: ingredients for the complexity of validity

Statements: `LaxLogic/PLL/PST/Complexity/Statements.lean` (committed aa7c81ae,
before any proof).  `φᴺ` (`nnAtoms`) replaces each atom `p` by `¬¬p`;
`Tautology φ`: true under every `Bool` valuation, `◯` read as the identity.

| | statement | status | axioms | where |
|---|---|---|---|---|
| X1 | `OrFree φ → ¬ UnboundedValid φ → ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ (∀ X ∈ 𝒞, X ⊆ atoms φ) ∧ 𝒞.card ≤ #atoms φ + 1 ∧ ¬ TrueIn 𝒞 ℰ φ` | PROVED | [propext, Classical.choice, Quot.sound] | `Complexity.Small.smallCountermodels` |
| X1, the check | `OrFree φ → IsFrame 𝒞 ℰ → ¬ TrueIn 𝒞 ℰ φ → ¬ UnboundedValid φ` | PROVED | [propext, Classical.choice, Quot.sound] | `Complexity.Small.countermodelSound` |
| X2 | `Flat φ → (StD ∅ φᴺ ↔ Tautology φ)` | PROVED | [propext, Classical.choice, Quot.sound] | `Complexity.Glivenko.negTranslation`; also for every `∨`-free `φ` with `◯` (`negTranslation_orFree`) |
| X2, the size | `size φᴺ ≤ 5 · size φ` | PROVED | [propext, Quot.sound] | `Complexity.Glivenko.negTranslationSize`; exactly `size φ + 4 · (occurrences of atoms)` |
| | validity of `∨`-free formulas of St is coNP-complete | OPEN in the register (Lean has no complexity classes); on paper from X1, X2, polynomial evaluation of `Tr`, and the coNP-completeness of classical validity of `∨`-free formulas | | |

Choice enters through the frame completeness of the library
(`cirD_of_frames`, by Zorn's lemma), `cirD_iff`, `stComplete`.  Designed cells
(`Complexity/Cells.lean`): the bound `n + 1` is attained with three atoms
(`deep3`, true in every frame of at most three states, false on a chain of
four); `p ∨ ¬p` is a tautology whose image is not valid, so X2 needs `∨`-free.

Checked by the operator, 2026-12-19, 03:40 to 03:46 GMT: build by target of
Small, Glivenko, Cells (exit 0); each theorem against the committed
statement; `#print axioms` as in the table; two narrowed pins
(`negTranslationSize` within `[propext]`, `negTranslation` within
`[propext, Quot.sound]`) fail, as they should; own inputs: the tautology
`(p ↠ q) ↠ (¬p ↠ q) ↠ q` (image derivable by X2, and valid by the frame
decision), the non-tautology `((p ↠ q) ↠ r) ↠ p ↠ r` (image not derivable by
X2, not valid by the frame decision), `¬¬p ↠ p` (false on the two-state
chain, true on every one-state frame: the bound attained with one atom);
the independent axiom walk (2883 constants, cone 20008): 235 outside
`[propext, Quot.sound]` by the walk and by `collectAxioms`, 0 differ, 0
false greens.

## Stage 5, task 5: the ◯-free fragment of Circuit-PLL

Statements: `LaxLogic/PLL/CircuitPLL/Statements.lean` (committed alone,
`cdd30499`); proofs: `Basic.lean`, `Results.lean`, `Decide.lean`,
`Cells.lean` in the same folder; notes: `campaign/circuitpll-notes.md`.
The semantics is the word semantics of F&M's proof of their Proposition
7.3 (non-empty words of states; implication over non-empty factors; an
atom true at a word iff in every state).  **The reduction from timing
diagrams to words is F&M's argument and is not mechanised**: every verdict
below is about Circuit-PLL only through it.

| | statement | verdict | axioms | theorem |
|---|---|---|---|---|
| E1 | `isIPL φ → IPLND [] φ → CValid φ`, and the same for `LaxND` | PROVED | [propext, Quot.sound] | `Results.ipcSound`, `Results.laxIPLSound` |
| E2 | Gabbay and de Jongh, `((L ↠ M ∨ N) ↠ M ∨ N) ∧ ((M ↠ L ∨ N) ↠ L ∨ N) ∧ ((N ↠ L ∨ M) ↠ L ∨ M) ↠ L ∨ M ∨ N`, valid for `◯`-free `L, M, N` | PROVED | [propext, Classical.choice, Quot.sound] | `Results.gdjValid` |
| E2 | Scott, `((¬¬M ↠ M) ↠ M ∨ ¬M) ↠ ¬M ∨ ¬¬M`, valid for `◯`-free `M` | PROVED | [propext, Classical.choice, Quot.sound] | `Results.scottValid` |
| E2 | `¬¬p ↠ p` valid for atoms `p` | PROVED | within [propext, Classical.choice, Quot.sound] | `Results.nnAtomValid` |
| E3 | *split*, `(¬p ↠ q ∨ r) ↠ (¬p ↠ q) ∨ (¬p ↠ r)`, fails at `[{q}, {p}, {r}]`; not valid | REFUTED (the scheme), by a kernel-checked word | [propext, Quot.sound] | `Results.splitFails`, `Results.splitNotValid` |
| E4 | `¬¬(p ∨ q) ↠ p ∨ q` fails at `[{p}, {q}]`; so validity is not closed under substitution | PROVED | [propext, Classical.choice, Quot.sound] | `Results.nnOrFails`, `Results.notSubstClosed` |
| E5 | incomparable with the `◯`-free fragment of St: `¬¬p ↠ p` valid here, not in St; the *split* instance in St, not valid here | PROVED | [propext, Classical.choice, Quot.sound] | `Results.incomparable` |
| E6 | a refuting word of length at most `2 ^ 2 ^ |subs φ|` over the atoms of `φ`; `cvalidB φ = true ↔ CValid φ` (decidability; `cvalidB` and `bound` within [propext], `#certify_structural` passes) | PROVED | [propext, Classical.choice, Quot.sound] | `Decide.shortRefutation`, `Decide.decides` |

E6 is decidability, not a usable procedure: the bound is a tower.  Its
proof is a Myhill–Nerode argument (the set of profiles of a word's
suffixes is a right congruence of finite index), F&M's "each `⟦M⟧` is a
regular language" in that form; `Language.IsRegular` is not stated.  None
of F&M's `◯`-free schemes failed: on words, Gabbay and de Jongh holds
because a word has at most two maximal proper factors (drop the first
letter, drop the last).

Checked by the operator, 04:10 to 04:12 GMT: build by target of Results,
Decide, Cells (exit 0, 0 sorry); `example` against each named statement;
`#print axioms` as in the table; two narrowed pins (`gdjValid` within
`[propext, Quot.sound]`, `cvalidB` within `[]`) fail; own inputs: weak
excluded middle `¬p ∨ ¬¬p` fails at `[{p}, {}]`, Dummett's
`(p ↠ q) ∨ (q ↠ p)` fails at `[{p}, {q}]` and holds at the one-letter
word `[{p, q}]`, the E2 theorems at non-atomic arguments
(`gdj (p ↠ q) ¬p (p ∧ q)`, `scott (p ∨ ¬q)`), and `¬¬(p ↠ q) ↠ (p ↠ q)`
at `[{p}, {q}]`, which I predicted false and the kernel found true (a
failure of `p ↠ q` is witnessed at one letter, where `¬(p ↠ q)` holds: my
prediction was wrong, not the definition); the independent axiom walk
over `LaxLogic.PLL.PST` and `LaxLogic.PLL.CircuitPLL` (3328 constants,
cone 20853): 321 outside `[propext, Quot.sound]` by the walk and by
`collectAxioms`, 0 differ, 0 false greens.

## Stage 5, task 6: bounds (Mendler's conjecture)

Statements: `LaxLogic/PLL/PST/Bounds/Statements.lean` (committed alone,
`8f5a95d3`); proofs: `Basic.lean`, `Cells.lean`, `Realisers.lean`,
`Conjecture.lean`, `Horn.lean`; notes: `campaign/bounds-notes.md`.  The
bounds are Mendler's (IGPL 2000, §2), `LSol`/`LSolves`; `UValid φ c` is
"`c` is a bound of `φ` for every reading and every execution"; `c ⊑ d`
(`Le`) is his order.  `BND` is natural deduction for PLL with two rules
for `◯`: *join* (from `◯A`, `◯B` to `◯(A ∧ B)`, extracting the maximum of
the delays) and *race* (from two derivations of `◯A`, extracting the
earlier).

| | statement | verdict | axioms | theorem |
|---|---|---|---|---|
| B0 | `⊑` is a preorder; `c ⊑ d → V ⊨ c : φ → V ⊨ d : φ` (Mendler, Prop. 2.1) | PROVED | [] ; [propext, Quot.sound] | `lePreorder`, `boundMono` |
| B1 | extraction from `LaxND` is intensionally sound | PROVED | [propext, Quot.sound] | `extractSound` (`extract` within [propext]) |
| B2 | `◯p ∧ ◯q ↠ ◯(p ∧ q)`: `max` is a uniformly valid bound | PROVED | [propext, Quot.sound] | `cellMaxValid` |
| B2 | it is the least, for atoms on distinct signals (`p ≠ q`; and for one reading with distinct signals) | PROVED | [propext, Classical.choice, Quot.sound] | `cellMaxLeast`, `cellMaxLeastFor` |
| B2 | the same for one injective reading (the brief's wording) | REFUTED | [propext, Classical.choice, Quot.sound] | `not_cellMaxLeastInjective`: `p`, `q` on one signal with values 1 and 0 |
| B2 | the standard `LaxND` derivation extracts `s + t` | PROVED | [propext] | `cellExtractSum` |
| B2 | no `LaxND` derivation extracts a bound `⊑ max` (`LaxND` is intensionally incomplete) | PROVED | [propext, Classical.choice, Quot.sound] | `cellLaxNDAboveMax`, through `extract_r3` (extraction is additive in the delays) |
| B2 | Mendler's example `◯◯a`: an execution with valid bounds `(0, 10)` and `(10, 0)` and no valid bound below both | PROVED | [propext, Classical.choice, Quot.sound] | `mendlerNoMeet` |
| B3 | realisers without choice for *noFail*, *orDist*, *linear*, *wait*, *bounded*, and *split* with a non-informative antecedent, sound | PROVED | [propext, Classical.choice, Quot.sound] (`rz` within [propext]) | `realiserSound` |
| B3 | extraction for `CirND` with those schemas is intensionally sound | PROVED | [propext, Classical.choice, Quot.sound] (`extractC` within [propext]) | `extractCSound` |
| B3 | *split* `(◯a ↠ p ∨ q) ↠ (◯a ↠ p) ∨ (◯a ↠ q)` has a valid bound whose choice of disjunct is continuous in its argument | REFUTED | [propext, Classical.choice, Quot.sound] | `not_splitContinuousRealiser` |
| B3 | a realiser for *delay* | OPEN | | not attempted beyond a paper argument (`bounds-notes.md`) |
| B4 | extraction from `BND` is intensionally sound | PROVED | [propext, Quot.sound] (`bext` within [propext]) | `bNDSound` |
| B4 | `BND` is intensionally complete for `◯P₁ ↠ … ↠ ◯Pₙ ↠ ◯Q` (`Pᵢ`, `Q` conjunctions of atoms, the `Pᵢ` distinct): every valid bound has a derivation extracting a bound `⊑` it | PROVED | [propext, Classical.choice, Quot.sound] | `hornComplete` |
| B4 | `◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)` is elementary, and `s ↦ s ∸ 1` is its least valid bound | PROVED | [propext, Classical.choice, Quot.sound] | `predCellValid`, `predCellLeast` |
| B4 | `BND` is intensionally complete for Mendler's elementary formulas | REFUTED | [propext, Classical.choice, Quot.sound] | `not_elementaryComplete`: `BND` extraction is homogeneous in the delays (`bext_rh2`) and `s ↦ s ∸ 1` is not |

What this settles of Mendler's conjecture: it is PROVED for the Horn
fragment, by `BND`, in the form of uniform validity (`UValid`: a bound
valid for every reading of the atoms; under one fixed reading least bounds
can be smaller, as `not_cellMaxLeastInjective` shows, and completeness for
a fixed reading is OPEN, on the Horn fragment too); and no calculus whose extraction is homogeneous in the
delays, as `BND`'s is, is complete for his elementary formulas, which is
REFUTED for `BND` in Lean (for other calculi it is the same argument, not
stated in Lean).  The obstacle is discrete time: one step before `a`
stabilises, Peirce's formula already holds.  A calculus complete for the
elementary formulas would need a rule whose extraction subtracts a step;
whether one exists is OPEN.  *Split* with an informative antecedent has no
realiser that is continuous in the sense of `SplitContinuousRealiser`; that
a realiser defined without choice must be continuous is a remark about
computable functions, not a Lean statement.  So a calculus for all of St
with extraction is OPEN, and so is a realiser for *delay*.

Checked by the operator, 04:55 to 04:57 GMT: build by target of Realisers,
Conjecture, Horn, Cells (exit 0, 0 sorry); `example` against each named
statement; `#print axioms` as in the table; two narrowed pins
(`hornComplete` within `[propext, Quot.sound]`, `bext` within `[]`) fail;
own inputs: *join* on delays 3 and 7 extracts 7, *race* between `◯p` and
`◯p` obtained from `◯(p ∧ q)` extracts 3 on (3, 7) and 2 on (9, 2), and
`predBound` gives 0, 0, 9 at 0, 1, 10 (a first *race* test of mine was
ill-posed: two copies of one hypothesis are looked up by formula, so both
resolve to the first, the reason for the `Nodup` hypothesis of
`HornComplete`); the independent axiom walk (cone with the bounds modules):
345 outside `[propext, Quot.sound]` by the walk and by `collectAxioms`, 0
differ, 0 false greens.

## Stage 5, task 9: closure and core under substitution

Statements: `LaxLogic/PLL/PST/Closure/Statements.lean` (committed alone,
`9e59c587`; the labels L1 to L7 were C1 to C7 there and in `brief-5-9.md`,
renamed to avoid a clash with task 1); proofs: `Closure/Proofs.lean`.
Prompted by the reviewer's question of 2026-12-19 (`decisions.md`).  The
*core* of St is the set of formulas all of whose substitution instances
are valid (`SchemValid`), the largest substitution-closed set of valid
formulas; the *closure* (`Closure`) is what PLL derives from substitution
instances of valid formulas, the least substitution-closed logic
containing them.  `LC` is IPC with the instances of
`(A ↠ B) ∨ (B ↠ A)`; `nn` writes `¬¬` for `◯`.

| | statement | verdict | axioms | theorem |
|---|---|---|---|---|
| L1 | `Closure φ ↔ LC (nn φ)` | PROVED | [propext, Classical.choice, Quot.sound] | `closureIffLC` |
| L2 | for `◯`-free `φ`, `Closure φ ↔ LC φ` | PROVED | [propext, Classical.choice, Quot.sound] | `closureIffLCFrag` |
| L3 | St with the rule of substitution derives the closure: `Derives {A | CAx A} φ ↔ Closure φ` | PROVED | [propext, Classical.choice, Quot.sound] | `closureOfAxioms` |
| L4 | `◯φ ↠ ¬¬φ` and `¬¬φ ↠ ◯φ` are in the closure | PROVED | [propext, Classical.choice, Quot.sound] | `closureSomehow` |
| L5 | a `◯`-free formula of ML is valid (ML ⊆ St₀) | PROVED | [propext, Classical.choice, Quot.sound] | `coreSubValid` |
| L6 | `[p ↠ q | q ↠ p] r` is valid and not in ML (ML ≠ St₀) | PROVED | [propext, Classical.choice, Quot.sound] | `coreWitness` |
| L7 | `(p ↠ q) ∨ (q ↠ p)` is in the closure and not valid (St₀ ≠ LC) | PROVED | [propext, Classical.choice, Quot.sound] | `closureWitness` |

So on `◯`-free formulas `ML ⊊ St₀ ⊊ LC`: ML is the core and LC the
closure.  Not mechanised, and stated in the paper as standard: a set whose
complement is recursively enumerable has a recursively enumerable
axiomatisation only if it is decidable; the complement of the core is
recursively enumerable (`not_schemValid_iff`).  So ML, and the core of St,
have an effective axiomatisation of any kind exactly when they are
decidable, which is OPEN here (two preprints of September 2026 claim ML
undecidable, with formalisations in Lean that we have not examined).

Checked by the operator, 09:37 GMT: build by target of `Closure.Proofs`
(exit 0, 0 sorry, no `native_decide`); `example` against each named
statement; `#print axioms` as in the table; two narrowed pins
(`closureIffLC` within `[propext, Quot.sound]`, `coreWitness` within `[]`)
fail; own inputs: `¬p ∨ ¬¬p` is in the closure, through L2 and an LC
derivation of my own from `(p ↠ ¬p) ∨ (¬p ↠ p)`, though not valid
(`Examples.notValidWEM`), and `std p` is in the closure (L4), though not
valid (`Examples.notValidStd`); the independent axiom walk with the
closure modules: 361 outside `[propext, Quot.sound]` by the walk and by
`collectAxioms`, 0 differ, 0 false greens.

## Stage 5, task 10: the canonical-formula criterion for ML

Statement: `LaxLogic/PLL/PST/Undecidability/Statements.lean` (committed
alone, `5276b82b`); proof: `Undecidability/Criterion.lean` (an Opus agent,
brief 5-10); restated with its type written out in
`Undecidability/Results.lean`.  Prompted by the reviewer's word of
2026-12-19 (`decisions.md`, entry of 11:56): join the preprints' Lean to
our ML through a correspondence theorem, and simplify.  `canon P r D` is
Almeida and Knudstorp's canonical formula α(P, D) (their Definition 2.7)
over the atoms `p_a`, one for each subset `a` of `P`; `Cover P D` is a
partial, onto, cofinal Esakia map from a Medvedev frame to `P` with the
closed domain condition for `D` (their Theorem 2.12, read on Medvedev
frames).

| | statement | verdict | axioms | theorem |
|---|---|---|---|---|
| U1 | for `P` finite with least element `r`, and `D` relating upsets only, `¬ KripkeValid (canon P r D) ↔ Cover P D` | PROVED | [propext, Classical.choice, Quot.sound] | `canonCriterion` (`canon_criterion` in Results) |
| U2 | for a finite tile set `(T, cw, ce, cs, cn)`: `HasTorusTiling cw ce cs cn ↔ ∃ p, (∃ t, p t) ∧ ¬ KripkeValid (canon (Pt {t // p t}) root (DW …))`, their Theorem 10.1 for our ML | PROVED, locally (imports Almeida and Knudstorp's unlicensed Lean; not in the repository) | [propext, Classical.choice, Quot.sound] | `tiling_iff_not_ML`, `_out/akbridge/Bridge.lean` |

The proof does not pass through the preprint's general correspondence
theorem (their Theorem 2.12 for arbitrary closed upsets) or its Lemma 4.1
and Corollary 4.2.  Cover to countermodel: the valuation
`p_a := {D | coneImg f D ⊆ a}`.  Countermodel to cover: through a world's
points, by an injective map, onto a Medvedev frame refuting at its root;
`A(D)` the meet of the upsets forced at `D`, and `f D = q` exactly when
`A(D) = ↑q`.  The hypothesis that `r` is least is not used in the second
direction.

Checked by the operator, 12:11 GMT: build by target of
`Undecidability.Criterion` and `Undecidability.Results` (exit 0, no
`sorry`, no `native_decide`, no new axiom); `example` against the named
statement; `#print axioms` as in the table; the narrowed pin
`[propext, Quot.sound]` fails, on `Classical.choice`; own input: the
one-point poset with the empty domain relation has a cover (the constant
map on the one-point Medvedev frame, proved by hand), so by U1 its
canonical formula is not in ML; the independent axiom walk with the new
modules: 417 outside `[propext, Quot.sound]` by the walk and by
`collectAxioms`, 0 differ, 0 false greens.

U2 joins U1 to Almeida and Knudstorp's Lean, built here at the reviewer's
word (`decisions.md`, entry of 12:35).  It is kernel-checked, with the same
checks as U1 (narrowed pin failing; the independent axiom walk over their
modules and ours, 0 differ; own inputs: a one-tile set that tiles, and one
that cannot, whose canonical formula is then a theorem of ML), but the file
is not in the repository: their code has no licence.  Rebuilding it needs
their zip; the files are listed in `decisions.md`.

Not mechanised: the undecidability of periodic tiling (Gurevich and
Koryakov 1972) and the computability of the map from tile sets to formulas.
So the undecidability of ML follows on paper from U2 and a cited theorem;
as a statement in Lean it is OPEN.

## Stage 5, task 11: effective versions

Statements: `LaxLogic/PLL/PST/Effective/Statements.lean` (committed alone,
`34386b22`; there labelled E1 to E5, relabelled M1 to M5 on 2026-12-19 because
task 5 already has E1 to E6); proofs: `Effective/Check.lean` (M2 to M5) and
`Effective/Canon.lean` (M1), two Opus agents from brief 5-11; a producer,
`Effective/Search.lean`.  Prompted by the reviewer's word of 2026-12-19
(`decisions.md`, entry of 13:10): reduce the dependence on choice; effective
procedures are wanted.  Every definition of the statements file is a program
within [propext]: Medvedev frames on `n` points with masks below `2 ^ n` as
worlds (`mforce`, `MaskValid`), a certificate `Counter` and its checker
`checkCounter`, the matrix `mlCheckN n φ` (validity in the frame on `n`
points, decided), and `canonE`, the canonical formula of a partial order given
by a Boolean table, its atoms `"u" ++ Nat.repr m` indexed by masks.

| | statement | verdict | axioms | theorem |
|---|---|---|---|---|
| M1 | for a Boolean table `Q` that is a partial order with least element `r`, and `D` relating up-masks only, `¬ KripkeValid (canonE Q r D) ↔ Cover Q.Pt (decodeD D)` | PROVED | [propext, Classical.choice, Quot.sound] | `Canon.canonECriterion` |
| M2 | `checkCounter φ c = true → ¬ MaskValid φ` | PROVED | [propext, Quot.sound] | `Mask.checkSound` |
| M3 | `KripkeValid φ ↔ MaskValid φ` | PROVED | [propext, Classical.choice, Quot.sound] | `Mask.maskBridge` |
| M4 | `¬ KripkeValid φ → ∃ c, checkCounter φ c = true` | PROVED | [propext, Classical.choice, Quot.sound] | `Mask.checkComplete` |
| M5 | `KripkeValid φ ↔ ∀ n, mlCheckN n φ = true` | PROVED | [propext, Classical.choice, Quot.sound] | `Mask.mlPi1` |

So ML is `Π⁰₁` with a decidable matrix (M5), and a refutation is a finite
object whose check is a program proved sound without choice (M2).  The
classical steps are where the statements file put them.  M3: a world of
`KripkeValid` is an arbitrary set of points, and the implication clause ranges
over all of them; relating them to masks decides membership point by point.
M4: from "not valid" to a certificate is `¬ ∀ → ∃`.  M1: by transfer to U1,
whose proof is classical (`Nonempty.some`, and the case split in the
semantics).  One consequence, found by the operator's check: the end-to-end
refutation `¬ KripkeValid φ` from a certificate uses M3 and so carries choice,
though the check itself (M2) does not.  M1 proves U1 for `canonE` by matching
the clauses of `DeltaE` with those of `Delta` one by one, under a valuation
built from the other (`kripke_iff`), and does not reprove U1.

Checked by the operator, by 13:25 GMT: build by target of the four modules,
then `lake build PSTUndec` (exit 0; no `sorry`, `native_decide`, `axiom` or
`implemented_by` in any of them); `example` against each named statement;
`#print axioms` as in the table; the narrowed pins fail (`checkSound` against
[propext], on `Quot.sound`; `mlPi1` and `canonECriterion` against
[propext, Quot.sound], on `Classical.choice`).  Own inputs: the search
refutes Peirce's law (2 points) and ¬p ∨ ¬¬p (2 points; the operator's
first expectation, that it is in ML, was wrong: ML has the disjunction
property), each certificate checked by `decide` and carried to
`¬ KripkeValid` through M2 and M3; an instance of the Kreisel–Putnam schema
and ◯p ↠ p pass `mlCheckN` on 1 and 2 (and 3) points; for M1, a cover of the
one-point table built by hand gives its canonical formula outside ML, and
the kernel-checked certificate for the two-element chain's canonical formula
gives, through M2, M3 and M1, a cover of the chain.  The independent axiom
walk over `LaxLogic.PLL.PST.Effective`: 285 constants, 36 outside
[propext, Quot.sound] by the walk and by `collectAxioms`, 0 differ, 0 false
greens.

A trap, reported by the agent of M1: `Q.Pt` is a subtype of ℕ, and a bare
`≤` or `IsUpperSet` on it resolves to Mathlib's `Subtype.partialOrder`, the
order of ℕ, not to `Q.po h`, even under `letI`; a lemma about `Q.po h` must
name the instance (`@`).  The statements name it.  The operator met it again
in the own input for M1.  A redundancy: M1's hypothesis on `D` includes
`a < 2 ^ Q.n ∧ b < 2 ^ Q.n`, which `decodeD` already requires; unused.

## Stage 5, task 12: the tiling reduction as a program

Statements: `LaxLogic/PLL/PST/Effective/Tiling.lean` (namespace
`PLLND.PST.Eff.Tiling`), committed before any proof; brief 5-12; the reviewer's
word and the decisions in `decisions.md`, entry of 2026-12-19 15:31.  Every
definition is a program within [propext].  Source of record: Almeida and
Knudstorp's notes of 8 September 2026 (§6, §7, Lemmas 6.1 and 7.1,
Propositions 8.5 and 9.4, Theorem 10.1).  A tile set `W` is a list of tiles
(four colours each) without repetitions; `P_W` (`PW W`) a Boolean table on
`19 + 4 |W|` points; `D_W` (`DW W`) a Boolean relation on masks;
`ρ_W = canonE (P_W) 0 (D_W)`; `Φ(W)` the conjunction of `ρ_{W'}` over the
nonempty sub-lists `W'`; `E(P_W, D_W)` (`CoverW`) is `Cover` for them.

Two typed obligations, not ours to prove: `Prop85` (their Proposition 8.5:
`E(P_W, D_W)` gives a torus tiling) and `Prop94` (their Proposition 9.4: a torus
tiling using every tile of a tile set `W` gives `E(P_W, D_W)`).  They are
parameters of T6, and are derived from their Lean only in the local join
(their code has no licence).

| | statement | verdict | axioms | theorem |
|---|---|---|---|---|
| T1 | `P_W` is a partial order with least element `0` | PROVED | [propext, Quot.sound] | `pwRooted` (`Effective/TilingFormula.lean`) |
| T2 | `D_W` relates upsets of `P_W` only (their Lemma 7.1) | PROVED | [propext, Quot.sound] | `dwUpsets` (`TilingFormula`) |
| T3 | `¬ KripkeValid ρ_W ↔ E(P_W, D_W)` | PROVED | [propext, Classical.choice, Quot.sound] | `rhoCriterion` (`TilingFormula`) |
| T4 | `¬ KripkeValid Φ(W) ↔ ∃ ∅ ≠ W' ⊆ W, ¬ KripkeValid ρ_{W'}` | PROVED | [propext, Classical.choice, Quot.sound] | `phiCriterion` (`TilingFormula`) |
| T5 | `W` tiles a torus iff some nonempty `W' ⊆ W` tiles one using every tile of `W'` (their Lemma 6.1) | PROVED | [propext, Quot.sound] | `surjRange` (`Effective/TilingGrid.lean`) |
| T6 | `Prop85 → Prop94 → (W.Nodup → (W ∈ PER ↔ ¬ KripkeValid Φ(W)))` (their Theorem 10.1, as a program) | PROVED | [propext, Classical.choice, Quot.sound] | `reduction` (`Effective/TilingResults.lean`) |
| T7 | `W ∈ PER ↔ ∃ m l g, checkGrid W m l g = true` (`PER` is `Σ⁰₁` with a decidable matrix) | PROVED | [propext, Quot.sound] | `perSigma1` (`TilingGrid`) |

Screened on three designed cells (`decisions.md`, entry of 15:31).  `Φ(W)`
cannot be evaluated: for one tile, `ρ_W` has about `1.5 · 10¹⁰` conjuncts.

Proved by two Opus agents from brief 5-12 (A: T1 to T4; B: T5, T7, and the
lemmas `subTiles_sub`, `subTiles_nodup`, `tiles_mono`); T6 is the operator's,
the join of T3, T4 and T5.  Both agents had proved `testBit_maskOf` and
`maskOf_lt` (the same statements); the operator kept B's and made
`TilingFormula` import `TilingGrid`.  So the tile side of Almeida and
Knudstorp's reduction is ours, as a program, except their Propositions 8.5 and
9.4, which T6 takes as hypotheses.  T1, T2, T5 and T7 are free of choice; T3,
T4 and T6 carry it from M1 (and T4 from `¬ ∀ → ∃` over the sub-lists).

Checked by the operator, by 15:43 GMT: build by target of the three modules,
then `lake build PSTUndec` (exit 0); no `sorry`, `native_decide`, `axiom`,
`implemented_by`, `extern` or `unsafe` (a byte-level scan; `Classical` only in
T4's proof, `Fin` only inside `KripkeValid`); `example` against each named
statement; `#print axioms` as in the table; six narrowed pins fail (T1 against
[propext], T2 against [Quot.sound], T5 against [propext], T7 against
[Quot.sound], T3 and T6 against [propext, Quot.sound]).  Own inputs: T7 turns
the 2 × 1 rectangle of the two-tile cell (checked by `decide`) into a tiling,
and T5 then gives a sub-list tiled surjectively; the tile with west 0 and east
1 has no tiling (proved from the definition), so by T7 no rectangle checks; T2
on the pair-filling cut `({H₀}, {H₁})` of the one-tile cell (its membership in
`D_W` by `decide`); T4 gives `Φ([])` in ML; T6, in both directions on the
designed cells, given `Prop85` and `Prop94` as hypotheses: the 1 × 1 tiling
puts `Φ` of the tile coloured 0 outside ML, and `Φ` of the tile with west 0 and
east 1 is in ML.  The independent axiom walk over `LaxLogic.PLL.PST.Effective`
(497 constants, 39 outside [propext, Quot.sound] by the walk and by
`collectAxioms`, 0 differ, 0 false greens) and over
`LaxLogic.PLL.Semantics.Circuits` (132 constants, 19 and 19, 0 differ, 0 false
greens).

**Locally** (not tracked: it imports Almeida and Knudstorp's unlicensed
Lean; `decisions.md`, entry of 15:50): `Prop85` and `Prop94` PROVED from their
Propositions 8.5 and 9.4 through a dictionary of ours (agent C), and so,
with T6, for a tile set `W`, `W.Nodup → (Tiles W ↔ ¬ KripkeValid (Phi W))`
with nothing assumed, [propext, Classical.choice, Quot.sound]
(`tiling_iff_not_ML_program`; the independent walk agrees).  The agent found
no mismatch between our `P_W`, `D_W` and theirs.

Choice found in core and Mathlib on the way, and avoided (the agents'
`#axiom_path` reports): core `List.pairwise_lt_range`; Mathlib
`List.Nodup.filterMap`; `omega` on a goal that is a conjunction (it draws in
`Classical.propDecidable`: split first); `beq_self_eq_true` at `Nat` (through
`Nat.instTransOrd`, `not_not`).

## Not goals

| result | the reason |
|---|---|
| a cut-free sequent calculus, cut elimination | no calculus in any source read; none designed.  OPEN |
| proof search for St | none designed; the completeness proof is by maximal theories and gives no search.  OPEN.  Stage 3 decides validity by frames instead |
| the complexity of validity | no route in hand.  OPEN (Mendler 2000, §5, asks) |
| a proof system that computes bounds (Mendler 2000, §5, conjectured to exist) | the soundness proofs of *split* and of the schemas after it are by contradiction and give no bound.  OPEN |
| Mendler's Theorem 4.5, Propositions 4.6 to 4.9, Theorems 4.12 and 4.14 | about PST on one or two signals, or about other classes of behaviours; not about the calculus |
| normalisation, Church–Rosser, the existence property | do not apply (`record.md` §1) |

## Summary

| | PROVED | REFUTED | OPEN |
|---|---|---|---|
| of the goals from the standing list (G4: two statements; the deduction theorem and the disjunction property were proved before the campaign) | 2 | 0 | 0 |
| of the other goals of the first act (G1: 2, G2: 2, G3: 4, G5: 3, G6: 7) | 17 | 1 | 0 |
| of the goals added in stage 2 (G7: 4, G8: 1, G9: 3) | 8 | 0 | 0 |
| of our own (S1, S2; S3: R1 to R6) | 8 | 0 | 0 |
| of stage 5, task 1 (C1 to C5) | 5 | 0 | 0 |
| of stage 5, tasks 2 and 3 (D1 to D5) | 5 | 0 | 0 |
| of stage 5, task 4 (X1, X2 and their companions; the class itself OPEN) | 4 | 0 | 1 |
| of stage 5, task 5 (E1 to E6; E3 refutes *split* for Circuit-PLL) | 6 | 1 | 0 |
| of stage 5, task 6 (B0 to B4: 15 statements, the realiser for *delay* OPEN) | 12 | 3 | 1 |
| of stage 5, task 9 (L1 to L7: closure and core under substitution) | 7 | 0 | 0 |
| of stage 5, task 10 (U1: the canonical-formula criterion; U2: the tiling reduction for our ML, locally) | 2 | 0 | 0 |
| of stage 5, task 11 (M1 to M5: effective versions; M2 within [propext, Quot.sound]) | 5 | 0 | 0 |
| of stage 5, task 12 (T1 to T7: the tiling reduction as a program; Propositions 8.5 and 9.4 as hypotheses of T6) | 7 | 0 | 0 |
