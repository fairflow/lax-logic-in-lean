# PST: the statements

Every statement the campaign cites, with its status.  Status is exactly one
of **PROVED** (checked by the kernel, no `sorry`, within the bound of its
file), **REFUTED** (the negation is proved, or a countermodel is checked by
the kernel), **OPEN** (everything else; in Lean as a named proposition, never
as a theorem with `sorry`).

The statements of the campaign are the named propositions of
`LaxLogic/PLL/PST/Statements.lean`, committed before any proof.  What was
proved before the campaign is in `record.md` §5 and is not repeated here.

The axiom policy: theory files within `[propext, Classical.choice,
Quot.sound]`; the explorer's core within `[propext, Quot.sound]`; no
`native_decide` (`decisions.md`, 14:51).

Notation: `↠` implication, `◯` the modality, `¬A` is `A ↠ ⊥`; `std C := ¬¬C ↠
◯C`; `[X | Y] D := (X ↠ D) ↠ ((Y ↠ D) ↠ D)`.  ∨-free: no `∨`.  Flat: no `∨`,
no `◯`.  ◯-free: no `◯`.

"Screened by `decide`" means: the proved decision procedure `decide
(UnboundedValid …)`, evaluated compiled.  That is evidence, not a kernel
check.

## Definitions the statements are about

Read these first: no tool checks that they say what is meant.

| definition | Lean name, file | the source's item | read back |
|---|---|---|---|
| formulas | `PLLFormula`, `LaxLogic/PLL/Syntax/Formula.lean` | Mendler §2.1, without `true` and with named atoms | not yet |
| judgments | a list of formulas and a formula | none | |
| the family of rules | `CirND`, with `Schema`, `InstOf`, `Statements.lean` | none: designed | not yet |
| the calculus the theorems are about | `CAx`, `CirD`, `LaxLogic/PLL/Semantics/CircuitLogic.lean` | none: designed | not yet |
| executions, readings, solutions | `Exec`, `shift`, `Reading`, `LSol`, `LSolves`, `Circuits.lean`, `CircuitsLax.lean` | Mendler §2.2 | not yet |
| validity | `UnboundedValid`, `CircuitLogic.lean`; `ValidFor`, `Statements.lean` | Mendler: `φ ∈ PST` | not yet |
| what a reading says of its atoms | `Excl`, `Same`, `Statements.lean` | Mendler: `¬(a = 1 ∧ a = 0)` | not yet |
| the ◯-free schemes | `IAx`, `MAx`, `IpcD`, `Statements.lean`; `IPLND`, `LaxLogic/PLL/ND/NDCore.lean` | Mendler §4.3 | not yet |
| constraint models, forcing | `ConstraintModel`, `force`, `LaxLogic/PLL/Semantics/Kripke.lean` | 1997 paper, §3 | not yet |
| frames, truth at a world | `Tr`, `IsFrame`, `TrueIn`, `CircuitFrames.lean` | none | not yet |
| the finite model | `canonVal`, `canonModel`, `Statements.lean`; `upModel`, `CircuitSchematicFrames.lean` | none | not yet |

## The statements

### S1. The soundness of the moves

    PST.SoundT CirJ          (where a move applies and its premises have derivations in CirND, so has its conclusion)

`soundND`, `LaxLogic/PLL/PST/Explore.lean`.  Source: none.  Status: OPEN
(stage 1).

### S2. Every derivation of the family is a derivation of the proof system

    CirND Γ φ → Nonempty (Der PST ⟨Γ, φ⟩)

`famToDer`, `LaxLogic/PLL/PST/Explore.lean`.  Source: none.  Status: OPEN
(stage 1).

### G1. The schemas by name are the axioms; the family is the calculus

    InstOfIff :  ∀ χ, CAx χ ↔ ∃ s, InstOf s χ
    CirNDIff  :  ∀ Γ φ, Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ

Source: none.  Screened: by inspection, constructor against constructor.
Status: OPEN.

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
`[¬p | ¬q] r` not valid.  All four as predicted.  Status: OPEN.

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
Status: OPEN.

### G4. The finite model property

    CanonicalModel :
      ∀ 𝒱 φ, Over 𝒱 φ → (UnboundedValid φ ↔ ∀ w, (canonModel 𝒱).force w φ)
    FiniteModelProperty :
      ∀ φ, ¬ UnboundedValid φ →
        ∃ M : ConstraintModel, Finite M.W ∧
          (∀ ψ, UnboundedValid ψ → ∀ w, M.force w ψ) ∧ ∃ w, ¬ M.force w φ

Source: none for this logic; the form is that of the 1997 paper's Theorem
4.6.  Screened: by the argument from `IsTruth.force_iff` at the identity
substitution, `exists_derivable` and `frameValid_of_proper`, all PROVED; no
cell.  Status: OPEN.

### G5. Mendler's Propositions 4.1(ii) and 4.2

    SomehowAdmissible :  ∀ φ, UnboundedValid (◯φ) → UnboundedValid φ
    SomehowNotNot     :  ∀ φ, CirD ∅ (◯φ ↠ ¬¬φ)
    ClassicalCollapse :  ∀ φ, CirD {¬¬φ ↠ φ} (◯φ ↠ φ)

Source: Mendler 2000, Proposition 4.1(ii); Proposition 4.2 and the sentence
after it.  Screened: `◯(p ∨ q) ↠ ¬¬(p ∨ q)` valid, by `decide`.  Status: OPEN.

### G6. Independence

    Independent s :=
      ∃ χ, InstOf s χ ∧ ¬ DerivableWithout s χ

where `DerivableWithout s φ` is: `φ` has a `LaxND` derivation from a list of
instances of the schemas other than `s`.

| | statement | the argument in hand | screened | status |
|---|---|---|---|---|
| G6.1 | `Independent .noFail` | read `◯φ` as `⊥ ↠ ⊥`: the other six schemas become derivable in IPC with *split* and *linear*, `¬◯⊥` becomes `¬⊤` | | OPEN |
| G6.2 | `Independent .orDist` | read `◯φ` as `¬¬φ` | `¬¬(p ∨ q) ↠ ¬¬p ∨ ¬¬q` not valid, by `decide` | OPEN |
| G6.3 | `Independent .bounded` | erase `◯` | `((¬¬p ↠ p) ↠ (¬¬p ↠ p)) ↠ (¬¬p ↠ p)` not valid, by `decide` | OPEN |
| G6.4 | `Independent .split` | truth at each world of a frame, in place of truth of a disjunct of the normal form | the instance `(std s ↠ s ∨ std t) ↠ (std s ↠ s) ∨ (std s ↠ std t)` is valid and is false at the waiting world `∅` of the frame `𝒞 = {∅, {s}, {s,t}}`, `ℰ = {∅, {s}}`, by `decide` | OPEN |
| G6.5 | `Independent .linear` | the five up-sets of the four-point frame with one top and two incomparable points below it, every point running | on paper only | OPEN |
| G6.6 | `Independent .delay` | none | | OPEN, no argument either way |
| G6.7 | `Independent .wait` | none; a first attempt at a countermodel on a chain with a delayed point failed (∨-free formulas do not separate such a point from the two points above it) | | OPEN, no argument either way |

Source: none.

## Refuted

| statement | the countermodel, or the proof of the negation | where it is checked | what replaced the statement |
|---|---|---|---|
| (none so far) | | | |

A prediction of the operator's that was wrong, recorded here because the
paper cites the fact: formula (4) of Fairtlough and Mendler 2003,
`((((p ↠ ◯q) ↠ ◯q) ↠ ◯r) ∧ ((p ↠ ◯q) ↠ ◯r)) ↠ ◯r`, was expected not to be
valid and is valid (by `decide`, 2026-12-18; not yet a kernel check).

## Not goals

| result | the reason |
|---|---|
| a cut-free sequent calculus, cut elimination | no calculus in any source read; none designed.  OPEN |
| the complexity of validity | no route in hand.  OPEN (Mendler §5 asks) |
| a proof system that computes bounds (Mendler §5, conjectured to exist) | the soundness proofs of *split* and of the schemas after it are by contradiction and give no bound.  OPEN |
| Mendler's Theorem 4.5, Propositions 4.6 to 4.9, Theorems 4.12 and 4.14 | about PST on one or two signals, or about other classes of behaviours; not about the calculus |
| normalisation, Church–Rosser, the existence property | do not apply (`record.md` §1) |

## Summary

| | PROVED | REFUTED | OPEN |
|---|---|---|---|
| of the goals from the standing list (G4; the deduction theorem and the disjunction property were proved before the campaign) | 0 | 0 | 2 |
| of the other goals (G1, G2, G3, G5, G6) | 0 | 0 | 18 |
| of our own (S1, S2) | 0 | 0 | 2 |
