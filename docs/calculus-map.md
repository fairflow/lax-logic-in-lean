# A map of the calculi

This development contains seven or eight distinct proof systems for propositional
lax logic, several of them named after their originators and several of them
repairs or extensions of one another. Confusing them is easy and has happened
more than once. This page says, for each: what it is, whose it is, where it
lives, what is proved about it here, and what depends on it.

Read the second table first if you only want to know **which system a given
result is really about**.

---

## The systems

### `LaxND` — natural deduction, the reference system

* **File**: `LaxLogic/PLL/ND/NDCore.lean` ("a slime-free core ND system for PLL,
  with conservativity over IPL"), with the formula type in
  `LaxLogic/PLL/Syntax/Formula.lean`.
* **Whose**: standard; the axioms are Fairtlough and Mendler's `◯R`, `◯M`, `◯F`
  (Inf. Comput. 137(1), 1997, p. 5).
* **Status here**: this is the reference notion of provability.
  `Deriv Γ φ := Nonempty (LaxND Γ φ)` is what "PLL proves" means throughout the
  repository. When a paper-level claim is stated, it is stated in these terms.

### `SC` (F&M's GPLL) — the cut-free sequent calculus

* **File**: `LaxLogic/PLL/Sequent/Sequent.lean` ("a cut-free sequent calculus for PLL,
  and cut elimination, F&M Theorem 2.6").
* **Whose**: Fairtlough and Mendler, 1997, Figure 2. Iemhoff calls it GPLL.
  It has explicit contraction.
* **Status here**: cut elimination is mechanised, and with it the subformula
  property, the **disjunction property** (`disjunction_property`, F&M Lemma
  2.7(i)) and the admissible inverse of necessitation.
* **Depended on by**: the visibility proofs (`wip/visible.lean`) — the Harrop
  argument is an induction on cut-free `SC` derivations, and the fact that a
  boxed hypothesis can never help produce a disjunction is a feature of this
  calculus's `laxL` rule, whose conclusion succedent must itself be boxed.

### `G3iLL`, `G4iLL` — Iemhoff's calculi

* **Whose**: Rosalie Iemhoff, "Proof Theory for Lax Logic" (arXiv:2209.08976;
  published as a chapter, 2024). `G3iLL` is `G3ip` plus F&M's `R◯`/`L◯`;
  `G4iLL` is the contraction-free, terminating refinement.
* **Status here**: **`G4iLL` is machine-checked INCOMPLETE for PLL**, and
  contraction is not admissible in it — `LaxLogic/PLL/G4/G4Gap.lean`. The witness is
  `◯((◯p→r)→◯p), ◯p→r ⇒ r`, derivable in `SC` and rejected by the verified
  `G4` decider; with two copies of `◯p→r` it *is* derivable, which is how
  contraction fails. The shape is Howe's (MSCS 2001, §5), so his conjecture that
  lax logic admits no contraction-free calculus survives its claimed refutation.
* **Consequence, recorded 2026-07-08**: Iemhoff's uniform-interpolation theorem
  for PLL (her Thm 6 / 8.4) routes through her Cor. 8.1, whose adequacy needs
  `G4iLL ≡ PLL`. Craig interpolation is unaffected, its proof using `G3iLL`
  only. This is why the repository builds its own repaired calculus rather than
  importing hers.

### `G4h` / `G4c` — the repaired calculus, and the one everything runs on

* **File**: `LaxLogic/PLL/G4/G4H.lean` ("G4iLL″, height-indexed"). `G4h n Γ C` is
  the height-indexed relation; `G4c Γ C := ∃ n, G4h n Γ C` (`LaxLogic/PLL/G4/G4H.lean:97`).
* **Whose**: ours, repairing `G4iLL`. Revisions 2 and 3: `laxL` is `G3`'s `L◯`;
  `L◯→″` and `R◯→″` keep the full context in premise 1, following the `G3`
  `L⊃` discipline. That discipline is required rather than stylistic — the
  contraction of a doubled `◯φ→ψ` fired by consuming `R◯→` is semantically
  unfixable.
* **Status here**: unconditional and sorry-free — cut (`G4c.cut`), full
  contraction cut-free (`G4c.contract`), completeness (`completeness`,
  `LaxLogic/PLL/G4/G4HComp.lean:99`) and the equivalences `equiv_sc`, `equiv_nd`, `equiv_tm`.
  So **`G4iLL″ = SC = LaxND = Tm`**: a complete cut-free calculus for PLL with
  all structural rules admissible.
* **Depended on by**: essentially everything computational. The proof terms and
  searcher (`LaxLogic/PLL/G4/G4Term.lean`, including `G4cTm.find`), the decider
  (`LaxLogic/PLL/G4/G4Dec.lean`, F&M Theorem 2.8), the countermodel emitter
  (`LaxLogic/PLL/Semantics/CountermodelEmit.lean`), the interpolant tables `itpE`/`itpA`
  (`LaxLogic/PLL/UI/G4UITrunc.lean`) and hence the entire uniform-interpolation tower and the
  nine-round cascade campaign in `wip/`.

### `DerivU` — PCLL, the confluent extension

* **File**: `LaxLogic/PLL/Semantics/ConfluentComplete.lean` ("completeness of
  PLL + `◯(A∨B) ⊃ (◯A∨◯B)` for confluent constraint models"); namespace
  `ConfluentU`.
* **Whose**: the axiom and its frame condition are F&M's — Theorem 4.7, second
  bullet, p. 16, and **"mutually confluent" is their term**, matching
  `PLLFrames.MutuallyConfluent` character for character. The mechanisation is
  ours.
* **Status here**: sound and complete for mutually confluent constraint models;
  `force_somehow_iff_of_confluent` (the collapse of the `∀∃` clause to `∃`) is
  also theirs, p. 16.

### `DerivUNoFall` — PCLL plus `¬◯⊥`, the infallible extension

* **File**: `LaxLogic/PLL/UI/NoFall.lean`.
* **Whose**: **the completeness result is F&M's** — Theorem 4.7, first bullet,
  p. 16: "PLL + ¬◯*false* is sound and complete for the class of constraint
  models with F = ∅", proved there by the same route (discard the unreachable
  fallible triple from the canonical model).
* **Status here**: `derivUNoFall_iff_infallible_valid`, plus results that are
  ours: `varfree_dichotomy` (the variable-free fragment collapses to `{⊥, ⊤}`;
  the proof uses the axiom exactly once, in the `◯` case, and never uses
  distribution, so it applies verbatim to PLL + `¬◯⊥`), `exUI` / `allUI`
  (uniform interpolation into the variable-free fragment, trivial once that
  fragment is two elements — the ≥ 2-variable problem is deliberately not
  asserted), and `derivUNoFall_iff_IPLND` in `LaxLogic/PLL/UI/NoFallNF.lean`
  (**conservativity over IPC on the `◯`-free fragment**: on `◯`-free sequents
  PCLL + `¬◯⊥` proves neither more nor less than IPC — both hypotheses are
  `isIPL`, so it says nothing about a formula carrying a `◯`.  Ours, not
  F&M's; it calibrates uniform interpolation, since full UI here contains
  full UI for IPC by Pitts).
* **What `¬◯⊥` does NOT do, flagged 2026-08-31**: it does not collapse `◯`.
  `◯` survives on atoms and implications — that is exactly what the `◯`-normal
  form of `LaxLogic/PLL/UI/NoFallNF.lean` is for.  The word "collapse" in this development
  refers ONLY to the VARIABLE-FREE fragment (`varfree_dichotomy`), infinite in
  PLL and PCLL because `◯⊥` generates a Rieger–Nishimura-style ladder.
  Reading "infallible collapse" as "`◯` becomes vacuous" put a false claim
  into the calculus ledger; the phrase has been removed from the table below.
* **Naming caveat, flagged 2026-08-07**: the theorem name says
  "infallible_valid" but the model class is *mutually confluent **and***
  infallible, which is strictly smaller than F&M's `F = ∅` class — on the plain
  `F = ∅` class distribution genuinely fails. F&M state their two bullets
  separately and never the conjunction; ours is a routine merge of their two
  specialisations. The name should be corrected.

### `LJF◯` — the lax-flagged focused calculus, and the interpolant

* **Files**: `LJF/OCore.lean` (frozen — syntax, the four judgments,
  weights, the modal interpolant `interp` with its termination, and soundness),
  `LJF/ORows.lean` (the three station maps `eConjRows` /
  `truStationRows` / `laxRows`, and the nine aggregate equations),
  `LJF/O.lean` (the minimality development). Direction-neutral
  infrastructure: `LJF/OHeight.lean` (height-indexed judgments + equivalence),
  `LJF/OUniverse.lean` (subformula closures), `LJF/OSearch.lean` (the decider
  round-trip), `LJF/OFuel.lean` (`interpF`, the fuel-founded retention
  interpolant). **Zero imports** throughout — not mathlib, not `Deriv`, not
  `G4c`.
* **Whose**: ours. It is the `◯`-extension of `LaxLogic/Focusing/LJF.lean`, which is
  itself **not a port**: that file's header records that it is built from its
  own rules, importing nothing, so that "the *technique* is what is under
  test". The focusing discipline — polarised formulas and the four judgments
  `Inv` / `Stab` / `RFocus` / `LFoc` — is LJF-style, after Liang and Miller;
  no metatheory is borrowed from any other calculus here. The modal part is
  three rules and a coercion: `circ` in the syntax; `circR`, which *sets* its
  premise to lax from either flag; `circL`, the only rule with modal content
  and lax-only — F&M's `SC` side condition "the succedent must be
  `◯`-shaped", recast as a phase condition; and `laxOf`, the truth-to-lax
  coercion at the stable judgment, without which the calculus misses `◯φ` for
  provable implicational `φ`.
* **Status here**: soundness of both interpolants — **E1 (`eSound`) and A1
  (`aSound`) — is PROVED outright**, together with `interp_pfree` (the
  interpolant is `p`-free), `idNeg`, and the G4iLL-blocker standing test
  (`BlockerTest.blocker`, axiom-free). Minimality — **E2 (`satE2`) and A2
  (`satA2`) — is sorry-free and machine-checked but CONDITIONAL** on a single
  isolated typed obligation, `CimpAnt`, the `◯`-implication antecedent miner
  (staged exactly as `DykAnt` was; `dykAnt` discharges the intuitionistic
  analogue, but *relative to* `CimpAnt`, since it lives in the same
  parameterised mutual). Seven `#guard_msgs` axiom pins. **Uniform
  interpolation for PLL is OPEN and is not claimed**: it needs `CimpAnt`
  discharged, plus the interpolant read-back through `negOfO`.
  **Focalization for PLL — once the other half of this — is PROVED**
  (2026-08-13): `bridge_iff` in `LJF/OBridge.lean`,
  `[propext, Quot.sound]`, no choice — MERGED (the LJF split-out of
  2026-08-22 brought it in; an earlier note here saying "on branch
  `claude/t1-lax-logic-refutation-37c0bf`, not yet merged" was stale,
  corrected 2026-08-31). Clause-by-clause detail, with the
  four forced departures from paper practice: `docs/ljfo-fidelity.md`.
* **Depended on by**: its own family — `LJF.ORows`, `LJF.O`, `LJF.OHeight`,
  `LJF.OUniverse`, `LJF.OSearch`, `LJF.OFuel`, and the four `wip/ljfo_*`
  probes (`_eval`, `_attack`, `_attack_weights`, `_crosscheck`) — and,
  since 2026-08-31, by `Gbu◯` completeness: `gbuC_complete`
  (`wip/gbu_ljfo.lean`) rests on `bridge_iff`.  (The earlier claim here
  that no result elsewhere rests on it is superseded.)
* **Do not confuse with the θ-chain results.** `thetaStabilises`,
  `thetaNotStrict` and the GZ-candidate-cell analysis (`wip/ljfo_theta_*`) are
  **`LaxND`** statements about PLL formulas — `Nonempty (LaxND Γ φ)` —
  certified by `PLLND.Search.prove?Bounded` and revalidated by the kernel.
  They concern the *cell* the LJF◯ construction was aimed at, not the
  construction, and they would stand unchanged if LJF◯ were abandoned.

### `Gbu◯` — the two-judgment provability calculus, complete for PLL

* **Files** (promoted out of `wip/` on 2026-09-02, lakefile library
  `FRJGbu`): `FRJ/Gbu/Base.lean` (`Gbu`, `◯`-free), `FRJ/Gbu/Circ.lean`
  (`Gbu◯`: the regular judgment `Ψ ⇒g C` / `GbuRC` and the irregular
  right-focused judgment `Ψ →g C` / `GbuIC`, with the three `◯` rules),
  `FRJ/Gbu/Transport.lean` (`≐`-transport of derivations),
  `FRJ/Gbu/LaxND.lean` (the translation into `LaxND`); still in `wip/`:
  `wip/gbu_ljfo.lean` + `wip/gbu_ljfo_support.lean` +
  `wip/gbu_ljfo_transport.lean` (the LJF◯ → Gbu◯ translation; not core
  by Matthew's ruling of 2026-09-02, see `wip/README-gbu-residue.md`).
* **Whose**: `Gbu` is Fiorentini & Ferrari §5; the `◯`-extension is
  ours, including the licenced `|◯C|` adaptation of `L⊃ᵢ` (2026-08-31:
  side condition `A ∈ Sf^R G` in place of the size bound; the
  justifying underivable-but-valid cell is documented at the rule).
* **Status**: soundness `pll_of_provableGbuC` `[propext]`;
  conservativity over `Gbu` on `◯`-free `G`
  (`provableGbuC_iff_provableGbu`, `[propext]`); **completeness for
  PLL PROVED (2026-08-31)**:

      gbuC_complete : Nonempty (LaxND [] φ) → ProvableGbuC (ofPLL φ)

  `#guard_msgs`-pinned `[propext, Quot.sound]`, in
  `wip/gbu_ljfo.lean` — composition of `bridge_iff` (LJF◯
  focalization) with the mode-generic CPS translation `tInv`.  With
  soundness, `Gbu◯` is complete in itself; the `◯L`/`◯R`
  admissibility questions of `wip/gbu_ndrules.lean` are corollaries.
  Sequent form via the `LaxND` deduction theorem
  (`gbuC_sequent_complete`, same file, same pin):
  `Nonempty (LaxND Γ φ) → ProvableGbuC (ofPLL (bigAnd Γ ⊃ φ))`.
  **Syntactic soundness for `LaxND` PROVED (2026-09-02)**, the partner
  of `gbuC_complete` in the other direction:

      laxND_of_provableGbuC : ProvableGbuC G → Nonempty (LaxND [] (toPLL G))

  `[propext, Quot.sound]`, `FRJ/Gbu/LaxND.lean` (`laxOfR`/`laxOfI`, a
  mutual structural translation of the 24 constructors, cut written as
  `impElim (impIntro q) p`).  A second, independent completeness proof
  comes from the FRJW side (`gbuw_complete` + `soundnessW`, next
  section).
* **Do not confuse**: FRJ-family objects (FRJ / FRJV / FRJW) are
  DISPROOFS; `Gbu◯` derivations are proofs.  The FRJ database/search
  route to `Gbu◯` completeness (`searchO`, Theorem 8◯) is RETIRED —
  its two supplies are jointly unsatisfiable
  (`residues_unsatisfiable`, `wip/gbu_search_circ.lean`).

### `FRJ◯` and `FRJV` — the earlier modal refutation calculi

* **Files**: `FRJ/Calculus.lean` (the paper family `FRJr`/`FRJi`,
  `Provable`), `FRJ/Sound.lean` (`soundness`); `FRJ/CalculusV.lean`
  (FRJV, the RefAt repair of the three barren joins, `ProvableV`),
  `FRJ/SoundV.lean` (`soundnessV`).
* **Whose**: FRJ(G) is Fiorentini–Ferrari (TOCL 2020); the `◯`
  extension FRJ◯ and its repair FRJV are ours.
* **Status**: soundness PROVED for both, `[propext, Quot.sound]`:

      soundness  : Provable G → ¬ PLL G
      soundnessV : ProvableV G → ¬ PLL G

  Completeness of the paper calculus FRJ◯ is REFUTED, kernel-checked,
  `[propext, Quot.sound]`:

      FRJ80.not_CompletenessFRJ : ¬ Certified.CompletenessFRJ
      Certified.CompletenessFRJ := ∀ G, ¬ PLL G → Provable G

  (`wip/frj80_noprov.lean`, witness #80; a second witness,
  `FRJ81.frj_incompleteness_81 : ¬ PLL G81 ∧ ¬ Provable G81`, is in
  `wip/frj81_noprov.lean`).  Completeness of FRJV was never
  established: the attempt was abandoned for FRJW, and it is not an
  open problem.  The complete refutation calculus is FRJW (next
  section).
* **Do not confuse**: a miss of the FRJ◯ or FRJV engine is
  `not-found-within-bound`, never a verdict.

### `FRJW` — the modal forward refutation calculus, and the decision chain

* **Files**: `FRJ/CalculusW.lean` (the two judgments, regular
  `t : Γ ⇒ C` / `FRJWr` and irregular `Ξ ; Θ → C` / `FRJWi`, and
  `DisprovableW`), `FRJ/StepW.lean`, `FRJ/ExtractW.lean`,
  `FRJ/SoundW.lean` (`soundnessW : DisprovableW G → ¬ PLL G`); the
  decision chain `FRJ/Gbu/W/{Dichotomy, DB, CircDB, Corner, Search,
  Closure, Exclusion, Saturate}.lean` (promoted from `wip/` on
  2026-09-02, library `FRJGbu`); the syntactic bridge
  `FRJ/Gbu/W/LaxND.lean`.  Notation: `docs/notation.md`.
* **Whose**: FRJ(G) is Fiorentini–Ferrari (TOCL 2020); the `◯`
  extensions (FRJ◯, its RefAt repair FRJV, and FRJW, the calculus
  paired with `Gbu◯`) are ours.
* **Status** (all `[propext, Quot.sound]`, no choice; in
  `FRJ/Gbu/W/Saturate.lean` unless said):

      decideGbuW G     : ProvableGbuC G ⊕' DisprovableW G
      frjw_complete    : ¬ ProvableGbuC G → DisprovableW G
      gbuw_complete    : ¬ DisprovableW G → ProvableGbuC G
      provableGbuC_iff_pll : ProvableGbuC G ↔ PLL G
      disprovableW_iff_not_pll : DisprovableW G ↔ ¬ PLL G
      decidePLL G      : Decidable (PLL G)
      decideGbuWData G : GbuRC G [] G ⊕ (Σ' t Γ, FRJWr G t Γ G)

  and, composing with `laxOfR` (`FRJ/Gbu/LaxND.lean`), in
  `FRJ/Gbu/W/LaxND.lean`:

      PLL_iff_laxND : PLL (ofPLL φ) ↔ Nonempty (LaxND [] φ)
      finite_poset_model_property :
        Nonempty (LaxND [] φ) ↔ ∀ K : Kripke, K.valid (ofPLL φ)
      decideLaxND φ : Decidable (Nonempty (LaxND [] φ))

* **Do not confuse**: (i) `FRJ.PLL A` (`FRJ/Basic.lean:567`) is
  SEMANTIC, validity in every finite rooted POSET constraint model
  (`FRJ.Kripke`, antisymmetric order); it coincides with `LaxND`
  provability only through `PLL_iff_laxND`, and the finite POSET model
  property is strictly more than `finite_model_property`
  (`LaxLogic/PLL/Semantics/FiniteModel.lean`), whose filtration models are
  preorders; the ≤-quotient of a preorder model does NOT preserve
  `◯`-forcing (`wip/quot_cm.lean`, four worlds, `[propext]`).
  (ii) FRJW objects are DISPROOFS.  (iii) `decideGbuW` is a proof
  object, not a practical algorithm: the search is `searchW`, the
  fuel is the pigeonhole over canonical keys.
* **Exposition**: `docs/frjw-explainer.md` (the proof strategy, with
  proof-state traces), `docs/searchw-architecture.md`,
  `docs/frjw-compaction.md`, `docs/frjw-complexity-comparison.md`.

### `SubTab` — the signed tableau for subframe models, with certificates

* **Files**: `LaxLogic/PLL/SubTab/` (library `SubTab`, a default target):
  `Semantics.lean` (choice-free soundness for subframe models, and
  completeness for the finite decidable ones, `FinDec`), `Sound.lean` (the
  certificates and their checkers), `Steps.lean`, `Dich.lean`,
  `Model.lean`, `Complete.lean` (completeness of the tableau),
  `Translate.lean` (closed tableaux as `LaxND` derivations), `ModelEnum.lean`
  (the finite-model enumeration), `Tableau.lean` (the untrusted producer
  `SubTab.solve` and refuter `SubTab.refute`), `Engine.lean` (the
  lean-certify engine), `Gates.lean` (negative tests), `Facts.lean`
  (29 generated facts), `Source.lean` (the certificates as Lean source and
  the `Repr TCert` instance; from `tools/SubTab/` 2026-10-27); the import
  closure is free of `tools/` and `wip/`, and of `sorry` (2026-10-27).  The
  formula parser is `LaxLogic/PLL/Syntax/Parse.lean`.  The deciders and the
  output layer are in `tools/SubTab/` (library `SubTabTools`: the settings;
  executables `pllfast`, `subtabdecide`, `refbench`; `TOOLS.md` §2–3).
  Moved here on 2026-10-22, declaration names unchanged.
* **Semantics**: subframe models (`LaxLogic/PLL/Semantics/Subframe.lean`), an
  intuitionistic Kripke model with a set `S` of points, no fallible worlds,
  and

      x ⊩ ◯A  ⟺  ∀ y ≥ x, y ∈ S → y ⊩ A

* **The calculus**: a node is a signed sequent `⟨b, Γ, Δ⟩` (`SSeq`) at one
  world: the formulas of `Γ` true there, those of `Δ` false there, and
  `b = true` when the world is an `S`-point.  Within a world: the closing
  rules (`⊥ ∈ Γ`; `A ∈ Γ` and `A ∈ Δ`); the left rules for `∧`, `∨`, `↠`
  (`A ↠ B ∈ Γ` branches into `A` false or `B` true) and, at an `S`-point
  only, `◯` (`◯A ∈ Γ` adds `A` to `Γ`); the right rules for `∧`
  (branching) and `∨`; and two persistence rules, `A ↠ B ∈ Δ` with
  `A ∈ Γ` adds `B` to `Δ` (`impLoc`) and, at an `S`-point, `◯A ∈ Δ` adds
  `A` to `Δ` (`boxLoc`).  Two rules open a new world above, inheriting
  `Γ` and not `Δ`:

      A ↠ B ∈ Δ   gives   ⟨false, Γ ++ [A], [B]⟩       (impR)
      ◯A ∈ Δ      gives   ⟨true,  Γ,        [A]⟩       (boxR)

  All formulas are subformulas of the root formula, and the search is
  bounded by the measure `meas` (`Steps.lean`).
* **Certificates**: `TCert`, a closed tableau with one constructor per rule
  and formulas named by value, checked by the structural
  `check : SSeq → TCert → Bool`; `SubCM`, a finite subframe countermodel
  as tables (no fallible world), checked by `SubCM.refutes`.  Packaged as
  the lean-certify certifiers `yes`, `yes'` and `no`, and the engine
  `PLLND.SubTab.engine` (`LaxLogic/PLL/SubTab/Engine.lean`).
* **Whose**: ours (2026-10).  The ◯-free rules are those of a
  multi-succedent signed tableau for intuitionistic logic over Kripke
  models; the `S`-point marking and the three `◯` rules are designed for
  subframe models.
* **Status** (PROVED, all `[propext, Quot.sound]`, pinned by
  `#axioms_within`; `Holds φ := Nonempty ([] ⊢ φ)`, `⊢` being `LaxND`):

      check_sound c s : check s c = true → ∀ (M : SubframeModel) [FinDec M] (x : M.W), ¬ Refutes M x s
      holds_of_check : check ⟨false, [], [φ]⟩ c = true → Holds φ
      SubCM.refutes_sound : m.refutes φ = true → Holds φ → False
      complete φ : (∃ c, yes.check φ c = true) ∨ (∃ m, no.check φ m = true)
      derive_of_check c s : check s c = true → Nonempty (s.ant ⊢ s.goal)
          where ⟨false, Γ, Δ⟩.goal = ⋁Δ,  ⟨true, Γ, Δ⟩.goal = ◯⋁Δ,  ⋁[] = ⊥
      holds_of_check' : check ⟨false, [], [φ]⟩ c = true → Holds φ
      completeness_fin φ : (∀ (M : SubframeModel) [FinDec M] (x : M.W), M.force x φ) → Holds φ
      CF.derivable_iff_valid :
        Nonempty ([] ⊢ θ) ↔ ∀ (M : SubframeModel) [FinDec M] (x : M.W), M.force x θ

  The translation is also data (2026-10-22): `def`s into `LaxND`, after
  `LJFO.provable_of_checkDeriv`, from which the theorems above are read off
  (`derive_of_check c s h = ⟨deriveOf c s h⟩`, `holds_of_check' h = ⟨termOf φ c h⟩`):

      deriveOf : (c : TCert) → (s : SSeq) → check s c = true → (s.ant ⊢ s.goal)
      termOf (φ : PLLFormula) (c : TCert) (h : check ⟨false, [], [φ]⟩ c = true) : [] ⊢ φ

  `pllfast` turns a closed tableau into a proof term with `termOf` and
  `ndToTm`.

  Each tableau result has its ◯-free instance proved first
  (`dich_boxFree`, `complete_boxFree`, `deriveOf_boxFree`,
  `derive_of_check_boxFree`, `completeness_fin_boxFree`).  Every declaration
  of the library is within `[propext, Quot.sound]`, with no exception
  (sweep, 2026-10-22: 795 declarations).
* **Do not confuse**: (i) the two yes sides.  `holds_of_check` (certifier
  `yes`) goes through `CF.completeness`, hence through FRJW
  (`FRJ.Gbu.W.decideLaxND`); `holds_of_check'` (certifier `yes'`) goes
  through `termOf` and reaches no `FRJ` constant, nor do `deriveOf`,
  `derive_of_check` and `completeness_fin` (checked 2026-10-22 on the
  transitive closure of the constants used).  `complete` names `yes`, so it
  does reach FRJW.
  (ii) `dich` and `complete` are about the search of the proof, by strong
  induction on `meas`; the compiled producer `SubTab.solve`
  (`LaxLogic/PLL/SubTab/Tableau.lean`) is `partial` and unverified, its
  termination is a paper argument, and every answer it gives is judged by
  `yes` or `no`.  (iii) `SubframeModel.derivable_iff_valid`
  (`LaxLogic/PLL/Semantics/Subframe.lean`) is the classical theorem for
  all subframe models and uses `Classical.choice`; `CF.derivable_iff_valid`
  is the choice-free one, for the finite decidable models.

* **A move at a time** (2026-11-19): the tableau is an instance of the proof
  explorer of proof-tools (`LaxLogic/PLL/SubTab/Explore.lean`, library
  `SubTabExplore`, not a default target).  A move is a constructor of
  `TCert` without its subtrees, and `Move.rule` has the conditions and the
  premises of `check`.  A derivation of the explorer and a closed tableau
  are each computed from the other (PROVED, `[propext, Quot.sound]`):

      check_cert d : check s (cert d) = true                  for d : Der STab s
      cert_ofCert c s h : cert (ofCert c s h) = c
      holds_of_der : Der STab ⟨false, [], [φ]⟩ → Holds φ
      complete_script φ : (∃ ls, yesScript.check φ ls = true) ∨ (∃ m, no.check φ m = true)

  `yesScript` is the certifier whose certificate is a script: a list of
  moves, each at a numbered open goal, which the kernel runs.  It goes
  through `holds_of_check'`, so it reaches no `FRJ` constant.  The tactic is
  `subtab` (`ExploreTactic.lean`).  The campaign's record is
  `LaxLogic/PLL/SubTab/campaign/`.

### `CirD` / `St` — PLL with axiom schemas for circuits with unbounded delays

* **Files**: `LaxLogic/PLL/Semantics/` (`Circuits.lean`, `CircuitsLax.lean`,
  `CircuitLogic.lean`, `CircuitFrames.lean`, `CircuitComplete.lean`,
  `CircuitSchematic.lean`, `CircuitSchematicFrames.lean`; 2026-12-17) and
  `LaxLogic/PLL/PST/` (library `PST`; the campaign of 2026-12-18, record in
  `LaxLogic/PLL/PST/campaign/`; the explorer instance, library
  `PSTExplore`; stage 3, library `PSTRun`).  The paper: `PSTPaper/`,
  "An Axiomatisation of Propositional Stabilisation Theory".
* **Semantics**: validity in all circuits with unbounded delays,
  `UnboundedValid` (`CircuitLogic.lean`): one solution of `φ`, delays
  chosen in advance, works for every execution.  It is Mendler's
  Propositional Stabilisation Theory (Logic J. IGPL 8(6), 2000) without his
  exclusion axiom `¬(a = 1 ∧ a = 0)`; with it, `ValidFor lit`
  (`PST/Statements.lean`).  Equivalently, truth in all finite frames: a
  chain `𝒞` of sets of atoms, with the waiting states `ℰ ⊆ 𝒞`
  (`Tr`, `IsFrame`, `CircuitFrames.lean`).
* **The calculus**: `LaxND` with axiom schemas, each with a side condition
  (no `∨`, or no `∨` and no `◯`).  `CirD` (`CircuitLogic.lean`) has seven,
  `CAx`; `StD` (`PST/StatementsSix.lean`) has six, the seventh (*wait*)
  being derivable from *bounded*.  `CirND` (`PST/Statements.lean`) is the
  same as an inductive family into `Type` with one rule `ax` for a schema
  by name; it is the family of the explorer instance.  Not closed under
  substitution (`not_substitution_closed`).
* **Whose**: ours (2026-12-17); the semantics is Mendler's.  Mendler leaves
  an axiomatisation open (§5 of his paper).
* **Status** (PROVED; the theory within `[propext, Classical.choice,
  Quot.sound]`, the explorer within `[propext, Quot.sound]`; pins in the
  files, and every statement in `PST/campaign/statements.md`):

      cirD_iff : CirD ∅ φ ↔ UnboundedValid φ
      stComplete : StD ∅ φ ↔ UnboundedValid φ
      sixSchemas : StD Γ φ ↔ CirD Γ φ
      pstComplete : CirD (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ
      fragmentComplete : isIPL φ → (IpcD IAx ∅ φ ↔ UnboundedValid φ)
      mendlerConjecture : Injective lit → isIPL φ → (IpcD MAx (Excl lit) φ ↔ ValidFor lit φ)
      mendlerStandard : ManySignals lit → isIPL φ → (StandardFor lit φ ↔ FiniteProblemValid φ)
      finiteModelProperty, decUnboundedValid, disjunction_property
      independenceClassified : Independent s ↔ s ≠ .wait

  Stage 3 (certificates against validity, checked by `refutes`, and a
  Boolean decision over frames): statements R1 to R6 in
  `PST/RunStatements.lean`; see `statements.md` for their status.
* **Do not confuse**: (i) `UnboundedValid` (this logic) with `SchemValid`
  (`CircuitSchematic.lean`), its substitution-closed part, whose ◯-free
  formulas are Medvedev's logic `ML`; that part has no finite list of
  schemas over PLL if `ML` has none over IPC (a cited theorem, taken as a
  hypothesis).  (ii) St with iLC-h of Fairtlough and Mendler 2003: a
  different logic; formula (4) there is a theorem of St and not of iLC-h.
  (iii) The circuit models of F&M 1997 §7.2 (`Circuits.lean`), with fixed
  delays, are not this semantics.

### The term calculus and reduction

Not a logic, but frequently confused with one. `LaxLogic/PLL/G4/G4Term.lean` gives
proof terms for `G4c` and the searcher. Separately,
`LaxLogic/PLL/Normalisation/Reducibility.lean` and `LaxLogic/PLL/Normalisation/TopTop.lean` concern the
*proof-term* calculus of `LaxND` and its reduction: strong normalisation of the
full interleaved reduction (β for every connective plus `let`-assoc) via
Lindley–Stark `⊤⊤`-lifting. That is a result about terms, not about derivability.

---

## Which system is a given result really about?

| result | system | file |
|---|---|---|
| "PLL proves φ" | `LaxND` (`Deriv`) | `LaxLogic/PLL/ND/NDCore.lean` |
| cut elimination, disjunction property | `SC` | `LaxLogic/PLL/Sequent/Sequent.lean` |
| decidability (F&M Thm 2.8) | `G4c` | `LaxLogic/PLL/G4/G4Dec.lean` |
| countermodels, `checkB` certificates | `G4c` + constraint models | `LaxLogic/PLL/Semantics/CountermodelEmit.lean` |
| the interpolant tables `itpE` / `itpA` | `G4c` | `LaxLogic/PLL/UI/G4UITrunc.lean` |
| the uniform-interpolation tower and the cascade campaign | `G4c` | `wip/absorb_base.lean` and successors |
| join-primality / visibility proofs | `SC` (Harrop induction) | `wip/visible.lean` |
| the `◯`-depth hierarchy | `LaxND` + constraint models | `wip/depth*.lean` |
| distribution, confluence | `DerivU` | `LaxLogic/PLL/Semantics/ConfluentComplete.lean` |
| completeness for `F = ∅` (F&M Thm 4.7, first bullet) | `DerivUNoFall` | `LaxLogic/PLL/UI/NoFall.lean` |
| the VARIABLE-FREE collapse to `{⊥, ⊤}` | `DerivUNoFall` | `LaxLogic/PLL/UI/NoFall.lean` |
| conservativity over IPC on the `◯`-free fragment | `DerivUNoFall` | `LaxLogic/PLL/UI/NoFallNF.lean` |
| strong normalisation | proof terms of `LaxND` | `LaxLogic/PLL/Normalisation/TopTop.lean` |
| the modal interpolant `interp`; E1/A1 soundness | `LJF◯` | `LJF/OCore.lean` |
| the station maps and the nine aggregate equations | `LJF◯` | `LJF/ORows.lean` |
| E2/A2 minimality, conditional on `CimpAnt` | `LJF◯` | `LJF/O.lean` |
| completeness of `Gbu◯` for PLL (`gbuC_complete`) | `Gbu◯`, via `LJF◯` (`bridge_iff` + `tInv`) | `wip/gbu_ljfo.lean` |
| soundness of `Gbu◯` for natural deduction (`laxND_of_provableGbuC`) | `Gbu◯` → `LaxND` | `FRJ/Gbu/LaxND.lean` |
| soundness of the refutation calculi FRJ◯ and FRJV PROVED (`soundness`, `soundnessV`); completeness of the paper calculus FRJ◯ REFUTED (`FRJ80.not_CompletenessFRJ`); completeness of FRJV abandoned, not an open problem; FRJW complete (`decideGbuW`) | `FRJ◯`, `FRJV`, `FRJW` | `FRJ/Sound.lean`, `FRJ/SoundV.lean`, `wip/frj80_noprov.lean`, `FRJ/Gbu/W/Saturate.lean` |
| PLL decidable by simultaneous completeness (`decideGbuW`, `decidePLL`) | `Gbu◯` + `FRJW`, over the finite rooted poset models `FRJ.Kripke` | `FRJ/Gbu/W/Saturate.lean` |
| `LaxND` provability decidable choice-free; the finite POSET model property (`PLL_iff_laxND`, `decideLaxND`) | `LaxND`, via `Gbu◯` → `LaxND` and `FRJ.Kripke` | `FRJ/Gbu/W/LaxND.lean` |
| choice-free soundness for subframe models, completeness for the finite decidable ones (`CF.derivable_iff_valid`) | `LaxND` + subframe models, completeness via `FRJW` | `LaxLogic/PLL/SubTab/Semantics.lean` |
| every formula has a closed tableau or a finite subframe countermodel, both certificates checked by certifiers proved sound (`SubTab.complete`, `check_sound`, `SubCM.refutes_sound`) | `SubTab` + subframe models | `LaxLogic/PLL/SubTab/Complete.lean`, `Sound.lean` |
| a closed tableau is an `LaxND` derivation (`derive_of_check`; as data, `deriveOf`, `termOf`); completeness for finite subframe models from the tableau alone (`completeness_fin`) | `SubTab` → `LaxND` | `LaxLogic/PLL/SubTab/Translate.lean` |
| validity in all circuits with unbounded delays (Mendler's PST without exclusion): soundness, completeness, finite frames, decision (`cirD_iff`, `stComplete`, `decUnboundedValid`) | `CirD` / `St` (`LaxND` + axiom schemas) + frames | `LaxLogic/PLL/Semantics/CircuitComplete.lean`, `LaxLogic/PLL/PST/Results.lean` |
| PST with exclusion, the ◯-free fragment, Mendler's conjecture and Theorem 4.10, independence of the schemas | `St`, `IpcD` | `LaxLogic/PLL/PST/Results.lean` and `Results/` |
| the θ-chain, the GZ-candidate cell, `thetaStabilises` | `LaxND` (certificates from `G4c` search) | `wip/ljfo_theta_*.lean` |
| the 1-pv ∃p wrapper: `semExC_upper`/`semExC_adjunction` PROVED; the amalgamation conditional on `ClosedCollapse 6` — REFUTED-in-spirit (no collapse ≤ 7; `R₀ = 5` refuted outright), so the kernels stand OPEN; `SemExC1Definable` OPEN | `DerivU` + confluent constraint models | `wip/pcll1pv_stage*.lean`, `wip/closed_frag*.lean` |

---

## Provenance summary

Ours: the `G4iLL` incompleteness counterexample; the repaired calculus `G4c`
with its cut, contraction, completeness and equivalences; the decider; the
variable-free collapse under `¬◯⊥`; and everything about the structure of the
closed fragment RN(◯,{}) — the Rieger–Nishimura ladder embedded by `p ↦ ◯⊥`,
the families, the gap antichain, the descending chain with no floor, the
visibility proofs, and the strict `◯`-depth hierarchy; and `LJF◯` with its
modal interpolant — the focusing discipline is LJF-style after Liang and
Miller, but the calculus, the `◯` rules, the interpolant and everything
proved about them are ours. None of that appears in
F&M 1997, which contains no "Rieger", no "variable-free", no "closed fragment"
and no interpolation at all. The subframe tableau `SubTab`, with its
certificates, its completeness and its translation into `LaxND`, is ours too
(2026-10). The calculus `CirD` / `St` for circuits with unbounded delays is ours
(2026-12-17); its semantics is Mendler's (2000).

Theirs: the axioms and both sequent presentations; cut elimination; the
constraint-model semantics with fallible worlds and the `∀∃` clause for `◯`
(our forcing definition reproduces theirs field for field); soundness and
completeness; mutual confluence as the frame condition for distribution and its
completeness theorem; and the infallible completeness theorem. Their stated open
problems all concern Circuit-PLL expressibility — none concern the closed
fragment, interpolation, linearity or complexity.
