# HANDOFF — lax-logic-in-lean (fairflow/lax-logic-in-lean)

## 2026-08-29a — `TagLeafV` is REFUTED: the lift's interface is uninhabited, and (LIFT) must be reached another way

Branch `claude/frj-redevelopment-69005f`.  The campaign's open item 1
("prove reached `TagLeafV` instances always constructible") is **closed
in the negative**, kernel-checked.  Two increments, both sorry-free and
pinning `[propext, Quot.sound]`.

### 1. The interface was first SHRUNK (wip/minmodv_liftmain.lean)

`RegWitV` constrains the derivation's world only through `K.le a wld`
and `Λ*_wld ⊆ ctx`; the goal must be refuted at `a`, NOT at `wld`.  Two
moves the round-2 recursion did not use, both decidable, both inserted
in the grade-1 prime/or branch ahead of `tl`:

* `RegWitV.mono : K.le a b → RegWitV K G b C → RegWitV K G a C` — a wit
  transports DOWNWARD along `≤` unchanged.  Hence the **strict-refuter
  walk** `strictRef K a C` (the `v > a` still refuting `C`): re-anchor
  there, `ht` drops, recurse.  Run to exhaustion it leaves the demand
  only at a SOLE REFUTER.
* The **coverage re-anchor** `axAnchor K G a C`: `Ax^R` is barren with
  no semantic side condition, so a PRIME goal closes outright as soon
  as some `v ≥ a` has `Λ*_v ⊆ Ĝ_at \ {C}` — a world where the goal may
  even be FORCED.  (`regPrimeV_ax` with its `hloc`/`impPart` hypotheses
  replaced by one subset test, at a world that may be strictly above.)

`TagLeafV` accordingly gained `hsole` and `hax`; `tagLeafV_of_hloc` is
still vacuous, `completenessV_of_hloc` still re-derives `completenessV`,
and both instance cells (`provableV_residue_lifted`,
`provableV_circ_peirce_lifted`) revalidate.

### 2. Then the shrunken interface was REFUTED (wip/tagleaf_refute.lean)

    theorem V.not_clo_of_tagged (d : FRJVr G t Γ C)
        (ht : t = .barren ∨ ∃ W, t = .chain W ∧ Covers Γ W C) :
        ¬ Clo Γ C ∧ ¬ Clo Γ (◯C)

`lemma39R` forces the whole of `Γ` at the root of `Mod(d)` and refutes
`C` there; `tag_cone` refutes `C` on the rest of the root's modal cone;
so the root forces neither `C` nor `◯C`.  **A tagged row can retain
neither its own goal nor the goal's `◯`.**

The separating cell.  `K₂` = the 2-chain `⊥ ≤ ⊤`, `Rm = ≤`, `p` at `⊤`
only, infallible; `G = ◯p ⊃ p` (the co-unit).  Then `Λ*_⊥ = [◯p]`
(circ-carrying) and `Λ*_⊤ = [p]`, the root refutes `G` and refutes
`C = p` while `⊤ ⊩ p`; `⊥` is a sole refuter; `Ĝ_at \ {p} = []` so
`hax` holds.  Every `TagLeafV` hypothesis is DISCHARGED, and its
conclusion would need a tagged row containing `◯p` (anchor `⊥`) or `p`
(anchor `⊤`) — both refuted above.

    theorem tagLeafV_K2_GC_uninhabited : TagLeafV K2 GC → False
    theorem no_universal_tagLeafV :
      ¬ (∀ K G, K.Infallible → ¬ K.valid G → Nonempty (TagLeafV K G))

The refutation uses only `hcirc`/`hsucc`/`hsole`/`hax`, so it kills the
ROUND-2 interface as well, not just the shrunken one.

### 3. What this does and does not say

It does NOT refute (LIFT).  The control is in the same file:
`provableV_GC : ProvableV GC`, via `completenessV_of_endpoints` (`K₂` is
cone-grounded).  The V-engine exhibits the derivation concretely —
`{◯p} ⇒ ◯p ⊃ p` with a **blocked** tag, i.e. through a fallible join,
which `minModL`'s FREE grade accepts and the TAGGED grade cannot.  So
the tagged demand is strictly stronger than provability: the interface
is the wrong object to inhabit.  For `(K₂, ◯p⊃p)`, `completenessV_lift`
is VACUOUS — a false hypothesis — while the goal is provable.

Where the tagged demand comes from, exactly: grade 1 is entered ONLY
from the irregular `◯Z` case, at `mz.e`/`mr.m`, both of which CONE-REFUTE
`Z` — and at a cone-refuted goal `tagPrimeP_join` fires, never `tl`.
Cone-refutation survives the `∧`-descent (a forced conjunct transports)
but NOT the `⊃`-descent to `minEta`'s world.  **So `tl` is reachable only
through a `⊃`-descent (or the corner's regular float) that loses
cone-refutation** — which is where the repair belongs.

### 3a. The criterion — CONSTRUCTED, not enumerated (Matthew, 2026-08-29)

The battery sweep below answered "how often is the interface empty?"
with a statistic.  That is the wrong instrument: the answer is a
theorem, read off two `Λ*` computations with no enumeration.

    theorem tagLeafV_empty_of_stuckAtom {K G w} {x : String}
        (hCR : atom x ∈ sfR G) (hCL : atom x ∈ sfL G)
        (hOCL : ◯(atom x) ∈ sfL G)
        (hnf : ¬ K.force w (atom x)) (hOC : K.force w (◯(atom x)))
        (hsole : ∀ u, K.le w u → u ≠ w → K.force u (atom x)) :
        TagLeafV K G → False

Call `(w, p)` a **stuck atom**: a variable occurring on both sides of
`G` (with `◯p` on the left), refuted at `w`, with `w ⊩ ◯p`, and forced
at every strict `≤`-extension of `w`.  Then `◯p ∈ Λ*_w` and `p ∈ Λ*_v`
for every `v > w`, so every anchor a `RegWitV` could choose is poisoned:
at `w` it must swallow `◯p`, above `w` it must swallow `p`, and
`not_mem_of_tagged` forbids both.  `tagLeafV_K2_GC_uninhabited'`
re-derives the `K₂` cell from the criterion as a consistency control.

So `completenessV_lift` is VACUOUS on the whole stuck-atom class — for
every goal carrying `p` and `◯p` on the left and `p` on the right, and
every model with such a world.  That is not a corner.

### 3b. Where the conflict can and cannot arise

Sharper, and the repair target.  The grade-1 entry worlds `mz.e`/`mr.m`
CONE-REFUTE `Z`, and cone-refutation is exactly incompatible with
`◯Z ∈ Λ*_{w₁}` (forcing `◯Z` needs an `Rm`-successor forcing `Z`).
**So at the entry worlds the conflict cannot happen.**  It is introduced
by the `⊃`-descent to `minEta`'s world, which drops cone-refutation
(the `∧`-descent keeps it).  A grade-1 recursion that preserved
cone-refutation would be conflict-free by construction; restoring it at
the `⊃`-descent — or replacing that descent — is the open design
question, and it is a STATEMENT question for review, not a proof grind.

### 4. The census, SUPERSEDED by §3a (wip/tagleaf_probe.lean, `lake exe tagleafprobe`)

Retained only as the record of how the shapes were first spotted; the
criterion subsumes its evidential role and its brute-force method is
retired (standing rule: construct countermodels, do not sweep).


Battery of 9 infallible models (wf-gated, watched negative control
`Mbad`, two independent circ-carrying detectors cross-checked, and a
watched POSITIVE control for the coverage re-anchor) × exhaustive goals
over `{p,q,⊥}` × the typed V-engine.

| stratum | tl-configs | closed by re-anchor | closed by walk | residue | residue with a RegWitV row |
|---|---|---|---|---|---|
| size ≤ 5 | 76 | 16 | 12 | 48 | 0 |
| size ≤ 6 | 1691 | 282 | 271 | 1138 | 68 |

Cone-trivial refuters: 0 at both strata — the walk never lands on the
easy case.  The residue is one shape: **`C` is an atom occurring on the
LEFT of `G` too**, so `hsole` puts it into `Λ*_v` at every world above
and no anchor escapes.  `wip/tagleaf_probe6_out.txt` banks the run.
(Caveat: the census enumerates configurations MATCHING the predicate,
not configurations the recursion VISITS — see §3 for the reachability
characterisation, which is the open question.)

### 5. Open, restated

1. **Repair the demand, not the interface.**  Either restore
   cone-refutation at the grade-1 `⊃`-descent, or weaken what `circNotIn`
   asks of its premise row.  A third candidate, not yet built: the
   **axiom-pledged join** — `joinAtP` pledging `C` with `Ax^R C` as the
   single promise row, legal whenever the stable zones are empty
   (`hJ5`/`hJ7s` vacuous).  It is decidable per cell.
2. Root-only infallibility (unchanged).
3. Curation (unchanged), now including `tagleafprobe` in TOOLS.md.

## 2026-08-25d — RefAt MECHANISED: FRJV typed calculus, soundnessV PROVED, engines modular, ρ12⊢?ρ15 SETTLED — the matrix has no open cell

Same branch (`claude/frj-incompleteness-80-81-251e7f`).  Plan (review
PENDING, per the calculus-adoption gate): `docs/refat-plan.md`.  All six
deliverables landed sorry-free; `FRJ/AuditV.lean` guard-pins the stack
(gate negative-tested); `#slime` = 0 on both new families.

**The stack** (all new files; nothing existing edited except `FRJ.lean`
and `lakefile.toml`):

* `FRJ/RefAt.lean` — `RefAt` (cone-gated), decider+iff, the stratified
  `KeptChain` certificate, greedy `keptOf` with PROVED `keptOf_ok`, and
  `refAt_refutes` (AXIOM-FREE).  The stratification is load-bearing:
  the unstratified retention condition admits mutually-justifying kept
  pairs and was rejected at design time.
* `FRJ/CalculusV.lean` (+`CalculusVLemmas`) — `FRJVr`/`FRJVi`: the paper
  family with the three BARREN joins generalised (explicit kept zone +
  `KeptChain`; hC/hZ via `RefAt`).  A SEPARATE family, deliberately: the
  ¬Provable theorems are exhaustive case analyses over the paper family
  and survive verbatim.  `toVr`/`toVi` embed paper ⊆ repaired
  (`provableV_of_provable`).
* `FRJ/StepV.lean`, `FRJ/ExtractV.lean`, `FRJ/SoundV.lean` — the ↦
  relation/Lemma 3.4, extraction, and **`soundnessV : ProvableV G →
  ¬ PLL G`** `[propext, Quot.sound]`; the three changed join cases use
  the layered proof (base-(P2)/(P3) size induction unchanged; kept zone
  by chain induction with `refAt_refutes`).
* `FRJ/Search/Core.lean` — **the engine functor `Ops G`: the calculus is
  now an INPUT to the saturation loop.**  `paperOps` = the legacy engine
  (row-for-row differential on 8 goals: AGREE); `FRJ/Search/OpsV.lean` =
  the RefAt instance (kept zones via `keptOf`+`keptOf_ok`, no decision
  procedure runs for the chain).  Runner `lake exe frjvrun
  [diff|cells|cell i j]`.  A typed V-hit IS a derivation, so with
  `soundnessV` every hit is sound by construction — no alarm sweep
  needed.  `Fast`/`Profile` over the functor: follow-up (non-scope).
* `FRJ/BridgeV.lean` — `not_derivable_of_provableV`,
  `not_entails_of_provableV`.

**Witnesses and consequences** (kernel-checked, pins green):

* `wip/frjv_witness.lean` — hand-built `ProvableV G80`, `ProvableV G81`.
* `wip/frjv_consequences.lean` — `¬Deriv [ρ12] ρ9`, `¬Deriv [ρ13] ρ6`
  re-derived THROUGH the repaired calculus (third independent route).
* **`wip/frjv_witness_1215.lean` + `rho12_nle_rho15 : ¬ Deriv [rhoF 12]
  (rhoF 15)`** — the ONE open cell of the 462-cell matrix, settled
  NEGATIVE through the repaired calculus.  With the converse
  battery-settled, {ρ12, ρ15} is INCOMPARABLE; no Hasse edge moves.
  BANKING (an `RNDB` entry via `Engine.frj`-successor provenance +
  retiring `frontierOrder`) is a DATA-layer edit — Matthew's decision;
  nothing is banked yet.  NB the witness derivation never uses `Ax^I◯`:
  its bottom layer runs through the kept chain (`[barren] ν ⇒ ⊥` with ν
  adopted by the ◯-clause over ⊥), machine-verified deviation recorded
  in the file.

**Typed-engine spot checks** (`frjvrun cell`): 4/4 known-refutable
sample cells HIT, residue cell ρ20⊢?ρ12 no-hit (expected), ρ12⊢?ρ15 HIT
(now also settled by hand, above).

**Open / next:** FRJV completeness (untouched, OPEN); the 6-cell residue
(consequent ρ18 / antecedent ρ20) at uncapped arity; `Fast`/`Profile`
instances of the functor; the long-term single policy-parameterised
family (recorded in the plan's non-scope); Matthew: review
`docs/refat-plan.md`, decide banking of ρ12⊬ρ15 and placement of the
witness/consequence files.

## 2026-08-25c — FRJ◯ #80/#81 PROVED as incompleteness THEOREMS; CompletenessFRJ REFUTED; the RefAt repair validated

Branch `claude/frj-incompleteness-80-81-251e7f` (merges
`claude/frj-redevelopment-69005f` @ 393194c, so this branch IS the live
FRJ◯ line plus today's work).  Full report with proof states and
derivation trees: the session artifact "FRJ(◯) Witnesses 80 and 81".

**PROVED (kernel-checked, sorry-free, `[propext, Quot.sound]`, pinned):**

    FRJ80.frj_incompleteness_80 : ¬ PLL G80 ∧ ¬ Provable G80   (wip/frj80_noprov.lean)
    FRJ81.frj_incompleteness_81 : ¬ PLL G81 ∧ ¬ Provable G81   (wip/frj81_noprov.lean)
    FRJ80.not_CompletenessFRJ   : ¬ Certified.CompletenessFRJ

with G80 = ρ12 ⊃ ρ9, G81 = ρ13 ⊃ ρ6.  These are the first CALCULUS-level
incompleteness results (all prior evidence was cap-free saturation
closure, a statement about the search).  The FinCM → FRJ.Kripke
unification was NOT needed: the 5-world `sepM` frame was rebuilt
natively as a `Search.Tab` and `decide`-checked, and `¬ Provable` is a
last-rule case analysis whose semantic steps are discharged by the
already-proved `lemma39R` and `tag_cone`.  The same template converts
any Frontier79 candidate into a theorem (per-cell case analysis needed).

**The mechanism (one sentence):** join contexts cannot retain an
implication forced VACUOUSLY at the world being created (its antecedent
ι = ¬¬◯⊥ ⊃ ◯⊥ is refuted with the new world itself as witness) — `Cl`
and the Υ-restriction are both blind to it; this is the Ax^I◯ blindness
one level up, at internal worlds.  #80 additionally has NO derivable
irregular sequent with rhs ◯¬◯⊥ at all (◯∉ premise dies on a
tag/fallibility contradiction; Ax^I◯ dies since classForce [] ¬◯⊥ =
true).

**The repair (engine-validated, NOT yet mechanised):** one relaxation,
`RefAt(Υ, ctx)` = closure of Υ under { ⊥ } ∪ { A⊃B | A ∈ Cl(ctx), B ∈
RefAt } ∪ { ◯Z | Z ∈ RefAt, barren joins only } ∪ ∨/∧-clauses,
replacing the three "refuted at the new root" tests (⋈^∨ hC, ⋈^◯ hZ,
and the Θ^⊃/Υ retention, which becomes a bounded monotone fixpoint).
Per-clause soundness argument in the report; the typed mechanisation
(Calculus + Extract + Sound) is the designated next chunk, and needs
one new lemma class: "a join root refutes EVERY premise rhs" (today
implicit in the join cases).

**Validation** (`wip/frjx.lean` untyped engine mirror + `wip/frjx_run.lean`,
exe `frjxrun`; patch off = row-for-row identical to `FRJ.Search.saturate`
on 8 goals):

* both witnesses DERIVED: `[barren] ρ12 ⇒ G80`, `[barren] ρ13 ⇒ G81`,
  exactly along the predicted trees (#81 needs only the retention
  clause; #80 also the ◯-clause for σ ∈ RefAt);
* 462-cell sweep vs two-sided ground truth (`wip/frjx_sweep_out.txt`):
  **ALARMS 0** (no hit on any of the 158 ⊢ cells), **297/303 refutable
  cells found** (was 62%); 6 residual misses at the capped budget
  (consequent ρ18 / antecedent ρ20 family) = the next residue shape;
* **ρ12 ⊢? ρ15, the ONE open cell of the matrix, got a HIT** (7.9 s,
  `wip/frjx_cell1215_out.txt`) — ENGINE-CLAIMED ONLY, certifies
  nothing; the independent G4c stage-3 probe (`wip/rho1215_probe.lean`,
  emitcap 40, budget 10^5) returned `allStagesMissed` — no countermodel,
  no proof; the cell stays two-sidedly OPEN and the FRJX hit is an
  untrusted lead.  If it is right, the model lies outside the emitter's
  closure-frame class; if the patch leaks, this cell would be the first
  to show it.  Do NOT bank anything from this until a FinCM exists or
  the typed mechanisation lands.

**Next session:** (1) outcome of the ρ12/ρ15 probe → bank or escalate;
(2) typed mechanisation of RefAt; (3) the 6-cell residue at uncapped
arity (profile-style engine for FRJX); (4) Frontier79 → theorems via
the #80/#81 template; (5) Matthew decides placement of the two proof
files (currently wip/; they import only FRJ.Sound + Search.Pin +
Certified.Register).

## 2026-08-19 — CORRECTION: the sixteen refutations were not new

`tools/rn-bank-gen.sh` reads `wip/rnDict.lean`, the ROUND-1 dictionary
(15 representatives).  I never checked for a later one.  There is one:
`wip/rnDict2.lean`, round 2, **16 representatives** (the 15 plus
`q15 = q9 ⊃ q4`, the single class the four §40 witnesses collapse to,
`wip/rnSep.lean`), and it is FULLY RESOLVED — 58 sorried cells, every
one REFUTED, none open.  Each has a sorry-free kernel-checked witness in
`wip/rnDictRefute2.lean` of the form

    refute_<cell> : ∀ k : Fin 16, ¬ Interd (combination) (rep2 k)

which is universally quantified over ALL representatives.  My
certificates only eliminate the one to three candidates that round 1's
candidate list named, so they are strictly weaker, and all sixteen of my
cells are already REFUTED in round 2.

Live figure: **the closure fails at 58 cells against 16
representatives.**  Not 4, not 13.  The §2026-08-18 entry below is
corrected accordingly; its engineering results stand, its mathematical
novelty does not.

The rule that was broken is the standing one: search the repo record
before treating a finding as new.  The process fix is in the plan —
one live dictionary, a version stamp on the generator, and refutation
statements quantified over the representative set rather than over a
candidate shortlist.

## 2026-08-18 — FRJ◯ search: the stack built end to end, and 15+ RN(◯,{}) cells refuted

Built the design of `docs/frjo-search-design.md` (§9 now records the
measured results).  Matthew's steer set the order: RN bridge first,
`PLLFormula` primary and FRJ's `Form` derived, "much more depends on the
original design than on the FRJ◯ one".

**`FRJ/Bridge.lean` (new).**  `ofPLL`/`toPLL` mutually inverse
(`[propext]`), and the forgetful `Kripke.toConstraint` with

    force_toConstraint : K.toConstraint.force w φ ↔ K.force w (ofPLL φ)

**axiom-free**.  Hence `not_entails_of_countermodel`: an FRJ(◯) model
refutes the ORIGINAL `LaxND` judgment, not a private copy of it.  When
the two syntaxes are merged, these lemmas become a renaming.

**The engine.**  `wip/frj_sat.lean` is FROZEN as the reference
implementation and differential oracle; it was ported verbatim into
`FRJ/Search/Engine.lean`.  `FRJ/Search/Fast.lean` is the fast engine.
Three exact optimisations, no change of semantics:

1. (J1) is a conjunction over ORDERED PAIRS, so admissible families are
   exactly the CLIQUES of `compatI` — `cliquesLe` prunes at every
   extension instead of filtering `C(|IS|, ≤jmax)` subsets;
2. `j1j2Check` runs once per promise family, not once per consumer;
3. given-clause incrementality — a round only forms joins touching a
   sequent new since the previous round.

Measured: **6× on the four known-false cells, 10.3× on the hardest
(164 s → 15.9 s)**.  Differential against the frozen reference over
every cell it completed: **77 cells / 154 goals, ZERO disagreements**,
cell-verdict and per-goal.

**The pinning path.**  `FRJ/Search/Pin.lean`: `Tab` (frame as boolean
tables), `okB` decidable, `toKripke`, and `minimise` — greedy world
deletion, root self-protecting.  Extracted models have 13 worlds;
minimised, **5 to 8**, which is what makes kernel `decide` affordable.

**The result.**  `wip/rnBank.lean` (generated from `wip/rnDict.lean` by
`tools/rn-bank-gen.sh`) carries all 323 dictionary cells tagged
proved/refuted/open.  Sweeping it with `lake exe rnfrj --engine=fast`:

* must-not-refute (236 certified `Interd` cells): **0 ENGINE-BUGs**;
* must-refute (4 cells known FALSE): **4/4**;
* **16 `open` cells REFUTED** — new mathematics, not a regression test.

All sixteen are kernel-checked in `wip/rnFRJCerts.lean`, sorry-free,
each `[propext, Quot.sound]` — no `Classical.choice`, no
`native_decide` — with a degeneracy control (the same model must still
force `q1 = ⊤`) per certificate.

These cells were open because the exhaustive ≤4-world battery cannot
reach a 5–8-world countermodel.  FRJ(◯)'s model size is bounded by the
derivation, not by an enumeration bound: that is "more efficient than
brute force" discharged on a workload where brute force had stopped.

IMPORTANT, and easy to get wrong: an open cell of `wip/rnDict.lean`
carries a CANDIDATE LIST and is sorried at the FIRST open candidate, so
a refutation eliminates one candidate and closes the cell only when that
candidate was the last.  I recorded this wrongly first (as nineteen
closure failures) and corrected it the same session.

`--cand=K` was therefore added to `lake exe rnfrj` and `lake exe rnpin`:
it retargets a cell at representative `qK` instead of the one the table
assigns, so the survivors can be attacked in turn.  Control: `--cand=1`
reproduces all eleven `q1` hits.  Walking the eleven narrowed cells
against `q11` and `q13`:

| cell | q1 | q11 | q13 | outcome |
|---|---|---|---|---|
| `cOr_10_12`  | ✗ | ✗ | ✗ | closure FAILS |
| `cOr_11_12`  | ✗ | ✗ | ✗ | closure FAILS |
| `cImp_12_11` | ✗ | ✗ | ✗ | closure FAILS |
| `cBox_11`    | ✗ | ✗ | ✗ | closure FAILS |
| `cOr_8_10` `cOr_8_11` `cOr_10_14` `cOr_11_14` | ✗ | survives | ✗ | {q11} |
| `cAnd_11_13` `cOr_8_12` | ✗ | ✗ | survives | {q13} |
| `cOr_8_14` | ✗ | survives | survives | {q11, q13} |

Every survival is at a FIXPOINT, not at a budget, so each is a settled
narrowing.  Each exhausted cell is one kernel-checked conjunction
`<cell>_no_candidate : ¬ Interd lhs q1 ∧ ¬ Interd lhs q11 ∧ ¬ Interd lhs
q13`.  ITS SCOPE IS EXACTLY THE THREE CANDIDATES NAMED — the other
twelve representatives were eliminated by the ≤4-world battery that
produced the candidate list, recorded in `wip/rnDict.lean`, not
re-proved.

**RUNNING TOTAL: the closure fails at THIRTEEN cells** — the four
already known, five sorried at their last candidate, four exhausted by
the `--cand` walk.  Seven cells are narrowed but still open.

The frontier is clear.  24 of the 67 open cells stopped at budget; the
first escalation guess (raise `jmax` to 4) was wrong and measurably so —
they had stopped at rounds 6-8 of 10 with |RS| ≤ 37, |IS| ≤ 86 against
caps of 800, so `lamCap` was binding.  At `lamCap=16` all 24 reach a
genuine fixpoint with zero new refutations (729 s).  No verdict on this
bank now rests on a budget.

WHAT IS NOT SHOWN: the engine is sound, not known complete.  A fixpoint
means no FRJ(◯) derivation within the relevance restriction — evidence
about a cell, not a proof of it.  Statement (A) remains OPEN and nothing
here bears on it.

Design doc comments A/B/C answered in place: §4.3 is now one FORWARD
layer (the backward-search proposal is retracted, with reasons); §5
records `circ_iff_nn` — on infallible `Rm = ≤` models `◯A ↔ ¬¬A`, so
that oracle class is a control, not a discriminator, and the open
region is `id ⊊ Rm ⊊ ≤`; §7 reordered so the RN ladder came first.

## 2026-08-18 — FRJ◯ as a countermodel SEARCH engine: review + design

`docs/frjo-search-design.md` (new, shareable).  Task: use the sound
FRJ◯ calculus as a fast countermodel finder, independently of the OPEN
completeness question — a derivation IS a countermodel (`Mod(D)`,
proved), so search is untrusted-but-safe.

Measured diagnosis: the regular state space of the worst corpus goal is
~5·10^3 sequents (|Ĝ| ≤ 8, |Sf^R| ≤ 14), yet `roundStep` considers
~5·10^6 join candidates per round at base budget (~4·10^8 at raised),
recomputed every round; the 37-cell corpus takes 87 s.  Three cost
centres: subset enumeration of join families (`famsUpTo`), no
incrementality, `List Form` contexts.

Design: bitmask zones indexed once per goal; **demand-driven join
construction** (repair (J1)/(J2) from an rhs-index instead of
enumerating families — the same reasoning `metR_prime` performs);
given-clause forward layer for the irregular cell library; goal-directed
`partial def refute?` with dominance memo + budget (partial is FORCED —
the demand cycle is the §9 measure dichotomy; safety comes from
returning typed derivations, as in `PLLG4Term.proveM`).  Test
scaffolding: four oracles (◯-free completeness; §15's
`completeness_of_rmFull_of_circFreeL`, which newly decides 21/32 corpus
cells; differential vs `PLLSearch.verdict`; model round-trip through
`FRJ/Extract` + `decide`), the retired CERTAIN vocabulary, and cap
reporting incl. `seedsIC`'s unreported 4-atom cap.

Nothing built yet; Matthew's call on whether to proceed and in what
order (milestones §7 of the doc).

## 2026-08-17 (engine-gap chip) — `dn_circ_and` false negative located and closed

The `frjsat` miss on the ◯-free erasure `¬¬(p∧q) ⊃ (p∧q)` was in the
`⊃∉` zone enumeration (`stepNotIn`): only `Θmax` and `Θmax` purged of
SINGLE generators of the antecedent were tried, so the jointly-generated
`A = p∧q` never got the zone `{q, ¬¬(p∧q)}` (= `Λ*` of the root) that
the PROVED construction uses.  Fixed by enumerating the ⊆-maximal
admissible zones from the `Cl` grammar (`thetaCandidates`); `⊃∉` is now
monotone in the context, so the RS-subsumption's documented exception is
gone.  Corpus: `dn_circ_and` → `transfer:pass` at both bounds ((E) attack
8/8); every other line byte-identical.  Record: `docs/frj-w4.md` §14
second addendum (the earlier hand-trace there was not a legal
derivation — (J1) fails; the real route and the method note are in the
addendum).  Untrusted-layer lesson: "engine-CERTAIN" is relative to
enumeration completeness, not only faithfulness.

## 2026-08-17 (erasure-transfer session) — the (E) build opened

Matthew redirected to the erasure-transfer lemma.  Landed, all green,
pins in Audit: FRJ/Erase.lean — `erase`/`noCirc`/`erase_hcf`;
`force_erase` (semantic half, axiom-FREE); `completeness_of_transparent_of_lift`
(conditional wiring); `force_circ_transparent`,
`circPart_lamStar_nil_of_transparent` (transparency kills the pledge
supply), `completeness_of_transparent_of_circSupply`; `clo_lift` + zone
shape helpers.  Engine attack on (E): 7/7 informative pass (four
classically-valid erasures, nested ◯◯); `dn_circ_and` exposed an ENGINE
gap (fixpoint-miss on a provably-derivable ◯-free goal — chip filed).
Key insight recorded in docs §14 addendum: the transfer recurses on the
erased derivation tree + decoration size, bypassing the §9 measure
dichotomy that still blocks every semantic route (even transparently).
NEXT: barren subfamily FRJbr/FRJbi + embedding (new file, safe);
Minimal retarget (type ascriptions; touches the proved file — surfaced
to Matthew before doing it); then the lift itself.

## 2026-08-17 — FRJ◯ completeness campaign: retrospective at stop

Goal (Stop-hook, now cleared): unconditional completeness (A).
**Not reached; the approach was not converging.**  State at close:

- PROVED (sorry-free, pins `[propext, Quot.sound]`, guards in
  `FRJ/Audit.lean`): `completeness_of_supply : PledgeSupply K G →
  CircSupply K G → ¬K.valid G → Provable G`;
  `provable_root_countermodel` ((B) forward, unconditional);
  `completeness_of_discrete`; `completeness_via_closure` (◯-free case).
- REFUTED: minMod as structural recursion (§9 measure dichotomy:
  Υ-edges force phase priority, ◯-body edges force size priority; the
  resolving order is model-dependent).
- OPEN: (A); both supply kernels — as STATEMENTS: neither proved nor
  extensionally attacked.

Non-convergence mechanism: four interface-refinement cycles (anchor-
local Λ* → OWit origin transport → θ-riding → origin-circ ground),
each dissolving its blocking instance and regenerating the same
residue shape — pledge components refuting the goal while Clo-covering
◯-bodies — one level up.  Theorem yield per window: large (org +
conditional theorem) → medium ((γ),(β1) removed side conditions) →
zero (interfaces and design notes only).

Worked: refute-before-build (§9 killed the literal plan before an
opaque proof-build failure); the conditional decomposition (the gap is
two precisely stated kernels, not "completeness is hard"); the corpus
attack (14 corner families, 28 pass / 5 control / 0 unresolved — the
END statement stayed credible throughout); choice-free Type-valued
builders (clean pins).

Failed (method): (1) the supplies never got the standing extensional
attack — each refinement introduced a new quantified statement that
went to another analysis window instead of a model search; (2) no
stop-rule on isomorphic residues — the second identical residue shape
should have triggered a change of tack, not cycles 3–4; (3) a goal
hook unreachable in-window drove grinding past diminishing returns.

If resumed: attack `PledgeSupply`/`CircSupply` extensionally FIRST
(harness exists: `wip/frj_sat.lean`); check the TOCL 2020 completeness
organisation at source (the saturation-closure organisation is OURS,
flagged per provenance discipline); only then decide build vs
re-statement.

## 2026-08-17 (continuation 3) — θ-riding dissolves the §13 impossibility

Antecedent discharges ride θ (fat zones, no hJ2), their Υ-obligations
met by axIC syntactically; the certified row's remaining semantic
question is the origin-Λ*-circ ground at promise joins (hbody one
level up).  (β2) design: bottom-up row construction with a θ-obligation
accumulator.  OWit interface landed previously; docs §13 addendum.

## 2026-08-17 (continuation 2) — BUILD (β1) LANDED: graded visit

FRWit + free threading + fallible joins (metR_primeF/metR_orF,
unconditional at circ-carrying worlds); SatStmt t=2; supR takes free
wits; free-◯ routes through certified.  All green, choice-free.
PledgeSupply now exercised only on certified chains.  NEXT ((β2)): the
transported-cov refinement — metI_circ needs only the DEMANDING
world's Λ* through the row; anchor-Λ*-cov is over-specification and
contains the one provably-unsatisfiable pledge instance (◯p ∈ Λ*_w at
body-p anchors); with transported cov the pledged retention ranges
over b-forced circs only.  docs §13.

## 2026-08-17 (close of window) — graded-demand refinement recorded

tOK is consumed ONLY by ◯-feeding demands: AllMet can be graded
(certified grade for minRef-anchors of ◯-demands; free grade elsewhere,
where fallible joins discharge circ-carrying worlds UNCONDITIONALLY).
PledgeSupply narrows to tOK-graded circ-carrying anchors.  Build order
for (β): graded split + fallible builders (mechanical), then the
sharpened pledge question, then CircSupply member-wise.  docs §12
addendum.

## 2026-08-17 (continuation) — BUILD (γ) LANDED: hloc eliminated

metR_primeP/metR_orP (promise joins pledging the goal; PledgeFam
against Λ* discharges hJ5/hJ7s/restrictP/restrictC) + visit branching
per world.  MAIN THEOREM NOW: completeness_of_supply : PledgeSupply →
CircSupply → ¬valid G → Provable G — statement (A) for EVERY model,
no hloc, choice-free, audit-guarded.  completeness_of_discrete
re-derived.  Remaining: build (β) = member-wise discharge of the two
supplies.  docs §12.

## 2026-08-17 (close) — promise-port design pinned

(γ)-design fixed by two proved constraints: Λ*-circ retention is
FORCED (unforced bodies can never ride Clo, barren joins have no
θ-circ zone), and prime promise-pledges must equal the goal (Covers at
prime = refl only).  So (γ) = promise branches of metR_prime/metR_or
taking a PledgeSupply input (component family for F over cone(a),
tOK-shaped, hJ5/hJ7s-satisfying); hloc is then replaced by
PledgeSupply, and full (A) = member-wise discharge of CircSupply +
PledgeSupply.  docs §11 fourth addendum.

## 2026-08-17 (late night) — kernel discharge routes at four; killer probe green

Stuck-member analysis: forced `a ⊮ W` + corner-shaped consequent; NEW
∃-ats Ax^I◯ route (decidable; blocked only by Λ* ⊨_cl Z′); the
all-routes-blocked configuration self-destructs semantically
(conjecture: kernel dischargeable member-wise everywhere).  Killer
probe corner_taut_body PASSES (28/5/0, thirteen corner cells).  Route
to unconditional (A): seen-mechanism + member-wise discharge + promise
port (docs §11 third addendum).

## 2026-08-17 (night) — residue probes green; seen-mechanism designed

corner_residue / corner_residue_poisoned / corner_selfloop all PASS
(27/5/0).  Self-loop reading: classForce(◯Z⊃Z) is a tautology, so the
Ax^I◯ zone always carries the self-loop imp.  The seen-mechanism
(visit parameter of in-flight ◯-bodies, measure (ht, |sfR|−|seen|, t,
|C|)) is designed in docs §11 second addendum — it reduces CircSupply
to the Z ∈ seen self-referential instance, to be discharged member-wise.
Next builds: seen-parameter implementation; promise-mode port for hloc.

## 2026-08-17 (evening) — kernel weakened + discharged in two regimes

`minRef` rewire: the visit floats the irregular ◯-demand to ANY proper
Z-refuter; `CircSupply` fires only at [every proper extension forces
Z].  Discharges PROVED: maximal worlds (`circWit_of_maximal`, via the
polarity-split classical correspondence `force_classForce`, pins
[propext]) and Clo-groundable rows (`metI_circ_syn`).  NEW UNCONDITIONAL
instance: `completeness_of_discrete` (statement (A) over discrete
models, full modal goals).  Remaining to full (A): non-maximal corner
residue + promise-join port for hloc.  docs §11 addendum.

## 2026-08-17 (later) — saturation-closure gluing LANDED

FRJ/Saturate.lean: the full §10 organisation is in, sorry-free,
choice-free, audit-guarded.  `completeness_of_supply` proves W4
statement (A) modulo two named conditions: `hloc` (world-wise circ-free
Λ*) and `CircSupply` (a tagged grounding Z-row at sole-minZeta-candidate
worlds — THE open kernel).  The builder layer is complete
(metI_*/metR_*), `visit` is total on (ht, t, |C|), and the ◯-free case
re-derives through the closure (`completeness_via_closure`).  Next:
discharge/weaken CircSupply; port promise joins to lift hloc.  docs
§11.

## 2026-08-17 — corner attack survived; (B)-soundness half landed modally

The §9 configuration was attacked with poisoned-vacZone cells
(A := p∨(p⊃q)); both derive (one needed jmax=4 — width cap, recorded).
Seven corner cells green, no completeness counterexample.  NEW theorem
`provable_root_countermodel` (Provable G → root-infallible countermodel,
no ◯-freeness), pinned [propext, Quot.sound], audit-guarded.  FRJ◯
completeness (A) remains OPEN; saturation-closure decomposition recorded
at docs/frj-w4.md §10.  Corpus 24/5/0.

## 2026-08-16 late — completeness obstruction pinned; OPEN, route redesigned

The §8 pledged-visit build hit a second obstruction: the irregular ◯-case
demands a same-world regular premise in the sole-minZeta-candidate
configuration, creating the call cycle I(◯Z) → R(Z) → I(Y ⊇ ◯Z) that no
lexicographic measure founds (docs/frj-w4.md §9). Both corner shapes
probe-PASS on the engine (peirce_compound, circ_ante_circ_goal), so this
is a proof-recipe failure, not a calculus gap. FRJ◯ completeness is OPEN;
recommended next design is saturation-closure completeness (induct on the
engine's round order, axIC seeds break the cycle at the base). All round-2
material remains green; corpus 19/5/0.

**Last updated:** 2026-08-25 by Fable 5 — §2026-08-25d: RefAt mechanised (FRJV + soundnessV + modular engines), ρ12⊢?ρ15 settled negative — no open cell in the matrix; §2026-08-25c: witnesses #80/#81 PROVED as incompleteness theorems, CompletenessFRJ refuted, RefAt repair validated (branch claude/frj-incompleteness-80-81-251e7f); earlier: merge of claude/frj-redevelopment-69005f (through §2026-08-25)
**Repo state:** `main` @ 925bc10 — `lake build` clean, every `#guard_msgs` audit green; no live feature branch (`ui-confluence` merged 2026-08-06)
**Deployed:** n/a (library). Merged: `main` @ PR #5 (the summit theorems). **PR #6 OPEN** (commentary + comment sweep) — awaiting Matthew's personal prose review; do not merge it yourself.

**Start here:**
* **`docs/calculus-map.md`** — the summary of results: which of the seven proof
  systems each result belongs to, what is proved about it, and whose it is
  (ours vs Fairtlough–Mendler 1997). Read it before asserting provenance.
* **`LaxLogic/LJFOAudit.lean`** — since 2026-08-13 the seven LJF◯ axiom pins
  live here and are NOT built by `lake build LaxLogic.LJFO`. Run
  `lake build LaxLogic.LJFOAudit` before any commit that changes a proof (§12).
* **`docs/next-session.md`** — the live threads as of 2026-08-07, one section
  each, with the next action and who decides. Read it before starting work.

## 1. What this project is (3 sentences max)

A Lean 4 mechanisation of Fairtlough–Mendler Propositional Lax Logic (I&C 1997): natural deduction (`LaxND`), an intrinsically-typed term calculus (`Tm`) with kernel-checked strong normalisation, a cut-free G3 sequent calculus (`SC`), a **machine-checked refutation of the completeness of Iemhoff's G4iLL** (`PLLG4Gap.lean`), and the repaired calculus **G4iLL″** proven complete with cut, contraction and weakening all admissible: `G4c = SC = LaxND = Tm` (`PLLG4HComp.lean`, audits pinned). The owner is Matthew Fairtlough, co-creator of PLL; he reviews prose personally and merges PRs (or explicitly authorises you to). Current targets: **decidability** (F&M Thm 2.8) via a termination discipline for G4iLL″, then **uniform interpolation** (open again — our refutation voided the published proof).

## 2. Current state

- **What works** (all kernel-checked, `#guard_msgs`-audited):
  - The gap: `PLLG4Gap.lean` — separating sequent SC-derivable / G4-refuted (`[propext]` only), two-copy variant axiom-free ⟹ contraction inadmissible. `PLLG4Tower.lean` — Howe's original sequent G4-underivable; naive tower needs only 2 copies.
  - The calculus: `PLLG4H.lean` (G4h/G4c, three retention repairs, height-indexed) with `toSC`, `ofG4p`.
  - The ladder: hp exchange/weakening (`PLLG4H`), master inversion + `impR_inv` (`PLLG4HInv`), `andR_inv` (`PLLG4HCut`), rule lifters + identity + MP (`PLLG4HAdm`), `weak_Imp` + `impLImp_dup` (`PLLG4HStr`), **contraction cut-free** (`PLLG4HCtr.G4c.contract`), `exfalso_adm` + `cut_atom` + **`cut`** + **`selfAbsorb`** (`PLLG4HCut`), **`completeness`** + `equiv_sc/nd/tm` (`PLLG4HComp`).
  - Side artifacts: `KleeneBrouwer.lean` (constructive KB well-foundedness, ZERO axioms), `PLLRun.lean` (normalizer demos, `pll_g4c` tactic — the earlier `pll_g4` was retired 2026-07-17: it ran the incomplete naive calculus under `native_decide`), `docs/annotated/` (infoview-snapshot proof readings), `docs/surveys/` (4 research briefings), `docs/commentary.md` (the human story, PR #6).
- **What is in progress:**
  - PR #6 review (Matthew).  Termination design: route sketched in `docs/g4p-ladder.md` final section + the memory file — set contexts (licensed by admissible contraction) + subformula closure ⟹ finite search space ⟹ history/loop-check termination.
  - Note to Iemhoff: not yet drafted.
- **What is broken / known-bad (cosmetic only):**
  - `PLLDecide.lean` / `PLLTopTop.lean` carry stale "chunk" labels; `PLLTopTop.lean:1191` has an unused-variable lint. Both flagged in PR #6, deliberately untouched.
  - `PLLG4.lean`'s "Howe smoke test" is a historically mis-bracketed sequent (docstring now explains; kept as archaeology).
  - `G4p ≟ G4c` equivalence unproven and retired (only `ofG4p` needed).

## 3. Verification commands (run these FIRST, before changing anything)

```bash
cd /Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/g4ill   # the working worktree
lake build            # expect: "Build completed successfully."; known cosmetic warnings in PLLSequent/PLLTopTop
lake env lean LaxLogic/PLLG4HComp.lean   # expect: silence — the summit audits are inside
```

- The `#guard_msgs` blocks ARE the golden tests: they pin decider verdicts (`PLLG4Gap`, `PLLG4Tower`) and axiom sets (`[propext, Classical.choice, Quot.sound]` for the summit; `[propext]` for the refutation; **no axioms** for `KleeneBrouwer.wellFounded_kb`). A guard failing means your change is wrong.
- Single-file iteration: `lake env lean LaxLogic/<file>.lean` (build dependencies first if oleans are missing: `lake build LaxLogic.<Dep>`).
- Git flow: work on `worktree-g4ill` (this worktree; the repo root checkout sits on `FablePLL`), push, `gh pr create --repo fairflow/lax-logic-in-lean --base main`; **Matthew merges** unless he says "accept pr". Never commit without a green compile of every touched file.

## 4. Decisions and rationale (DO NOT RE-LITIGATE)

| Decision | Rationale | Rejected alternatives and why |
|---|---|---|
| `SC` (G3, membership-keeping) is ground truth; everything is measured against it | Proven equivalent to `LaxND`/`Tm` (`cutElimination`, `curry_howard`) | Trusting G4iLL: refuted, kernel-checked |
| Three **retention** repairs (laxL keeps box; both `◯→` rules keep full first-premise context) | Each forced by a machine-found countermodel (rev 3: `j=id, φ:=p, ψ:=p∧q, E:=q`); they are what make contraction cut-free and `selfAbsorb` structural | "Optimising" premises back to consuming form re-opens the gap |
| Height index (`G4h n Γ C`) + Perm-hypothesis rule style + additive rules | hp-transports (perm/weaken/invert) are measure-invisible for the (weight, height-sum) inductions; exchange is one line per rule | Multiplicative contexts: pushes contraction into every case. `Prop`-only: cut's transports break |
| "Contraction-free" claims use the weak/strong distinction: G4iLL″ is a **localization** theorem (all needed contraction lives in the ◯-rules), NOT a refutation of strong Howe | Matthew's correction, 2026-07-09 evening — the retention rules absorb contraction | Claiming Howe refuted: wrong, the strong (reductive) form is open and *supported* by our evidence |
| UI waits on **termination**, not completeness (we have completeness) | Pitts's method needs both; Iemhoff had termination without completeness — we hold the dual | Running Pitts now: repeats her error shape. Trusting literature that "PLL-UI is settled": refuted here — correct any agent that reports it |

Longer log: `docs/g4p-ladder.md` is the design history (this repo's DECISIONS.md-equivalent — document reality, don't rename).

## 5. Invariants — things that must remain true

- **No `sorry` is ever committed.** No axioms beyond `[propext, Classical.choice, Quot.sound]` in the G4h tower; `PLLG4Gap`'s refutation stays `[propext]`-only; `KleeneBrouwer` stays axiom-free.
- `lake build` green (including every `#guard_msgs`) before every commit; guards are frozen — a failing guard indicts the change.
- `PLLTerms/PLLTopTop/PLLSequent/PLLNDCore` are **frozen** (proven, load-bearing): comment edits at most, recompile after.
- New G4h lemmas declare their height discipline: height-preserving (`G4h n → G4h n`) or bumping (`→ G4c`) — never hide a bump behind `Exists.imp`.
- The three lax rules keep their retention shapes exactly (see §4 row 2).
- Machine-check any claim adjacent to the Iemhoff refutation before writing it in prose.

## 6. Pitfalls already hit (don't rediscover these)

- **Symptom:** type mismatch `C✝`/`Γ✝` vs your named variable in `have`-ascriptions inside `induction` cases (bit us TWICE: 8 errors, then 4) → **Cause:** `induction` generalises the target's indices; the outer names go stale → **Fix:** bind case-locals in `@`-patterns (`E₀`, `Γ₀`) and ascribe with those.
- **Symptom:** rule lifter/`Exists.imp` won't typecheck across a height bump → **Cause:** `Exists.imp` maps same-index only → **Fix:** `obtain ⟨n, h⟩ := d; exact ⟨n+1, .rule …⟩`.
- **Symptom:** `induction d` fails "index is not a variable" (e.g. goal formula `falsePLL`, `A.somehow`) → **Fix:** the eq-trick (`G4h n Γ G → G = ◯A → …`); conversely `cases d` handles non-variable indices and auto-dismisses impossible constructors.
- **Symptom:** `injection e with e₁ e₂` errors "too many identifiers" → **Cause:** outer constructors CLASH (e.g. `and` vs `ifThen`), injection closes the goal itself → **Fix:** outer-clash `cases e`; same-outer `injection e with …` then `cases` the clashing component.
- **Symptom:** `omega` can't see weight facts → **Fix:** `simp only [PLLFormula.weight] at hA` first.
- **Symptom:** doc-comment before `#guard_msgs` → parse error → **Fix:** plain `--` comment there.
- **Symptom:** Edit tool refuses a file you created via heredoc → **Fix:** Read it once first.
- **Symptom:** a failing script step didn't stop the git commit after it → **Cause:** separate command lines don't short-circuit like `&&` → **Fix:** guard commits with `if lake env lean <file>; then git commit …; fi`.
- **Symptom:** your `git add -A` commits a background agent's half-written files (shared worktree) → **Fix:** `git status` before staging when agents run; scope the add.

## 7. Next actions (each sized for ONE session; tracker = THIS list — no beads; mirror to `gh issue` if a queue is wanted)

1. [x] **Termination A** — done 2026-07-10 (`PLLG4Space.lean`, PR #7).
2. [x] **Termination B** — done 2026-07-10 (`PLLG4Set.lean`, PR #7): fully *cumulative* set calculus (design refinement: nothing erased, `impLBot` vanishes, `weaken_subset` replaces all structural plumbing).
3. [x] **Termination C** — done 2026-07-10 (`PLLG4Dec.lean`, PR #7): fuel-structural visited-set search; `search_complete` via minimal heights + the visited-invariant; `instance decidablePLL : Decidable (Nonempty (Tm Γ φ))` — **F&M Thm 2.8 decidability, mechanised**. Note: `#eval` guards use tiny sequents (the gap sequent's space is astronomically large — the instance is total but exponential; fuel is computed arithmetically, never the powerset).
4. [ ] *(Fable session)* **Uniform interpolation**: Pitts `∃p/∀p` over the terminating search; adequacy from `completeness`. (Session task #9.)
5. [ ] **Multiplicity-3 hunt**: decider sweep for a sequent needing 3 copies (strong-Howe dichotomy); record either outcome in `PLLG4Tower.lean`. — *Done when:* a pinned witness or a documented negative sweep.
6. [ ] **Draft `docs/note-to-iemhoff.md`** from `docs/commentary.md` + `docs/g4ill-gap-review.md`: the gap, the repair, the offer. Matthew edits and sends personally. — *Done when:* draft committed; NOT sent.
7. [ ] **`TACTICS.md` + `LaxLogic/Tactics/`** per the handoff convention's Lean extra: package the recurring moves (perm plumbing `push2/pushL/rot3`, cross-splits, hp-transport idioms) with worked examples. — *Done when:* file exists, one tactic family extracted and used somewhere.
8. [ ] *(Matthew)* Review & merge PR #6.
9. [ ] **Mathlib PR prep**: `KleeneBrouwer` (zero-axiom) as the first candidate; check mathlib conventions, draft the PR. — *Done when:* branch ready for Matthew's go.
10. [ ] *(Fable sessions)* Session tasks #7 (Pfenning–Davies judgmental PLL) and #8 (G4iK□/G4iKD□ audit via the counterexample methodology).

## 8. Out of scope / deferred (so the model doesn't wander)

- Do NOT re-open the `G4p` ladder (superseded; only `ofG4p` matters) or refactor frozen proof files for style.
- Do NOT "fix" `PLLDecide.lean`'s semantics — it decides **G4-original** (the incomplete calculus), which is exactly its job in the refutation; it does NOT decide PLL.
- Do NOT claim strong Howe refuted, or that PLL-UI is settled (either way), anywhere.
- Do NOT contact Iemhoff or anyone externally; drafts only, Matthew sends.
- Multimodal lax logic (`◯₁ ⊔ ◯₂`, joins of nuclei at the term level) is the *successor project*, not this repo's scope.
- The zombie background-task chips in the session UI are harmless orphans; ignore or stop them, don't investigate.

## 9. Update — 2026-07-12: uniform interpolation paused

- **Stopped** (Matthew, budget): mechanising uniform interpolation for PLL over `G4c` is paused — not a dead end, see below.
- **State:** the whole development compiles down to one unproved lemma, `cascade_low_pos_box` (`wip/absorb_base.lean`) — the sole `sorry` anywhere in the UI work, and it concerns ◯-involving goals specifically; the ◯-free fragment is already unconditional, giving uniform interpolation for plain IPC with no gap.
- **Search:** three rounds of semantic countermodel search this week (`wip/refute3.lean`, `wip/refute4.lean`; the full 34-pair finite-algebra test collection, ~454 configurations at the lemma's own threshold) found zero counterexamples; current `∃p`/`∀p` definitions need no revision on present evidence.
- **Write-up:** `docs/ui-attempts-table.md` (this session) — plain-English attempt-by-attempt table for readers outside the project; `docs/iemhoff-note.md` (drafted in parallel) — the human-readable note on G4iLL's incompleteness and the two flaws located in Iemhoff's own printed uniform-interpolation proof (`wip/g4ill_ui.lean`).
- **Toolchain:** bumped to `leanprover/lean4:v4.31.0`.
- **Late addendum, same day:** `uniform_interpolation_IPC` landed sorry-free (box-free crown, pinned audit `[propext, Classical.choice, Quot.sound]`) — proved by an Opus agent from a mapped brief; the two missing facts and the method are recorded in `docs/opus-handover.md`, the handover strategical for delegated proof agents.

## 10. Update — 2026-08-07: uniform interpolation SHELVED; the threads are in `docs/next-session.md`

**Where the record is.** Two documents govern, and both are newer than
everything above:

| document | what it is |
|---|---|
| **`docs/calculus-map.md`** | **the summary of results** — the seven proof systems (`LaxND`, `SC`, `G3iLL`, `G4iLL`, `G4h`/`G4c`, `DerivU`, `DerivUNoFall`), what each is, what is proved about it here, what depends on it, and the provenance summary (ours vs F&M 1997). It ends with a "which system is a given result really about?" table. Written because the calculi had been confused in conversation more than once. |
| **`docs/next-session.md`** | **the live threads**, 2026-08-07: shelved UI and the confluent idea; the testing layer (frontier sampler, catpart, what is missing); the case study; the `omega`/`⊥` issue and the Zulip question; the belief paper; the Q○.K thread; the new RN(◯,{}) mathematics; the standing constraints. |

**State, superseding §2.** `main` @ 925bc10, `lake build` green. Sorries:
five in `LaxLogic/` (all in the semantic-UI extension line —
`PLLSemUIChar.lean:322,327`, `PLLSemUILayered.lean:827`,
`PLLSemUIHenkin.lean:341,352`), one that matters in `wip/`
(`cascade_boxgoal_pos`, `wip/absorb_base.lean:2281`), two routine ones in
`wip/G4conf.lean`. `uniform_interpolation_IPC` is sorry-free;
`uniform_interpolation_PLL` still carries `sorryAx`.

**The UI campaign's verdict (PROGRESS §§57–68, rounds 1–9).** The *room-free*
route is REFUTED, kernel-checked at `Γ = []`: `BoxDesc`, `CompProd` and
`GoalRowAbsorb` each fall, and `¬BoxDesc` is re-derived twice more through
rounds 7's and 8's own upgrade theorems. The refuted cell is strictly
sub-room, so the room-carrying `cascade_boxgoal_pos` survives — the room is
the sole countermodel excluder for the third time. §65 then proved that the
surviving statement's live regime is **not decide-feasible** wherever a
γ-clause is present, so it cannot be screened in either direction: it has to
be built. That is why the campaign is shelved rather than continued.

**Status of §7's list.** Items 1–3 done (2026-07-10). Item 4 (uniform
interpolation) — shelved, as above. Item 6 (note to Iemhoff) — drafted as
`docs/iemhoff-note.md`, still not sent, still Matthew's to send. Items 5, 7,
9, 10 untouched. Item 8 (PR #6) still Matthew's.

**Two new invariants for §5.** (i) A *false statement* compiles the whole
stack and passes every axiom pin, because it is a `sorry` — check statements
against the repo's own refutations before believing a clean build. (ii) A
clean screen is a statement about the screen: screen the **degenerate end** of
every axis first (round 9's fault needed empty context × untied fuel ×
missing frame simultaneously, and no sweep had ever emptied a context).


---

## 2026-08-17 — FRJ◯ (forward refutation with ◯): campaign PAUSED, retrospective

New since §10, all on branch `claude/frj-redevelopment-69005f` (NOT merged;
worktree hello-8a60f1): a mechanisation of Fiorentini–Ferrari FRJ(G)
(TOCL 21(3) 2020) extended to PLL's ◯.  The ◯-FREE completeness is PROVED
there (`FRJ/Minimal.lean`: `frj_iff_not_IPL` — `Provable G ↔ ¬ IPL G` for
circ-free `G`, the paper's Thm 6.2(i)+3.1).  The ◯-extension's completeness
campaign was paused 2026-08-17: the approach was not converging.

- PROVED (`FRJ/Saturate.lean`, pins `[propext, Quot.sound]`, guards in
  `FRJ/Audit.lean`): `completeness_of_supply : PledgeSupply K G →
  CircSupply K G → ¬K.valid G → Provable G` (conditional statement (A));
  `provable_root_countermodel` ((B) forward, unconditional);
  `completeness_of_discrete` (discrete models — these collapse to a single
  classical world, ◯ transparent, so this is only the classical shadow);
  `completeness_via_closure` (the ◯-free case re-derived through the new
  organisation — a consistency check, no new territory).
- REFUTED: the paper's triple-induction structure extended to ◯
  (`minMod`-as-recursion; measure dichotomy, branch `docs/frj-w4.md` §9).
- OPEN: unconditional (A); BOTH supply kernels as statements — never
  extensionally attacked (first move if resumed).  Candidate cheap
  extension: an erasure-transfer lemma for ◯-inessential countermodels
  (`Rm = id`), reducing that class to the proved ◯-free completeness.

Method lessons (banked in memory + branch HANDOFF): a lemma-statement
introduced by interface refinement owes the standing extensional attack
BEFORE the next analysis window; two isomorphic residues = change tack;
an in-window-unreachable goal hook drives grinding.

Full trail: branch HANDOFF.md (ten dated §§), branch `docs/frj-w4.md`
§§8–13, engine `wip/frj_sat.lean` (corpus 28 pass / 5 control-ok /
0 unresolved).

*[2026-08-25 note: the branch described above is now MERGED into this file — its full dated record follows below (§13 onward through §2026-08-25).]*

## 11. Update — 2026-08-11: the LJF◯ campaign and the review round

The LJF◯ route to UI for PLL (branch `ljf-pll`) reached: E1/A1 proved
outright and pinned; E2/A2 sorry-free conditional on the single typed
obligation `CimpAnt`; route-(B) infrastructure (heights, universes, the
decider round-trip, the fuel-founded `interpF`) green. Layer 4 is
PAUSED pending Matthew's decisions after the review round:
`docs/ljfo-review-2026-08-11.md` (efficiency scorecard, the
three-blocker comparison, the `CimpAnt` frontier attack, three proposed
simplification rounds). The live thread is `docs/next-session.md`;
the campaign dossier is `docs/ljfo-plan.md`. A repo `CLAUDE.md` now
exists (created in the review round) with the testing-for-counterexamples
doctrine.

## 12. Update — 2026-08-13: simplification rounds 2 and 3 CLOSED; the audit is now batched

Branch `ljf-pll`. Rounds 2 and 3 of the LJF◯ simplification are complete and
pushed; **layer 4 (the full-UI attempt) is still PAUSED and is the next
thread**, unchanged in scope. Nothing in this section touches a statement:
`satE2`, `satA2`, `CimpAnt`, `eSound`, `aSound` and all seven axiom pins keep
their exact statements throughout, and **UI for PLL remains OPEN**.

### What changed in the source

* **`LaxLogic/LJFORows.lean`** is now the single home of every station map
  and every aggregate equation, sitting between the frozen core and the tail
  (round 2 reversed batch 1's dependency, so `LaxLogic.LJFO` imports it):
  `eConjRows` (∃p), `truStationRows` (shifted goals), `laxRows = laxPrefix ++
  circStationRows` (◯-goal), the nine equations, the `rowMem`/`rowMemR`
  membership combinators, and `Saturated`. Each map used to be spelled out
  verbatim at every statement about it — six times, four times and seven
  times respectively.
* **The seven `interpA_circ*_eq` lemmas and `interpCircShape` are gone**,
  replaced by one `interp_circ_laxRows`; `UEntry`'s seven ◯-goal arms are one
  shape-generic clause; `UStab`'s seven `.laxOf` arms share one
  `laxRows_of_eq` opening. Superseded proofs in
  `Archive/ljfo-simp-round2-superseded.lean`.
* **`LaxLogic/LJFOCore.lean` was unfrozen twice, narrowly**: to delete the
  dead `(simp_arith; done)` alternative from both decreasing farms, and to
  move its five axiom pins out (below). No definition, rule or statement in
  that file has changed.
* **`LaxLogic/LJFOAudit.lean` is NEW and is the one thing to remember.**

### The audit is no longer in the build path — READ THIS BEFORE COMMITTING

All seven `#print axioms` pins now live in `LaxLogic/LJFOAudit.lean`, which
nothing imports. Matthew's direction, 2026-08-13: **by design this development
uses no `sorry` outside `wip/` unless Matthew authorises one**, so the pins
are a periodic check rather than a per-edit one.

A second reason was offered and then MEASURED AWAY, recorded here so nobody
re-derives it: the round-3 trace profile showed `#print axioms LJFO.satE2` at
~223 s of the tail's ~1160 s build, which looked like a fifth of the build in
audit cost.  It is not.  After the move the tail takes 27:50 against 26:03
with the pins in place — no saving — and `lake build LaxLogic.LJFOAudit`
completes in **1.8 s**.  The kernel check of `satE2` happens when
`LJFO.olean` is written; `#print axioms` merely awaited that asynchronous
task.  It is proof cost, not audit cost.  The good news is the other side of
the same measurement: **the full audit costs 1.8 s**, so there is never a
reason to skip it.

    lake build LaxLogic.LJFOAudit      # run before any commit that changes a proof

`lake build LaxLogic.LJFO` no longer re-checks the axiom profile of anything.
A regression introducing `sorryAx` into a pinned result will NOT be caught by
the default build. `collectAxioms` remains the only sound oracle;
`native_decide` taints and is not used here.

### What round 3 established about compile time — and what not to try

Three findings, all in `docs/ljfo-plan.md` items 9, 17–22:

1. **Source duplication and elaboration cost are independent here.** Round 2
   removed 341 built lines and left elaboration flat (1126 → 1163 s); round
   3's tru-side map was line-neutral and ~3 min slower. Naming a map adds a
   delta-unfolding step to many defeq checks. These refactors buy a single
   point of truth — keep them for that, and stop predicting speedups.
2. **There is no hot spot.** At a 250 ms threshold, three tactic nodes in the
   whole tail exceed it. The 811 s of `simp` is thousands of individually
   cheap calls inside `decreasing_by`.
3. **Do not trim the decreasing farms.** `(simp_arith; done)` was dead and is
   removed, but with no hot spot, trimming can only shave a fraction. The
   lever is the *goals*: eighteen mutually recursive functions over a
   lexicographic measure containing `3 ^ wNeg G` on large terms. Fewer
   functions in the mutual, or a cheaper measure, would move the needle.
   **Recommendation on record: stop the farm work.**

Instrument note: `-Dprofiler=true` gives per-COMMAND aggregates (one number
for the whole mega-mutual); `-Dtrace.profiler=true` nests by tactic
invocation and is the one to reach for. With tracing on the `#guard_msgs`
pins fail and `lean` exits 1 — trace text is appended to the compared
message. Artifact, not a broken tree.

### New documents

* **`docs/ljfo-fidelity.md`** — the calculus-fidelity table: per clause of
  `interp`, the move, the LJF◯ rule it answers, whether soundness and
  minimality run on raw rules or a named toolkit lemma, and whether
  Pitts/Dyckhoff make the corresponding move. §4 is the four forced
  departures from paper practice; §5 the PROVED/conditional/OPEN ledger. The
  correspondence column is expository, not machine-checked, and says so.
* **`docs/calculus-map.md` now has an LJF◯ entry**, with a warning that
  belongs on a provenance page: the θ-chain results (`thetaStabilises`,
  `thetaNotStrict`, the GZ-candidate cell) are **`LaxND`** statements about
  the *cell*, not LJF◯ results, and would stand unchanged if LJF◯ were
  abandoned.

### Two corrections made while writing those documents

Both were assertions I had made and then checked against the source:

* **`dykAnt` is not unconditional.** It is `dykAntC cAnt …`, inside the
  section parameterised by `variable (cAnt : CimpAnt p)`. `DykAnt` is not
  open, but it is discharged *relative to* `CimpAnt`, which remains the
  single open obligation of the development.
* **`LaxLogic/LJF.lean` is not a Liang–Miller port.** Its header records that
  it is built from its own rules, importing nothing, so that "the *technique*
  is what is under test". The focusing discipline is LJF-style; no metatheory
  is borrowed.

### Branch and worktree state

`origin/ljf-pll` carries this work. Another session is pushing PCLL documents
to the same branch (`docs/pcll-picll-arc-report.md`,
`docs/pcll-1pv-ui-plan.md`); two rebases were needed and there was no file
overlap either time — check before assuming a conflict is real. The
`ljf-pll` local ref is checked out in the
`discovery-toolkit-output-countermodels-a6efda` worktree and has been kept
fast-forwarded; it carries an untracked `wip/pcll1pv_stage0.lean` belonging
to that other session.

### Next

**Layer 4, unchanged**: the two lemmas over `interpF` — fuel-soundness
(`eSoundF`/`aSoundF`) and cofinal fuel-minimality (`satE2F`/`satA2F`) — which
together make, cell by cell, (the fuel chain stabilises) ⟺ (the cell's
uniform interpolant exists). Plus the two named adjuncts: normaliser
soundness and substitution admissibility. `docs/next-session.md` has the
resume brief; `docs/ljfo-fidelity.md` §3.2/§3.3 says which row families
`interpF` will grow, and round 3's lesson says to name them from the start.

---

## 13. Update — 2026-08-16: FRJ over IPC PROVED; FRJ◯ restarted from scratch on `frj-lax`

**FRJ(G) over IPC is PROVED**, sorry-free, on branch `frj-ipc` (tag
`frj-classical-complete`): soundness (Thm 3.1, via Lemma 3.4, `wf`,
Lemma 3.9, Thm 3.10) and completeness (§6: Λ*, Lemma 6.5, `minMod` =
Lemma 6.4, Thm 6.2(i)), giving
`frj_iff_not_IPL : Provable G ↔ ¬ IPL G`. Transcribed from the arXiv
LaTeX source of arXiv:1804.06689, with every divergence recorded in
`docs/frj-fidelity.md`. Two divergences are real: Lemma 6.5's stated
set equality is literally false (both directions actually used are true
and are proved), and the regular `C₁ ∧ C₂` case cites (IH2) where it
must be (IH3).

**Choice.** The `Classical.choice` in the development was never in the
mathematics. Two sources: Mathlib's `Finset` union/erase/image are
choice-tainted AT THE DEFINITION LEVEL (`Finset.instUnion`,
`Finset.erase`, `Finset.image`, `Multiset.ndunion`), so any term
mentioning them carries choice however proved — only `Finset.filter` is
clean, and the `List` API is axiom-free at definition level (avoid
`List.dedup`/`List.erase`, both classical); and the `tauto` tactic.
Branch `frj-choicefree` (`734d49a`) converts `Basic`, `Calculus`,
`Step`, `Model` to `List` and verifies the result — several theorems
depend on NO axioms at all, the rest on `[propext]` or
`[propext, Quot.sound]`. It does **not** build: `Extract.lean` has 16
errors and `Sound`/`Complete`/`Minimal` are unconverted. It is a
reference, not a base.

**FRJ◯ restarted.** `FRJO/` is abandoned: `ExtractForces` is REFUTED
for `worldOK` v3 by three kernel-checked cells (`4730e30`), the root
cause being that its rule table was formalised from the in-repo
paraphrase `docs/frj-lifting.md` rather than from the paper source.
Matthew's instruction (2026-08-16): start afresh in a new branch and
directory, import nothing from `FRJO/`, use the FRJ calculus, and make
it effective and choice-free, following PLL's slime-free inductive-type
templates. Branch **`frj-lax`** (cut from `frj-ipc`), directory
**`FRJLax/`**. The full brief is `docs/frj-lax-handoff.md`: the two
hard constraints (Type-valued and slime-free per
`LaxLogic/PLLNDCore.lean`; choice-free per the findings above), the
W0–W6 staging with exit criteria, the six observed failure modes, and
three decisions explicitly reserved for Matthew — the syntax staging,
the saturation half of the v4 zone repair, and every modal rule
statement.

## 14. Update — 2026-08-16 20:49 BST: FRJ◯ W0 and W1 done; the source is not the version we thought

Branch **`claude/frj-redevelopment-69005f`**, fast-forwarded from
`frj-lax` (`cc6ed4b`), tip `fa7348a`.  Three commits: the plan, the
fidelity renumbering, W1.

### The finding: the arXiv LaTeX source is not the journal version

`docs/frj-lax-handoff.md`, `docs/frj-fidelity.md` and `FRJ/Basic.lean` all
describe `frj-corr.tex` as "the full journal version".  It is not; it is a
close variant.  Both were read at source this session (the arXiv LaTeX in
full for §2, §3, §3.1, §3.2, §6 **and Appendix A**; the published ACM TOCL
21(3) text for §2, §3, §3.2, §6).  Inside the in-scope material the
journal

* adds **Lemma 3.9** — `⊢ Σ;Θ → C` implies `|H| < |C|` for every `H ∈ Σ` —
  whose proof **uses restriction (RS1)**;
* states the key soundness lemma's part (ii) with hypothesis `σ_p ⊩ Σ`
  along a new relation `⇢` (irregular chain entering a join), where the
  arXiv has `σ_p ⊩ Σ ∩ Sf⁻(C)` along `↦`;
* swaps (P2)/(P3), renames (PS1)–(PS4) to (RS1)–(RS4), names (J3)/(J4),
  and moves the height bounds to Theorem 6.1.

The arXiv form of (ii) is the **stronger** statement and needs no (RS)
restriction, so the plan cites journal numbering but proves the arXiv
form, and the rule table carries no minimality or maximality side
conditions.  Full account: `docs/frj-lax-plan.md` §1.

### The numbering was wrong in the record

`docs/frj-fidelity.md` cited five results by numbers that exist in neither
published version.  Matthew's call: renumbered throughout, with a dated
table under its Scope section.  `Lemma 3.4 → 3.5`, `Lemma 3.9 → 3.10`,
`Theorem 3.10 → 3.12`, `Lemma 6.4 → 6.3`, `Lemma 6.5 → 6.7`,
`Theorem 6.2(i) → 5.13(i)`, and the section references to the journal's
(its §3.1 is *Restrictions*, §3.2 *Countermodels and Soundness*, §3.3
*Termination*).  Only citations changed; no mathematics.  **Still
uncorrected**: `FRJ/Basic.lean`'s header repeats the false provenance
claim.

### W0 — the plan

`docs/frj-lax-plan.md`: what was read, the arXiv/journal divergence, the
three numbering systems, **every numbered result to be reproduced** with
its stage, the module plan with the slime-free constructor shapes written
out, the choice-free budget, the two screening rounds, the paper's own
worked formulas as a corpus, and the open decisions.

### W1 — done, builds, pinned

Decision 1 settled by Matthew: **`◯` and constraint models from line
one**, with `FinCM` as the eventual extraction target.

* `FRJLax/Core.lean`, **zero imports**: `Form` with `circ`, `size`, `Bool`
  shape predicates, `rm`/`cap` and the membership-equality relation `≐`
  that will keep the rule table free of green slime, `Sf`/`Sf⁻`,
  `Sf^L`/`Sf^R` with `SfClosed` proved of the computed sets, the zones,
  and `Cl` with (Cl2)–(Cl6).
* `FRJLax/Model.lean`: rooted, antisymmetric, constructively finite
  Fairtlough–Mendler constraint models; six forcing clauses;
  monotonicity; (Cl1); validity and countermodels.

Two results worth naming.  `force_of_fallible` — a fallible world forces
every formula — is the coherence check that makes the `◯`-free fragment of
this model class validate exactly IPC, since `full_F` is stated for atoms
only.  `decForce` — forcing is decidable, `◯`-clause included, **with no
axioms at all** — is what will let `Λ*_α` be an ordinary `List.filter` at
W4.

`Classical.choice` is absent throughout.  25 `#guard_msgs`-guarded axiom
pins live in the modules themselves, twelve of them "does not depend on
any axioms".  No `Finset` anywhere.  `lake build FRJLax` takes under two
seconds from clean.

### Recorded and deliberately not acted on

Two W5 findings, in `docs/frjlax-fidelity.md` divergences 4 and 5 and in
`FRJLax/Core.lean` under "The third zone":

1. `Cl` is transcribed **verbatim, with no `◯` clause**.  One is available
   and (Cl1) would survive it (`force_circ_of_force` is proved and used
   nowhere), but `Cl` occurs in the side conditions of `⊃∈` and `⊃∉`, so
   extending it changes the *rules*.
2. `◯` fits neither of FRJ's two context zones and is **not** absorbed by
   `Cl` the way `∧` and `∨` are: `◯A` can be forced at `α` without `A`
   being forced there, exactly as `A ⊃ B` can be forced without `B`.  So
   W5 is not "add a `◯` right-introduction rule": it is
   `Ĝ = Ĝ_at ∪ Ĝ_imp ∪ Ĝ_◯` with a three-zone join and an analogue of the
   support condition (J2).  `gCirc`, `circPart` and `isCirc` are defined
   and unused against that.

### Next

W2: the rule table, `◯`-free rules only, every return-type index a
variable.  Then round A of the screen — the three cells that killed
`FRJO/` v3 (`[⊥] ⇒ p`, `[p ∧ q] ⇒ p`, `[p, p ⊃ q] ⇒ q`) must be
underivable, and the paper's own valid `G = (p ∧ H) ⊃ (q₁ ∨ q₂)` with
`H = p ⊃ q₁ ∨ q₂` must not be refutable although an irregular sequent
carrying it is derivable — before any soundness proof is scoped.

## §2026-08-17 — FRJ◯: soundness landed; W4 (completeness) opened

Branch `claude/frj-redevelopment-69005f`.  The faithful FRJ
mechanisation (`FRJ/`, TOCL 21(3) 2020 read at source) now carries the
full modal extension with SOUNDNESS PROVED: `soundness : Provable G →
¬ PLL G` on `[propext, Quot.sound]` — the promise join (families of
regular premises become declared `Rm`-successors), the fallible join
(`⋈^⊥`, refutes `¬◯⊥` and `◯p ⊃ p` inside the calculus), and the
pledge `Tag` with `tag_cone`.  Records: `docs/frj-promise-join.md`,
`docs/frj-fidelity.md` (provenance map; the JLC 2021 S4 paper is
UNOBTAINABLE — decision 2026-08-17, every modal device is OURS),
`paper/frj-modal/` §9–§10.

W4 = completeness with modal goals, design in `docs/frj-w4.md`.  Done
today: the missing irregular rule `◯∉` (`FRJi.circNotIn` — repairs a
genuine W3 completeness gap; witness cell `provable_circ_peirce` for
`(◯p ⊃ q) ⊃ q`); the `⊩*`/`Λ*` modal clause with Lemma 6.5
(`mem_clo_lamStar`) generalised to the full signature (`hcf` DROPPED);
`circPart_lamStar_nil_of_maximal`; Screen 4 (`FRJ/Modal.lean`)
settling the pledge-float corner by anchor choice.  Next: (T2) the
forward-saturation engine + certified corpus, then the pledged `minMod`
visit.  `lake build FRJ` green, 8570 jobs, pins pass.

## §2026-08-17 (later) — FRJ◯ W4 (T2): the saturation engine, and a defect it caught

`wip/frj_sat.lean` / `lean_exe frjsat`: bounded forward saturation for
FRJ◯, DERIVATION-CARRYING (rows pack their own `FRJr`/`FRJi` terms, so
rule-faithfulness bugs are type errors and a hit inhabits `Provable G`).
Corpus run (verdicts from pinned repo results): 10 PLL-underivable
formulas PASS, 4 PLL-derivable controls saturate underived, and ONE
GENUINE FLAG — `¬¬◯⊥` is NOT derivable in the current calculus (engine
fixpoint at 7 rows + the cycle argument): `◯∉`'s zone is capped by
`Cl` of its premise context, which is empty in the atom-free signature,
while the realising world forces `¬◯⊥` vacuously — a `t=0 → t=1`
equal-height edge the paper's measure forbids.  Repair sketched
(`docs/frj-w4.md` §7): the modal irregular axiom `Ax^I◯` (prime seeds,
sound by the final-world cone), compound-body lifts, and a
join-variant-dependent `Υ`-restriction (fallible joins must not consume
`◯`-right premises).  `nn_circ_bot` stays a standing flag until the
repair turns it green.

## §2026-08-17 (evening) — FRJ◯ W4: the `Ax^I◯` repair LANDED; corpus fully green

The §7 flag is repaired.  New axiom (`FRJi.axIC`):

    Ax^I◯ :  ⊢  [] ; vacZone(F) → ◯F,    F prime, ◯F ∈ Sf^R(G)

`vacZone G F` = the classical theory, restricted to `Ĝ`, of the
`F`-refuting BARE final world (`classForce` = Boolean evaluation with
`◯`-clause `classForce (◯A) = classForce A`), and the axiom MOUNTS that
world into the extraction (`preI := PreModel.leaf (vacZone G F)`), so
every consuming join — fallible included — finds the `◯F`-refutation
witness above its root via `RootAbove`.  Soundness cases proved via
`leaf_force_iff` (single-world forcing IS `classForce`); the sketched
join-variant `Υ`-restriction was WRONG and is withdrawn in §7 (the
variance worry applies only to world-less designs).  Semantic reading
(Matthew): `◯⊥` is an honorary atom — `u ⊩ ◯⊥ iff ∀v≥u ∃f∈F, v Rm f` —
and the maximal infallible worlds split bare/`◯⊥`-false vs
decorated/`◯⊥`-true; `Ax^I◯` supplies the bare half of the seed
enumeration, the fallible join the decorated half.  Recorded in
`docs/frj-w4.md` §7.

Witness cell `provable_nn_circ_bot` / `not_PLL_nn_circ_bot_by_calculus`
pinned `[propext, Quot.sound]` (`FRJ/Fallible.lean`).  Engine seeds
`seedsIC` wired into `frjsat`; corpus run 3: **11 pass / 4 control-ok /
0 flags** (`nn_circ_bot` pass at rounds=3; `circ_peirce` one round
faster; controls hold).  `lake build FRJ` + `frjsat` green, pins pass.
Next (docs §5): item 6, the pledged `minMod` visit = completeness
proper.

## §2026-08-17 (night) — FRJ◯ calculus round 2 LANDED; completeness build in progress

Goal: `minMod` for the full modal signature = FRJ◯ completeness.  Probe
cells first (testing mandate) found TWO more calculus gaps, both
repaired, soundness re-proved, corpus 17 pass / 5 control-ok / 0 flags
(commits a70007e, 4e454a2): the modal joins `⋈^◯`/`⋈^◯,p` (◯-goals
concluded directly from irregular premises with `Z ∈ Υ` — `◯∈` cannot
reach `◯(A⊃B)`-refutations whose antecedent witness sits strictly above
the root; cell `circ_circ_imp`), and `Ax^I◯` generalised to arbitrary
`F` over arbitrary classical valuations (`¬¬◯◯⊥`; cell
`nn_circ_circ_bot`).  Support devices: the `Covers` chain-certificate
order replacing equality in every pledge comparison (sound via
`covers_refutes`), and (J7) turned into a `restrictP` filter on the
promise contexts (side condition now `hJ7s`, stable zones only).
Lemma 6.5 (`mem_clo_lamStar`) and `lamStar_mono` now take `¬Fal` at the
single world that needs it; `minZeta` (the `◯`-analogue of `minEta`)
added.  REMAINING: the pledged visit `minModP` + `minMod`'s modal cases
+ statements (A)/(B) — full blueprint and the ONE open corner (pledged
⊃-float onto a modally-loaded anchor; conjectured unrealisable, engine
is the arbiter) recorded in `docs/frj-w4.md` §8.

## §2026-08-24 — profile engine, ρ-certificates, the RNDB database, and the Deriv/Interd hoist

Branch `claude/frj-redevelopment-69005f`, at `3c1b616`.  Four days'
campaign, summarised for the next reader; every claim below is pushed and
pin-guarded.

**Engine.**  `FRJ/Profile.lean` (43 thms, sorry-free, choice-free) proves
the Profile Lemma: join conclusions and side conditions factor through
the aggregates (Σ, Θ, M, Υ), J1-extendability through (Σ, M) alone, the
promise side through (E, A).  `FRJ/Search/Profile.lean` implements the
profile-indexed search — one witness family per profile, NO arity caps —
alongside `Fast` and the frozen oracle, both untouched.  Differential
tests (`lake exe frjdiff`, with a G4c ground-truth column): zero
defects over 460+ goals, 13–28× faster, three countermodels `Fast`
misses.  `FRJ.Search.Stats` now records `jmaxBinding`/`pmaxBinding`;
the old `fixpoint` verdict (wrong on 119/119 measured negatives) is
deleted; `closed-no-cap-bound` is reported only when every cap is
observed slack.  Engine ranking is REGIME-DEPENDENT: LJF◯ wins on small
closed sequents, the G4c battery+search on larger ones (300–700× on the
frjhard ladder) — `tools/Engines.lean` records both measurements;
`enginecmp` (deferred, MUST REVISIT) is what keeps that from decaying
into folklore again.

**Refutation capability, measured.**  Against G4c ground truth on the
462 ρ-order cells: FRJ(◯) profile constructs countermodels for 62% of
the known-refutable cells; the misses are CONSEQUENT-shaped (five
disjunction/implication-over-modal-compound shapes are never refuted,
0/56).  79+ cap-free closures against certified countermodels stand as
incompleteness CANDIDATES for FRJ(◯) — they become witnesses only via
the FinCM → FRJ.Kripke link, which does not exist; Matthew's instruction
is to UNIFY the two model definitions, not bridge them (recorded in
`docs/frj-profile-search.md`).

**Certificates.**  `lake exe rhobank` swept all 462 cells and banked
every refutation found: `Certified/RhoRefutations.lean`, 185
kernel-checked certificates, all `[propext, Quot.sound]`, stated with
`⊬` — 137 confirm known-refutable cells, **48 settle cells the two-sided
ground truth left unknown**, zero conflicts.

**Database (layer 3).**  `RNDB/` — schema (`Types.lean`: Claim with
MANDATORY scope on negatives / Evidence / Entry with the un-sorriable
`ok` field / Frontier) plus 1,776 entries in six modules
(`allEntries_hold` pinned): ρ 185 + round-1 236 (the `rndSet` harvest) +
round-2 82 + rnFRJCerts 24 (the corpus is 24 countermodels backing 135
theorems, not "135 certificates") + derived 321 (symm closure + q15
trans triangle — first evidence-DAG edges) + escapes 928 (the 58
universal escapes DECOMPOSE into directional nle entries; no Rel
extension was needed).  Statuses live in data, `open` claims get no
declaration, duplicates across sources are corroboration (any future
dedup must COUNT sources, not drop them).

**The hoist and admissibility.**  `Deriv` (verbatim from
publication/core) and `Interd` (new, same pattern) are hoisted to
`LaxLogic/{Deriv,Interd}.lean`; `PLLSemUIFrag` imports them.
Consequence, verified by TWO independent measurements (mine and the
lax-logic-in-lean-3f session running core-audit's own rule sets over
this tree): `RNDB.EscEntries`'s closure is 29 modules, zero wip/, zero
PLLSemUI*, zero sorry, zero NUL, zero trimmed — **928 entries (52% of
the database) are admissible to publication/core's boundary today**.
Two documentation-check failures (`FormattingUtils`, `PLLFormula`
lacking module docstrings) are BRANCH ARTEFACTS: publication/core's
versions carry the docstrings; do NOT add them here — let that branch's
versions win at merge.

**Open, in Matthew's hands.**  (1) The publication/core branch strategy
— reconciliation cost now measured twice; remaining hoist surface is
ladder8/rnEmbed (mechanical), ljfo_link (mechanism-only Rewrite import
to confirm), rho_order/rnSep/rnSepColl (declaration-level, rnSepColl
last).  (2) FinCM/Kripke unification.  (3) The `tools/`–`Tools/` case
collision (gate: `sh tools/check-twins.sh`, section 4).  (4) H5 forward
(`◯((q8∧q11)⊃q13) ⊃ (q14∨q15)`) still unsettled at budget 2×10⁶.

## §2026-08-24b — the order view settled: ρ-catalogue PLL Hasse diagram complete (scoped)

* **Notation (Matthew):** strict order is `<`/`>` (scoped `LT PLLFormula`
  instance in `RNDB`); `≺/≻` removed (order-theory texts reserve `≺` for
  covering).  Covers: `a ⋖[S] b` scoped, converse `a ⋗[S] b`; bare
  `⋖`/`⋗` (`RNDB.Covers`, interval empty over ALL formulas) stated,
  uninhabited.  Symbols: ⋖ U+22D6, ⋗ U+22D7.
* **The two frontier cells were already settled — by lookup.**  The
  2026-08-15 record (`wip/rho_order_out.txt`, DerivU matrix) separates
  both on the confluent battery; `rhoorder pin` re-emitted the pin lines.
  One 5-world frame (`RNDB.sepM`) settles both at world 0:
  `rho12_nle_rho9 : [ρ12] ⊬ ρ9` and `rho13_nle_rho6 : [ρ13] ⊬ ρ6`
  (via `¬DerivU → ¬Deriv`).  Consequences, all kernel-checked
  `[propext, Quot.sound]`: `not_covers_rho6_rho12 : ¬(ρ6 ⋖[ρScope] ρ12)`
  (ρ9 interposes) and `rho6_lt_rho13` (hand term `nd_6_13`).  Banked as
  entries `ord-0001`/`ord-0002` (`Engine.finCM`); `DB.allEntries` now
  **1778**.
* **Item 2, the catalogue-wide cover sweep: `lake exe rhocover`**
  (`Tools/Cover.lean`).  PLL status per cell (battery separation ⊬;
  G4c oracle + LJF◯ ladder ≤48 ⊢), then every strict pair classified
  COVER / BLOCKED / OPEN with frontier emission; control = the ρ6/ρ12
  kernel theorem, run refuses a summary without it.  Result
  (`wip/rhocover_out.txt`): 462 cells = 158 ⊢, 302 ⊬, 2 open (exactly
  the standing flags ρ12⊢?ρ15, ρ20⊢?ρ10); 158 strict pairs; **37 cover
  edges, 121 blocked, 0 open** — the scoped Hasse diagram is COMPLETE,
  and the 37 edges agree 1:1 with `docs/rho-order.md`'s table.  The two
  flags touch no existing edge (opposite directions battery-settled);
  each could only ADD a strict pair if resolved ⊢.  `frontierOrder` now
  carries exactly those two `le` claims.  Diagram:
  `docs/rho-hasse-pll.svg`.
* **Raised-budget FRJ(◯)/LJF◯ runs on the two ex-frontier cells** were
  launched before the lookup landed; results go to the FRJ
  incompleteness file when they finish (a cap-free FRJ closure on these
  now-known-refutable cells = two new incompleteness candidates).

## §2026-08-25 — Hasse pipeline tool; ρ20⊬ρ10 flag resolved by lookup; FRJ incompleteness witnesses #80/#81; missing-class predictions

* **`tools/rho-hasse.sh`** = sweep → `wip/rhocover_out.txt` →
  `docs/rho-hasse-pll.svg`, fully data-driven (labels/★ emitted by the
  exe; the drawer refuses failed-control or incomplete runs).  Run it
  whenever the order data changes.
* **`rhocover` now overlays the DATABASE** before classifying: banked
  kernel entries beat engine verdicts; a conflict aborts.  First run
  caught `ρ20 ⊬ ρ10` (entry rho-0167, FRJ 8-world, kernel-pinned) —
  the two-sided record's "genuine flag" `ρ20 ⊢? ρ10` was ALREADY
  REFUTED; restated as `RNDB.rho20_nle_rho10`.  The whole 462-cell PLL
  matrix now has ONE open cell: `ρ12 ⊢? ρ15` (= `frontierOrder`, one
  claim).
* **Raised-budget FRJ(◯) on the two ex-frontier cells
  (`wip/frontier2_run.txt`)**: CLOSED-CAP-FREE in ~100 ms each (Profile
  engine, NO arity caps) on cells whose refutability is kernel-pinned →
  the first two FULL FRJ(◯)-incompleteness witnesses (#80, #81):
  kernel-certified `ρ12 ⊬ ρ9` / `ρ13 ⊬ ρ6`, saturation-certified
  FRJ-unreachable.  LJF◯ burned its 45-min cap on each proof side, as
  expected on refutable cells.
* **Structure of the diagram** (analysis, on-paper from settled cells):
  graded, rank profile 1-2-2-3-5-5-3-1; interval [ρ4, ρ18] is a PERFECT
  CUBE 2³ on atoms {ρ6, ρ7, ρ14}; the RN(p) ladder under p:=◯⊥ is the
  left rail (ρ13★ = rn₉); the dual upper cube over ρ9 on {ρ12, ρ18,
  ρ20} is missing its joins.  The 22 are NOT a lattice: the failures
  predict MISSING CLASSES, two of them unconditional and mutually
  distinct — class(ρ9∨ρ19) and class(ρ18∨ρ20) (disjunction property
  forbids ⊤) — plus candidates ρ10∧ρ20, ρ10∧ρ21, ρ12∨ρ18,
  ρ18∨ρ20∨ρ12, and flag-conditional ρ7∨ρ13, ρ12∧ρ15.  NEXT PROBE:
  order these candidate formulas against the 22 (two-sided machinery);
  each lands as a known class or a certified 23rd/24th class.
* **Pin gap for the incomparability claim**: 73 no-path pairs; 72 fully
  settled both directions (exception {ρ12,ρ15}: one open half); but
  only 187/303 ⊬ cells are kernel-pinned in-repo — the other 116 are
  battery separations with machine-emitted `by decide` pin lines not
  yet compiled.  NEXT: compile them (Certified/RhoSeparations.lean) and
  bank the entries; then the no-edge ⇒ both-⊬ reading is kernel-complete.

## §2026-08-25b — (b)+(a) done: all ⊬ cells kernel-pinned; the catalogue is provably INCOMPLETE — at least 2 (likely 5+) missing classes located

* **(b)** `Certified/RhoSeparations.lean` + `RNDB/SepEntries.lean`
  (generated by `lake exe rhocover emit`): the 95 battery-⊬ cells the
  DB lacked, each kernel-pinned `[propext, Quot.sound]`; DB = 1873.
  Every ⊬ cell of the 462-matrix is now a kernel theorem.
* **(a)** `lake exe rhocover probe` (`wip/rhoprobe_out.txt`): the 12
  candidate joins/meets ordered against the 22 and each other, lattice
  laws first (`⋁S ⊢ k ⟺ ∀a∈S. a ⊢ k`; dually for meets), modest
  search residual, opens FLAGGED.  Verdicts:
  - **Confirmed identities among candidates**:
    ρ5∨ρ19 ≡ ρ6∨ρ19 ≡ ρ9∨ρ19 (=: X₁);
    ρ7∨ρ13 ≡ ρ9∨ρ13 ≡ **ρ12∧ρ15** (=: X₂ — a join equal to a meet);
    ρ10∧ρ20 < ρ18∨ρ20 strictly.
  - **Unconditionally NEW** (banked cells only): X₃ = class(ρ18∨ρ20)
    — fwd/bwd blocked at every k.  X₅ = class(ρ12∨ρ18∨ρ20) — new on
    banked cells + the disjunction property (its only open identity is
    with ⊤, excluded since all three disjuncts are strictly < ⊤,
    kernel-banked).
  - **NEW modulo one open cell each**: X₁ (unless ρ20 ⊢ ρ9∨ρ19, which
    would make X₁ ≡ ρ20); X₂ (unless ρ12 ⊢ ρ7∨ρ13 → X₂ ≡ ρ12);
    X₄ = class(ρ12∨ρ18) (tied to the standing flag ρ12 ⊢? ρ15).
  - X₁…X₅ are PAIRWISE DISTINCT by the candidate matrix regardless of
    the opens; the meets ρ10∧ρ20 ≤ ρ10∧ρ21 and X₂ ≤ ρ15∧ρ21 have open
    converses.
  - So RN(◯,{})'s catalogue has ≥ 24 classes (22 + X₃ + X₅), and
    24–27+ pending three cells.  X₃ sits exactly where the upper-cube
    model predicted a missing vertex (join of ρ18, ρ20 over ρ9).
* **New decision cells surfaced** (next probes, none dropped):
  `ρ20 ⊢? ρ9∨ρ19`, `ρ12 ⊢? ρ7∨ρ13`, `ρ10∧ρ21 ⊢? ρ10∧ρ20`,
  `ρ15∧ρ21 ⊢? ρ12∧ρ15`, plus the standing `ρ12 ⊢? ρ15`.
* NEXT: kernel-certify X₃/X₅ distinctness (hand or-elim terms + the
  banked cells — mechanical), append the new representatives to the
  catalogue (append-only rule), re-run `tools/rho-hasse.sh`.

## §2026-08-25c — probe round 2: 17 distinct new-class candidates; ◯-laws; R2 correction

* Round 2 (`wip/rhoprobe2_out.txt`, 36 candidates): 12 identities
  certified incl. ◯(a∨¬a) ≡ b, ◯¬¬a ≡ ¬¬a, ◯(¬¬a⊃a) ≡ ¬¬a⊃a (ρ5, ρ8
  ◯-FIXED; ◯ρ6 ≡ ◯ρ9); 22 NEW verdicts → **17 distinct new classes**
  (mutual-⊢ dedup; ρ8∨ρ20 fully settled, no open cells).  Catalogue
  heading 22 → ≈39.
* CORRECTION recorded in docs/rho-structure.md: poset-lub ≠ class-join;
  "ρ8 ≡ ρ16∨ρ19 / ρ11 ≡ ρ13∨ρ17 / ρ21 ≡ ρ12∨ρ20" were overclaims —
  now explicit OPEN cells (`ρ8 ⊢? ρ16∨ρ19` flagged by the probe;
  ρ11/ρ21 identities untested).  Certified instead: ρ10 ≡ ρ8∨ρ18,
  ρ15 ≡ ρ11∨ρ18, ρ18 ≡ any two-of-{ρ9,ρ16,ρ17} joins; [ρ4,ρ18] cube
  identities now class-level.
* Hasse rerun after the 95 pins: byte-identical (stability check ✓).
* NEXT: kernel-certify the unconditional new classes; extend the
  catalogue (append-only) once identities distilled; FRJ(◯) on custom
  sequents for the open identity cells; ρ21 ≡? ρ12∨ρ20 and
  ρ11 ≡? ρ13∨ρ17 to round 3 candidates.

## §2026-08-25d — first inhabitants of the cover notion, and its refutation for open formulas

* `RNDB/Order.lean`: `CoversVF` (interposers over the CLOSED fragment,
  the covering relation of RN(◯,{})).  PROVED, kernel-pinned:
  - `obot_decides` / `nbot_decides` — the theories of ◯⊥ and ¬◯⊥ are
    COMPLETE over closed formulas ([propext] only!): structural
    induction `decides_of_somehow` with the ◯-case a parameter.
  - `bot_coversVF_obot : ⊥ ⋖ ◯⊥` and `bot_coversVF_nbot : ⊥ ⋖ ¬◯⊥`
    in the closed fragment (strictness via banked rho-0014/rho-0016)
    — theorems finite testing cannot decide (Matthew's point, 2026-08-25).
  - `not_covers_bot_obot` — the ALL-formulas cover `⊥ ⋖ ◯⊥` is
    REFUTED: `◯⊥ ∧ p` interposes, both countermodels kernel `decide`.
* Explorer v18 rebuild delegated to an Opus agent (own worktree,
  running); brief includes operation table (? / ∉D), embedding ladder,
  formal dictionary-inclusion definition, families c_k/g_k/r_k/◯(g_k)/
  zigzag/Gmeet, ≈39-class data with distinctness caveats, and fresh
  rwscreen substantiation of the simplifier claim.

## §2026-08-25e — explorer v18 delivered; audit corrections (◯-laws NOT new; floor ∈ [14,25]; Catalogue "45 open" is wrong)

* **v18 delivered**: `docs/rn-catalogue.html` ("RN(◯,{}) catalogue",
  v18, successor of rn-explorer v17, which is untouched).  Artifact:
  https://claude.ai/code/artifact/63620d1b-1f7f-4476-8cd2-0c975bddae2b
  Built by an Opus agent; verified in-browser both themes/widths, zero
  console errors.  All rwscreen figures REPRODUCED EXACTLY (89% / 34%
  / 319→28 / 3996→25 / 40%; pins green).
* **CORRECTIONS (all also on the page)**:
  1. The probe's four "◯-laws" were already kernel-proved and in
     `rndSet` (rnDict cBox_4/6/9/10) — cross-validation, not
     discovery.  §2026-08-25b/c overclaimed; docs/rho-structure.md §4
     corrected (also: 37 candidates not 36; 15+1 identities not 12;
     ρ10∧ρ20 also fully settled).
  2. **The "floor of 15" has no standing**: its rationale is refuted
     by banked certificates (q8∧q10 ∉ D₁₅; refute_cOr_8_10).  New tool
     `wip/floor_probe.lean` (`lake exe floorprobe`): 25 = certified
     upper bound, max battery-separated subset = 14 ⇒ floor ∈ [14,25].
  3. `Rewrite/Catalogue.lean`'s header "45 remain genuinely open" is
     WRONG: all 45 are REFUTED CELLS with sorry-free refute_* theorems
     in round 2; the advertised open target list is empty.  (Header
     NOT yet edited — put before Matthew first, since that file's
     docstring is load-bearing for the dictionary campaign.)
  4. ◯(g_k): ONE infinite antichain (bg_incomparable/bg_pairwise
     uniform in indices, k ≥ 2), not many size-3 ones; the size-3
     look was v17's three-level rendering.  Gap: `◯(g k) ⊢? ◯(g 1)`
     uncovered; whether ◯(g 1) ≡ q13 joins is open.  The ◯-collapses
     have NO instance in the family (gap_not_rung/q9/chain).
  5. c_k ascending chain HOLDS unchanged (chainStrict.lean pins);
     c 1 ≡ ρ7 and c 2 ≡ ◯ρ6 are cBox_4/cBox_9 in disguise;
     c 3 = ◯q11 certified ∉D₁₅/∉D₁₆.

## §2026-08-25f — the sorry story ends: dictionary purged to fixpoint; D₁₅/D₁₆ decommissioned

* Matthew's directive: the ρ-catalogue **R** (open-ended, 22 now) is THE
  reference set; forget 15/16; operation tables write **∉R** (certified
  outside the known classes) or `?`, never ∉D; delete every sorried
  dictionary result and iterate to fixpoint (genuine-theory wip sorries
  may stay).  Recorded as standing memory.
* Purge executed: wip/rnDict.lean 87 sorried cells + the refuted closure
  layer (and_ok/or_ok/imp_ok/box_ok, andIdx15 tables, rnDict15) DELETED
  → exactly the 236 proved theorems remain; wip/rnDict2.lean 58 sorried
  + closure layer (rnDict16) DELETED → the 82 proved remain.  Zero
  sorry tokens in both.  Cascade rebuild: RNDB, Certified, Tools,
  Rewrite, rwscreen, rnDictGen, rhocover, wipshared + spot-checks all
  green ON THE FIRST PASS — the proved layer was self-contained;
  fixpoint reached with no external breakage.

## §2026-08-25g — ρ12⊬ρ15 banked; the 462-cell matrix is TOTAL; frontier EMPTY

* Peer branch merged twice (incompleteness theorems #80/#81 + FRJV
  repaired calculus with soundnessV PROVED; then the hoist 89ba5cc:
  witnesses → FRJ/WitnessV*.lean, consequences → Certified/RhoFRJV.lean,
  wip stub kept).  Matthew: promote + bank.
* `Engine.frjv` added to the provenance enum (verdict via soundnessV on
  a kernel-checked FRJV derivation; countermodel extracted by
  FRJ.V.modR).  `RNDB.rho12_nle_rho15` restated wip-free; entry
  `ord-0003` (11-world extracted model, computed); `orderEntries` = 3;
  DB = **1874**; `frontierOrder = []` — every cell of the 462-matrix
  settled (158 ⊢ engine-certified, 304 ⊬ kernel-pinned).
* Consequence for the cubes: `class(ρ12∨ρ18)` (X₄) is now
  UNCONDITIONALLY new (its last candidate identity needed ρ12 ≤ ρ15);
  all three new ρ9-cube vertices unconditional.  Remaining cube
  question: `ρ21 ≡? ρ12∨ρ20` (untested).
* CORRECTION: my peer message claimed RNDB.DB's closure was wip-free —
  false (DictEntries always imported wip/rnDict.lean); it is Order.lean
  whose closure is wip-free, preserved via Certified/RhoFRJV.

## §2026-08-26 — catalogue page v19 (R-centred); last 15-index data deleted; Catalogue header corrected

* **v19 published to the SAME Artifact URL** (label v19-R-tables); page =
  docs/rn-catalogue.html.  Grep-clean of ∉D/D₁₅/D₁₆/rnDict15/sorried;
  membership stated φ ∈ R ⟺ ∃k<22. Interd φ (ρk); the four R operation
  tables are the interactive centrepiece (independently re-counted,
  matches wip/rtable_out.txt exactly); FRJV chain + total matrix + DB
  1874 + empty frontier displayed; embedded Hasse copy drops the
  now-settled dashed (12,15) line (docs/rho-hasse-pll.svg untouched).
* **v19 audit findings acted on**: (1) wip/rnDict.lean's dead 15-indexed
  closure tables (andT/orT/impT/boxT + Fin-15 wrappers) DELETED — zero
  external references; (2) Rewrite/Catalogue.lean header corrected (the
  "45 remain genuinely open" claim was false — all 45 are refuted cells
  with sorry-free refute_* theorems; sorried statements now deleted);
  (3) the v18 floor-refutation argument replaced on-page by the R-native
  fact: closing the ten generators under the ∧/∨ tables reaches exactly
  17 ρ-classes and hits NO ∉R cell (four open join cells); bounds
  [14,25] unaffected.  (4) Synthesis: 8 of the 17 probe candidates are
  now certified ∉R (7 direct + ρ7∨ρ13 by transport through ρ12∧ρ15);
  8 of the 16 ∉R cells were never probe candidates; 9 candidates remain
  unsettled against R.  rho-structure §4 was already corrected on the
  branch (agent read a pre-merge copy).

## §2026-08-26b — ρ21 ≡? ρ12∨ρ20 hardened OPEN; covers: density of full PLL + the cube THEOREM

* (a) `ρ21 ⊢? ρ12∨ρ20` (rtable cell `or 12 20 = ?`): NOT closed.  New
  compiled probe `rhocover jcell 21 12 20 56`: NO battery separation
  exists (10534 frames), LJF◯ deep ladder capped at 50 min without a
  proof.  Same profile as the two former genuine flags, both of which
  fell to beyond-battery countermodels — first-rank FRJV target.  By R6
  the cell IS the identity ρ21 ≡? ρ12∨ρ20 (the ρ9-cube's 4th vertex).
* (b) Matthew's cover programme, assessed:
  - Full PLL: bare ⋖ is EMPTY — the order is DENSE: for a < b and p
    fresh, a ∨ (b∧p) interposes (strictness by substituting p:=⊤/⊥;
    c ⊢ b by orElim from a ⊢ b).  PROVABLE on paper; Lean needs the
    substitution-preserves-LaxND lemma.  Instance a=⊥,b=◯⊥ already
    kernel-checked (not_covers_bot_obot).
  - In the FRAGMENT (CoversVF): the cube conjecture is a THEOREM of
    distributive-lattice algebra for GENUINE covers: S ⊆ U ↦ n∨⋁S
    order-embeds 2^U whenever U is a finite set of covers of n (proof:
    distribute, the cover collapses [n,y] to two elements, distinct
    covers meet at n).  No conditions on n.  The scoped-⋖[K] version
    lacks the interval collapse — that is why it degenerated to testing.
  - First full instance PROVABLE from pinned lemmas: U(⊥) = {◯⊥, ¬◯⊥}
    exactly (consistency split + the completeness lemmas), cube = the
    bottom diamond ρ0,ρ2,ρ3,ρ4.
  - Mechanisation queue: (i) cube lemma at class level; (ii) U(⊥);
    (iii) full-PLL density (subst lemma).

## §2026-08-26c — the cube embedding is a THEOREM, and RN(◯,{}) is formally a bounded distributive lattice

Matthew's Theorem 2 (the covers programme) is mechanised, in its
conditional form (the cover set enters as a hypothesis — this is "prove 2
subject to the existence premise"):

- `LaxLogic/CubeEmbedding.lean` — abstract, over any `DistribLattice`
  with `⊥` (used only for `Finset.sup`), via Mathlib's `CovBy`:
  `cube_le_iff : (∀ y ∈ U, n ⋖ y) → S ⊆ U → T ⊆ U →
  (n ⊔ ⋁S ≤ n ⊔ ⋁T ↔ S ⊆ T)`, plus `cube_inj`.  Sorry-free, pinned
  `[propext, Classical.choice, Quot.sound]`.
- `LaxLogic/ClosedFragmentLattice.lean` — the application home:
  `DistribLattice`/`OrderBot`/`OrderTop`/`BoundedOrder` instances on
  `RNClass := Quotient closedSetoid` (the closed-fragment Lindenbaum
  quotient of `PLLLaxInfinite.lean`).  Every lattice law incl.
  distributivity is pointwise in the Kripke forcing clauses against the
  semantic `Le` — one-line proofs, no ND terms.  `⊥` and `⊤ = ⊥⊃⊥` are
  classes of the fragment itself: NOTHING had to be added.
  `rn_cube_le_iff`/`rn_cube_inj` instantiate the cube theorem at
  RN(◯,{}) verbatim.  Both modules imported by `LaxLogic.lean`.

THE OPEN PREMISE (no Lean declaration — a sorry asserts; recorded here
and on the page):

    For a class n of ◯-depth k, is there a set U(n) of GENUINE fragment
    covers of n with |U(n)| = f(k), f strictly monotone a.e.?

Known: f-data at ⊥ (depth 0): U(⊥) ⊇ {◯⊥, ¬◯⊥} is kernel-proved
(`bot_coversVF_obot/nbot`); exactness U(⊥) = that pair is argued
(consistency split + `obot_decides`/`nbot_decides`) but its mechanisation
is still queue item (ii).  NOTE the embedding needs only MEMBERSHIP, not
exactness: the two proved covers already force the bottom diamond
{⊥, ◯⊥, ¬◯⊥, ◯⊥∨¬◯⊥} = 2² — the first full instance — once the
`CoversVF` ⇄ quotient-`CovBy` bridge lemma is stated (VarFree vs
atomFree alignment; next mechanisation step, with (ii)).

Per-edge programme (the empirical content after the theorem): each
scoped cover a ⋖[R] b of the Hasse diagram upgrades to a genuine cover
only by a relative-completeness argument in the style of the ⊥ case —
proof, never testing.  Page updated to v23: genuine-covers status, the
DL statement, and the previously-undefined ◯-depth (boxDepth + DepthLe)
now in the Definitions tab.

Also this date (§ earlier): the FRJV/FRJX side-by-side record located
(`wip/frjx_sweep_out.txt`, 2026-08-25: ALARMS=0, 297/303, six misses all
with jmax/pmax binding); raised-budget re-run of the six in flight
(`wip/frjx_missrerun_out.txt`); `rhocover matrix` GT dump total at 462
(`wip/rho_matrix_out.txt`).

## §2026-08-26d — bridge lemma + bottom diamond PROVED; simplifier pegged to R

`RNDB/Diamond.lean` (new module, in the RNDB lib), all sorry-free,
pins `[propext, Classical.choice, Quot.sound]`:

- `varFree_iff_atomFree` — the two closedness spellings agree.
- `mkC_le_iff` / `mkC_lt_iff` — quotient ≤/< are `Deriv`/`Lt` on
  representatives (via `le_iff_nonempty`; definitional through
  `Quotient.lift₂`).
- `covBy_of_coversVF` — THE BRIDGE: a `CoversVF` cover on formulas is a
  Mathlib `⋖` cover on classes (interposer quantifiers match because
  every class has an atomFree representative).
- `bot_covBy_obotC`, `bot_covBy_nbotC` — the two ⊥-covers on classes;
  `obotC_ne_nbotC` from `RhoCerts.rho_2_nle_3` (ρ2/ρ3 are ◯⊥/¬◯⊥
  syntactically, `decide +kernel`).
- `bottom_diamond` / `bottom_diamond_inj` — {⊥, ◯⊥, ¬◯⊥, ◯⊥∨¬◯⊥} ≅ 2²,
  the FIRST FULL INSTANCE of the cube embedding, from cover MEMBERSHIP
  alone (exactness of U(⊥) not needed).
- `cube_bottomU_eq_rho4` — the diamond's top corner is ρ4 on the nose.

PREMISE RESTATED (Matthew's correction, 2026-08-26): the outer
quantifier is ∃f —

    ∃ f : ℕ → ℕ, f strictly monotone a.e., such that every class n of
    ◯-depth k has a genuine-cover set U(n) with |U(n)| = f(k)

("a.e." precisely to tolerate low-k oddities; the alternative — excluding
the first so-many k — was considered and rejected as less flexible).
Status OPEN; known data: |U(⊥)| ≥ 2 at depth 0 (now on classes, above);
exactness of U(⊥) remains queue item (ii).

SIMPLIFIER PEGGED TO R (standing rule, Matthew): the rule set is
R-indexed; when R grows, the new class's kernel-proved `Interd` cells
join the set; the set NEVER shrinks. The 795 engine-classed R-table
cells are the promotion queue (engine verdict → kernel `Interd` theorem
→ `RwRule`). Recorded in TOOLS.md §1 and on the page (Simplifier tab);
the "fifteen earliest representatives" framing is retired. Page → v24.

## §2026-08-26e — the simplifier pegged to R AND updated: 679 rules, banked

Matthew's directive executed end to end.  The route matters as much as
the result: the first design (LJF◯ fueled search re-run under kernel
`decide`, per-cell minimal-fuel metering) was WORKING but wrong-shaped —
Matthew asked why fuel was in the statement at all, and the answer was
in the repo: `rnDictGen`'s G4c certificate pattern (untrusted compiled
`G4cTm.findBounded`, budget 4·10⁵ nodes; found proof TERMS printed as
Lean source; the kernel only type-checks literals).  A record-search
failure on my part — the pattern built the original 236 rules.

- `tools/RCellsGen.lean` (`lake exe rcellsgen`): the R-increment
  generator, self-contained copy of the RNGen printer (rnDictGen
  exports a root `main`, so it cannot be imported by another exe).
- `wip/rcells.lean` GENERATED: 442 kernel-checked `Interd` cells over
  ρ13–ρ21 (of 445 classed: 2 SKIP — fwd ρ20∧ρ21, fwd ρ20∨ρ21, the
  G4-search-resistant implication shapes, hand-term candidates in the
  `rncCertPos` precedent — and 1 TRIV, ρ5∨ρ14 syntactically ρ17).
  Whole file kernel-checks in 27 s.
- `Rewrite/Catalogue.lean`: `fullSet := pllSet ++ rndSet ++ rcSet`,
  679 rules, pins UNCHANGED `[propext, Quot.sound]` (guards passed).
- `rwscreen` re-measured (wip/rwscreen_out2.txt): flat 330 cells 89%
  rewritten, crank −34%, distinct forms 319 → 27; NESTED corpus
  3,996 → **18** distinct forms (was 25), crank −40%.  All 679 rules
  crank-oriented.
- Page v26: simpset panels updated (counts, measurement, queue = the
  two skips); TOOLS.md §1 row updated.

The LJF-fuel byproducts are kept as cross-checks (`tools/RCFuel.lean`,
`wip/rcfuel_out.txt`, 255 cells fueled).  The certificate-passing
proof-side engine for LJF◯ (queued in docs/next-session.md) remains
worth building for LJF-specific work; for table promotion the G4c
route is the standing mechanism.

## §2026-08-26f — the two hand cells: the promotion queue is EMPTY

Matthew's interactive-proof exercise, done by anticipating the steps
rather than engine search.  Both skips are absorptions reducing to ONE
fact,  ρ20 ⊢ ρ21 :  [(b⊃ρ4)⊃ρ6] ⊢ (ρ9⊃ρ4)⊃b  (a = ◯⊥, b = ◯¬a).
Proof: from K : ρ9⊃ρ4, `fun hb => K (inl hb)` inhabits b⊃ρ4, so the
hypothesis yields ρ6 = ¬a ∨ ¬¬a; case ¬a → the unit; case ¬¬a → K at
inr gives ρ4 = a ∨ ¬a, where a = ◯⊥ binds over falsum to ◯¬a and ¬a is
absurd against ¬¬a.  The G4 searcher's failure was compound-identity
expansion (atomic init, no atoms in the fragment); ND's `iden` at every
formula is why hand terms win.  The term elaborated FIRST PASS.

- `wip/rcells_hand.lean`: `nd2021` (context-polymorphic, weakening
  free), `rc_and_20_21`, `rc_or_20_21`, pins **[propext]** (cleaner
  than the generated cells' [propext, Quot.sound]).
- `fullSet` = 681 rules; ALL 445 classed R-table cells now
  kernel-checked; rwscreen re-measured (wip/rwscreen_out3.txt, metrics
  unchanged — the absorptions complete the table, not the corpus).
- Page v27: queue EMPTY.

## §2026-08-26g — the four remaining sweep misses HAND-DERIVED in FRJV: the corpus carries NO incompleteness witness

Matthew's directive: pause the raised-budget FRJX computations (up to
2 h/cell) and construct the derivations by hand, anticipating the steps.
Done — all four, EACH COMPILING ON THE FIRST PASS, guided by the cells'
banked countermodels and probed zone vocabularies (sfR/gHat/Clo checked
computationally before each design; the `by decide` side conditions
were the safety net, never the designer):

- `FRJ/WitnessV1918.lean` — [ρ19]⊬ρ18.  Bottom half = WitnessV1215's
  tree at the alphabet a=◯⊥, ¬a, b=◯¬a; the promise `⋈^∨` over the
  ¬a-world gives the ρ4-refuting world 1; root `⋈^∨` with
  RefAt ρ9 = or(circ(ups ¬a), ups ¬¬a).
- `FRJ/WitnessV2018.lean` — [ρ20]⊬ρ18.  Same tree + the Υ-ENRICHMENT:
  orI(i_a, i_na) merges to a ρ4-row, impInI Λ={b} stabilises to a
  ρ11-row (st=[b]; its hJ5 discharged by Clo Γ2 ¬a) — putting ρ11 ∈ Υ
  lets ρ20 ride the promise join's restricted zone.
- `FRJ/WitnessV2013.lean` — [ρ20]⊬ρ13.  New device: the ¬a-world's
  KeptChain adopts ρ8 = ¬¬a⊃a as its SECOND link (ante ¬¬a
  RefAt-refuted through the imp-clause once ¬a is kept) — ρ8 then
  rides Clo everywhere; two nested impIn at the top.
- `FRJ/WitnessV2012.lean` — [ρ20]⊬ρ12.  As 2013, plus a barren `⋈^◯`
  root (RefAt ¬a by ups; kept ρ8, ρ20) for the ◯-target b, under the
  two impIn.

Consequences hoisted into `Certified/RhoFRJV.lean`
(`rho{19,20}_nle_rho{18,13,12}_viaV`, pins [propext, Quot.sound]).
With the two engine hits at jmax=4 (ρ12⊬ρ18, ρ13⊬ρ18, ~2 h each), ALL
SIX of the FRJX sweep's misses are now derived inside the repaired
calculus: the 462-cell corpus yields ZERO incompleteness witnesses for
FRJV — every miss was the join-arity cap.  (Paused computations killed;
the hand route was ~100× cheaper than the engine at jmax=4 and produced
kernel objects instead of logs.)

Lesson for METHOD.md's skill list: the witness idiom is
model-→-tree transcription: probe sfR/gHat/Clo first, one world per
join, promise joins where Rm matters, axIC for vacuous cones,
KeptChain/Υ-enrichment as the two levers when a hypothesis must reach
the root context.

## §2026-08-26e(ii) — FRJV completeness campaign opened: plan approved, native scaffolding ported, target reduced to two supply lemmas

Session (worktree `intelligent-sanderson`, branch
`claude/frj-incompleteness-80-81-251e7f`, synced to redevelopment tip
`6ab559f` then advanced).  Matthew reviewed `docs/refat-plan.md` in
session: plan RATIFIED, architecture ACCEPTED (with the fidelity-anchor
wording corrected — `FRJ/Calculus.lean` is FRJ(G) + the W4 devices, not
TOCL 2020 verbatim), divergences V1–V3 accepted, and FRJV COMPLETENESS
pulled INTO scope.  Campaign plan `docs/frjv-completeness-plan.md`
APPROVED: the target is the UNCONDITIONAL statement

    completenessV : ∀ {K : Kripke} {G : Form}, ¬ K.valid G → ProvableV G

with repair₂ (RefAt at the promise/fallible joins) only if screening
forces it.

Landed, all sorry-free, pins `[propext, Quot.sound]` in `FRJ/AuditV.lean`
(negative-tested):

* `FRJ/CompleteV.lean` (`3ceec1c`) — transfer baseline:
  `completenessV_of_{endpoints,coneGrounded,discrete,supply}`,
  `completenessV_via_closure`, free via `provableV_of_provable`.
* `FRJ/SaturateV.lean` (`7560a98`) — the NATIVE port of the full
  completeness scaffolding to `FRJVr`/`FRJVi` (1,590 lines; the
  mechanical retarget collapsed to three real edits: the soundness half
  over `V.modR_countermodel`, and the two barren-join builder bodies
  via `restrict_keptChain` + `joinCtx*_eq_base` — the paper case is the
  kept-zone special case, as designed).  `V.visit`/`visitMax`/`visitG`,
  `V.completeness_of_endpoints` etc. all native now.

THE REDUCTION: `V.completeness_of_supply` is proved, so the
unconditional target is exactly two `Type`-valued construction lemmas —

    Lemma A:  ∀ K G, V.PledgeSupply K G     (pledge families at
              circ-carrying worlds; the PAPER analogue is FALSE by
              #80/#81, so the kept zone must carry the difference)
    Lemma B:  ∀ K G, V.CircSupply K G      (the §9 stuck corner; the
              frj-w4 §11 self-destruction conjecture, 28 probes pass)

Screening S0 (gating, RUNNING): the six sweep-missed refutable cells.
Settled so far: (ρ12,ρ18) HIT and (ρ13,ρ18) HIT at raised budget
(the redevelopment worktree's own re-run, ~2 h/cell) — budget misses as
the frame analysis predicted (both refuted on sepM).  Outstanding: the
four two-modal-edge cells (ρ19,ρ18), (ρ20,ρ18), (ρ20,ρ12), (ρ20,ρ13),
running in both worktrees at two budget points.  A cap-free miss on any
would falsify Lemma A or B for that configuration and trigger repair₂.
S1 (corner probes vs V) discharged by inclusion: paper ⊆ repaired.

Late addendum (same date, evening): the statement screen KILLED the
supply route before any proof build — `∀ K G, V.PledgeSupply K G` is
FALSE (`FRJ.V.not_pledgeFam_of_circ_mem`, kernel, `◯F ∈ Λ*_a` defect
site; realised on sepM/G80/F=⊥ in `wip/frjv_pledge_refute.lean`).  Two
probes then re-founded the route: `wip/frjv_corner_probe.lean` (every
residue-frame CircSupply demand is Z=⊥ with axIC available) and
`wip/frjv_demand_trace.lean` (a V-routed visit simulator: frame 9900 +
(20,13) trace CLEAN; the one residual demand — `I(◯⊥)@1` on sepM,
axIC blocked by classically-false δ — is served by the kernel witness
via an axIC row INSIDE a join, showing the paper visit's Λ*-coverage
invariants over-demand).  Revised construction target: weakened wit
invariants (witness pattern: axIC rows in joins, classically-true stab
discipline, tag-blind impNotIn floats); the pledge machinery is
expected to drop out entirely.  Full record:
`docs/frjv-completeness-plan.md` (route revision + demand-trace §§).
S0 unchanged: 2/6 HIT, four hard cells still running in both worktrees.
## §2026-08-26h — STEP 0 CLOSED AS FOUND: ◯-free completeness was already proved

Matthew's instruction "check we didn't already prove completeness for
FRJ(G)" hit gold before any new proof was scoped: `FRJ/Minimal.lean`
mechanises Fiorentini–Ferrari THEOREM 6.2(i) —

    completenessData : ◯-free G → K infallible → ¬ K.valid G →
                       Derivation G          (data: model ⟶ derivation)
    completeness     : … → Provable G
    frj_iff_countermodel : the constructive biconditional

pins [propext, Quot.sound] (FRJ/Audit.lean, guarded).  The construction
IS the campaign's planned recursion: `minMod` recurses over (phase,
goal) at each world, `MinModStmt` carries the two invariants (`sub`,
`cov`) the campaign predicted as its sub-lemmas, and the `.circ` match
arm is the explicitly marked ◯-boundary ("out of scope until the modal
rules arrive").

NEW: `FRJ/CompleteV0.lean` — `completenessV_circFree`, the one missing
composition (Theorem 6.2(i) ∘ `provableV_of_provable`): ◯-free
completeness holds for the REPAIRED calculus too, [propext, Quot.sound].

CONSEQUENCES for the campaign: the method is VALIDATED on the control
(it not only works — it is already written); the full FRJV completeness
task is now precisely "extend `minMod` past its `.circ` case", i.e. the
◯-delta alone: promise joins and join arity.  The infallibility
hypothesis is the first ◯-lesson: fallible countermodels carry no data
the calculus can consume (`¬◯⊥` validated by every infallible model),
so the ◯-extension must both handle ◯-goals in `minMod` AND admit
fallible worlds in the source models — the two halves of the delta.

## §2026-08-26i — the ◯-delta ROUND 1: `minModV` extends the template past `.circ`, first-pass green

Matthew's directives, both mid-turn: (1) extend `minMod` past `.circ` by
USING THE EXISTING PROOF AS A FIRM TEMPLATE (same witnesses, recursion,
measure; new cases only — never a fresh proof strategy; lesson added to
`.claude/skills/calculus-adoption/SKILL.md` as the "Extending an adopted
calculus" section and banked in memory); (2) the tweak recorded in the
calculus-adoption skill.

**Landed (`wip/minmodv.lean`, compiles first pass, pins
`[propext, Quot.sound]`, `#guard_msgs`-guarded):**

- `IrrWitV`/`RegWitV`/`MinModStmtV` — the template's witness records,
  V-valued; `RegWitV` carries the tag and the `tOK` obligation
  (`t = barren ∨ ∃ W, t = chain W ∧ Covers ctx W C`) that
  `circIn`/`circNotIn` consume, threaded through every case by
  `tOK_lift` (the `Covers` clauses).
- `regPrimeV_join`/`regPrimeV_ax`/`regOrV_join` — the three regular
  cases on the V-formers.  The paper's `Θ^⊃/Υ` second zone is recreated
  as `restrict (thPool th) Υ` with certificate `keptChain_restrict`
  (via `keptChain_of_ups`); the `hcf`-discharges are replaced by
  `hloc : ∀ b, circPart (Λ*_b) = []`.
- `minModV` — the full recursion, same measure `(ht, t, |C|)`.  NEW
  cases: regular `◯Z` needs NO float at all (`Rm` reflexive gives
  `a ⊮ ◯Z → a ⊮ Z`; recurse on `Z`, close with `circIn`); irregular
  `◯Z` floats to any proper extension refuting `Z` (height drops,
  `circNotIn` with `Λ*`-transport), and when NONE exists — every
  `u > a` forces `Z` — the named supply `CircSupplyV` fires.  That
  corner is the §9 wall of `docs/frj-w4.md` (no lexicographic measure
  orders `I(◯Z)@a → R(Z)@a`); it is a hypothesis consumed at exactly
  that branch and nowhere else.
- `completenessV_of_supply : hloc → Infallible → CircSupplyV →
  ¬valid G → ProvableV G` — round-1 completeness with `G` MODAL on both
  sides.

**Smoke test (`wip/minmodv_test.lean`)**: the Peirce cell
`(◯p ⊃ q) ⊃ q` on `Kripke.point` drives every new branch end to end
(imp case, join with MODAL `Υ`-member `◯p`, irregular `◯`-demand, supply
discharged by the generalised `Ax^I◯` at the empty valuation); pin
guarded, and the guard was WATCHED FAILING on an intermediate sorried
build before the fix (gate discipline).

**Round 2 (the remaining delta, in order of expected yield):**
1. discharge `CircSupplyV` — the four W4 §11 routes (maximal-world
   `Ax^I◯`, chosen-valuation `Ax^I◯`, `Clo`-grounding, member-wise
   analysis), PLUS the new V-fact: the kept chains make the stuck-member
   retention (`(◯Z⊃W) ∈ Λ*` inside the supply row) a decidable `RefAt`
   question rather than a circular `Υ`-demand;
2. lift `hloc` — the promise-join port (`joinAtP`/`joinOrP`/`joinCircP`
   branches at circ-carrying worlds; family = the `Rm`-cone, the §8
   pledge-existence question enters as `PledgeSupplyV`);
3. weaken `hinf` to root-infallibility (per-wit `wfal`, fallible joins
   for the free-graded demands).

## §2026-08-26j — ROUND 2: `CircSupplyV` DISCHARGED (cone-grounded frames); FRJV completeness over endpoint-seeing models unconditional

The supply of round 1 is gone as a hypothesis wherever the frame allows
it, all in `wip/minmodv.lean`, all first-pass, pins
`[propext, Quot.sound]` guarded:

- `IrrWit.toV` — the paper wit embeds (`toVi`), so every FRJ-side
  discharge route serves FRJV.
- `circSupplyV_of_coneGrounded : K.ConeGrounded → CircSupplyV K G` —
  the corner is cone-trivial (`coneTrivial_of_corner`,
  hypothesis-free), cone-groundedness makes it `≤`-maximal, and
  `circWit_of_maximal` (generalised `Ax^I◯` over the world's classical
  theory) closes it.  Covers every `Rm = ≤` model and every discrete
  model.
- `completenessV_of_coneGrounded : hloc → Infallible → ConeGrounded →
  ¬valid G → ProvableV G` — round 1 with NO supply.
- `completenessV_of_endpoints : K.Endpoints → ¬valid G → ProvableV G`
  — UNCONDITIONAL (no `hloc`, no infallibility, no supply): the peer
  campaign's two-tier recursion (`completeness_of_endpoints`,
  `FRJ/Saturate.lean`) composed with the embedding.  The #80/#81
  incompleteness witnesses live on non-endpoint frames — which is
  exactly where FRJV must eventually exceed FRJ.
- `circWitV_of_ats` — the chosen-valuation route (frj-w4 §11 route 3)
  as maximality-free machinery: decidable per world, blocked exactly on
  the poisoned residue `Λ*_a ⊨_cl Z`.
- Smoke test extended: `provableV_circ_peirce_discharged` re-derives
  the Peirce cell with the DERIVED supply (point is discrete →
  cone-grounded); the hand-built supply stays as documentation.

**Peer refutation absorbed (Matthew, mid-turn):** `∀ K G, V.PledgeSupply
K G` is FALSE (`not_pledgeFam_of_circ_mem`; `PledgeFam` uninhabited
whenever `◯F ∈ Λ*_a`, realised at `F = ⊥` on sepM), and kept members
are IMPLICATIONS, full stop.  Consequences recorded in the file header
of the round-2 section: (i) `CircSupplyV` is NOT touched — its corner
is provably circ-free, so `◯F ∈ Λ*_a` cannot arise there; (ii) round
2's `hloc`-lift must NOT be organised through any supply-form
hypothesis on the promise side — instance-wise promise families (the
hand-witness pattern) or a semantic argument, not a `PledgeSupplyV`.

**The residue** (open, both calculi): the corner at cone-trivial
NON-maximal worlds, where a poisoned `Λ*`-implication defeats every
chosen valuation.  The V-lever is the kept chain on the `circNotIn`
premise row — for poisoned IMPLICATIONS only.

## §2026-08-26k — the RESIDUE attacked: realised, route 3 refuted by certificate, and SERVED by Υ-enrichment

`wip/minmodv_residue.lean` (first-pass green except one `Decidable`
unfold), the instance

    KR:  a < b,  V(a) = ∅,  V(b) = {p, w},  Rm = identity, infallible
    GR = (A ⊃ w) ⊃ ◯w,     A := p ∨ (p ⊃ q)   (the poisoned antecedent)

- `residue_corner`: the corner FIRES at `a` for body `w`, `cone(a) =
  {a}`, `a` NOT `≤`-maximal — the exact configuration round 2's
  frame-condition discharge cannot reach.
- `route3_blocked` (pins `[propext]`): `A` is a classForce-TAUTOLOGY,
  so NO valuation satisfies `Λ*_a = {A⊃w}` and refutes `w` — the first
  kernel-checked witness that the chosen-valuation route (frj-w4 §11
  route 3) is insufficient.
- `residueWit`: the demanded `IrrWitV` EXISTS anyway.  Tree: `Ax^I p`;
  `Ax^R q` (whose context grounds `p` and, through the consequent `w`,
  the poisoned `A⊃w`); `⊃∉` gives `· ; {A⊃w} → p⊃q`; `orI` merges to
  `· ; {A⊃w} → A` — **Υ-enrichment**: the poisoned antecedent becomes a
  premise right formula; the `⋈^At` over that row keeps `A⊃w` in the
  PAPER second zone (`keptChain_restrict`, ups-route — the `RefAt`
  relaxation was NOT needed); `◯∉` closes `· ; Λ*_a → ◯w`.
- `supplyR` totalises the supply for the instance and
  `provableV_residue` (pins `[propext, Quot.sound]`) runs `minModV`
  END TO END on the residue model.

**Design consequence for the general discharge**: at any corner, the
poisoned antecedents are `sfR`-members unforced at the corner world —
exactly the demands the recursion's irregular layer already serves; the
corner's regular `Z`-row is a join over those `I(A)`-cells with the
second zone doing the retention.  The missing piece is ONLY the measure
that lets `I(◯Z)@a` call `I(A)@a` (the seen-mechanism, frj-w4 §11
second addendum): no calculus gap, no new supply, and the kept chains
stay in reserve.  Next concrete step: the seen-parametrised `minModV`
(measure `(ht, |sfR| − |seen|, t, |C|)`), whose corner branch builds the
join in place of consuming `CircSupplyV`.

## §2026-08-26l — the ◯-delta ROUND 3: the seen-mechanism BUILT; supply-free completeness for guarded goals on ALL frames

Matthew asked for the next step "not hopeful"; the design pass first
located exactly where the hope should have failed, then walled it off:

**The flight analysis** (recorded in the header of
`wip/minmodv_seen.lean`): the corner push `I(◯Z)@a → R(Z)@a` is fine on
the seen-measure, but inside the `Z`-row the demand `I(◯Z)` can
RE-arise — only through `upsPrime`, i.e. whenever `(◯Z ⊃ W) ∈ Λ*_a`.
At that flight corner the current calculus has no new route (the kept
chain covers the SECOND zone via `RefAt.circ` from an `I(Z)`-premise,
but a Υ-member with an `a`-forced antecedent forces a fat `⊃∈ⁱ` premise
whose STABILISED zone re-demands antecedents in Υ literally — strict
hJ2).  Candidate closures, not needed this round: support-restricted
Lemma 6.5, or calculus round 3 relaxing hJ2 to `RefAt` (its soundness
obligation is the same `refAt_refutes` vacuity the kept clause uses).

**The build** (`wip/minmodv_seen.lean`, first-pass modulo one
choice-taint fix — `List.mem_dedup` carries `Classical.choice`, so the
budget runs over `sfR G` un-dedup'd; the subperm bound needs only the
seen-list Nodup):

- `minModS` — `minModV` with `seen` threaded on the measure
  `(ht a, |sfR G| − |seen|, t, |C|)`: corner pushes drop the budget,
  floats reset `seen` under a height drop; the join helpers re-typed
  with `upsPrime`-membership `ih`s (`regPrimeS_join`, `regOrS_join`) so
  the caller can establish the invariant
  `hCseen : ∀ Y, ◯Y ∈ seen → ◯Y ∉ sf C`.
- The FLIGHT branch is closed by `hCseen` + `self_mem_sf` — a
  contradiction, not a supply — because the guard

      hguard : ∀ A B, (A ⊃ B) ∈ Sf^L(G) → ∀ X ∈ sf A, ¬ X.isCirc

  (decidable: `guardB`/`guard_of_guardB`) makes `upsPrime`-goals
  hereditarily ◯-free, so no in-flight `◯` can be re-demanded.

**The theorem** (pins `[propext, Quot.sound]`, guarded):

    completenessV_of_circAnteFree :
      hguard → hloc → K.Infallible → ¬ K.valid G → ProvableV G

— NO supply and NO frame condition: the first goal-conditioned FRJV
completeness.  Frame-conditioned (rounds 1–2) and goal-conditioned
(this) now cover complementary regimes; neither supersedes the other.

**Instance closed supply-free**: `provableV_residue_guarded`
(`wip/minmodv_residue.lean`) re-derives the residue cell through the
guarded recursion on its cone-trivial non-maximal frame — the exact
configuration rounds 1–2 needed a hand supply for.

**The remaining kernel, sharpened**: unguarded goals whose `Λ*` carries
`(◯Z ⊃ W)` AND whose corner Υ needs a fat premise stabilising it.  The
two candidate closures above; the Υ-enrichment instance
(§2026-08-26k) shows the thin-premise route works when no fat premise
is forced.

## §2026-08-27a — CALCULUS ROUND 3: barren (J2) relaxed to RefAt; soundness re-proved size-founded; whole stack green

Matthew's directive ("try the hJ2 relaxation — this reminds me of the
issues with duplication in G4iLL" — the same disease: a search-friendly
side condition too strict for completeness).  Executed as the tight
template loop, one rule change + downstream fixes, all green in one
session (8915 jobs across LaxLogic/FRJ/wipshared/Certified/Tools/
Rewrite/RNDB):

- **The rule change** (`FRJ/CalculusV.lean`, divergence V5 in
  `docs/refat-plan.md`): `joinAt`/`joinOr`/`joinCirc` (J2) becomes
  `RefAt true Υ base A` in place of `A ∈ Υ`; promise/fallible joins
  stay paper-strict (V3 discipline).  `toVr` embeds old derivations by
  `RefAt.ups`.
- **Soundness, first pass** (`FRJ/SoundV.lean`): the (P2) branch of the
  size-mutual induction now refutes stable antecedents by
  `refAt_refutes_sf` — a new `sf`-bounded variant (with
  `clo_forces_sf`, `FRJ/RefAt.lean`) whose point is that every
  `ups`-leaf AND every `Clo`-leaf of a certificate is a SUBFORMULA of
  its target, so the induction stays founded where the naive
  `refAt_refutes` would demand full-context forcing at arbitrary sizes.
  `hcone`/`hinf` are frame facts and hoisted above the induction.
- **Downstream**: `baseAtV/OrV_imp_head`, `StepV` binder types (barren
  constructors only), `OpsV` barren builders (`.ups`-wrapped — the
  V-engine now admits strictly MORE barren rows), `WitnessKit` gains
  `hJ2R_of_impAnteB` + a `frjv_side` arm, witness files patched at
  barren sites only, both recursions re-wrapped.  Pins all hold
  (`[propext, Quot.sound]` throughout; soundnessV re-cleared).
- **The device, live** (`wip/minmodv_round3_demo.lean`):
  `G3 = (◯w ⊃ q) ⊃ ◯w` — guard-violating, flight-shaped — derived in
  four nodes; `M_kept` certifies the kept chain adopts `◯w ⊃ q` via
  `RefAt.circ∘ups`, and `M_not_ups_kept` certifies the PAPER zone
  cannot (no separation claim: this cell is also axIC-servable; the
  discriminating cell needs poison + flight together — next screening).
- TOOLS.md row updated in the same commit (engine behaviour changed).

**What round 3 unblocks**: the flight corner's stable-zone deadlock is
gone — a stable `(◯Z ⊃ W)` discharges (J2) by `RefAt.circ` over an
`I(Z)`-premise (t-drop legal).  The remaining build for guard-free
completeness: the corner-join construction inside `minModS`'s flight
branch (thin premises + kept-completeness by antecedent-size induction
with the support-restricted Lemma 6.5).  The measure obstruction and
the calculus obstruction are now BOTH cleared; what remains is
construction, not repair.

## §2026-08-27b — ROUND 3 REVERTED under the conservativity screening: unwitnessed, and the kept chain suffices

Matthew flagged the calculus change ("that would be a flag") and chose
option (B): prove round 3 conservative over round 2, and on success
revert.  The screening's operational form was the tight loop in
reverse — revert the rule and rebuild everything; a breakage would BE
the separating witness.  Outcome:

- **The vacuity finding** (the decisive fact, a correction to
  §2026-08-27a): the round-3 "device live" demo never exercised the
  relaxed rule — its join has an EMPTY stable implication zone, so its
  (J2) was vacuous; the retention that served the flight-shaped cell is
  the V1 KEPT CHAIN, which already carries full `RefAt` power in round
  2.  Round 3 had no witnessed instance of necessity.
- **Design dry-runs** (recorded here as the screening's second leg):
  every attempted blocking configuration self-destructs into a kept
  reroute — (i) a stable `(◯Z⊃W)` with in-flight `◯Z` is keptable via
  `RefAt.circ` over an `I(Z)`-premise; (ii) the demotion-blocking shape
  (`X = ◯w⊃v` Clo-load-bearing inside a forced conjunction) reroutes by
  keeping `X` FIRST (context-free `RefAt.circ∘ups`) and the dependent
  member second — the stratification handles it; (iii) the kept-pool
  intersection over thin premises survives because `⊃∉`-premises may
  take `Θ ∋` any `Λ*`-forced member (Lemma 6.5 at the float anchor).
  Conjecture (OPEN, recorded not asserted): full conservativity
  `ProvableV₃ → ProvableV₂`; corpus-level conservativity is now
  VERIFIED — the whole stack (8906 jobs) rebuilds green on strict (J2),
  including the flight demo BY THE SAME TREE
  (`wip/minmodv_round3_demo.lean`, reheadered as the vacuity witness).
- **Kept from round 3** (calculus-independent): `sf_sub_*`,
  `clo_forces_sf`, `refAt_refutes_sf` in `FRJ/RefAt.lean` — the
  sf-bounded semantic lemmas, useful machinery regardless.
- **Licence discipline going forward** (V5, `docs/refat-plan.md`): a
  barren-(J2) relaxation re-enters only with a kernel-checked
  separating cell.  Rounds V1/V2 keep their #80/#81 licence.

**The construction path this clarifies**: the flight branch of
`minModS` should be closed IN THE ROUND-2 CALCULUS by thin premise
families (empty stable zones → (J2) vacuous) + the stratified kept
chain; the enabling brick is `keptOf_saturated` (the greedy chain is a
fixpoint: anything `RefAt`-addable over base++kept is already kept) and
the corner coverage induction (forced → `Clo(base++kept)`; refuted →
`RefAt`), which closes on plain size because every leaf is a
subformula.  No calculus change is on that path.

## §2026-08-28a — the two flight bricks PROVED: `keptOf_saturated` and the corner coverage induction

Both bricks of the guard-free flight closure are kernel-checked,
choice-free (`[propext, Quot.sound]`, `#guard_msgs`-pinned):

**Brick 1, `keptOf_saturated`** (`FRJ/RefAt.lean`, with
`growChain_extends`/`growChain_saturated`): the greedy kept chain is a
FIXPOINT —

    (A ⊃ B) ∈ pool → RefAt true Υ (base ++ keptOf Υ base pool) A →
    (A ⊃ B) ∈ keptOf Υ base pool.

Fuel `pool.length` cannot run out before saturation: each round adopts
a FRESH pool member, and a Nodup sublist of `pool` has at most
`pool.length` members (`length_le_of_nodup_subset`, hoisted here from
the seen file).  Consequence: kept membership IS `RefAt`-derivability
over the final context — the mutual retention knot is cut.

**Brick 2, `corner_coverage`** (`wip/minmodv_flight.lean`): at a
cone-trivial infallible world with an adequate Υ/base/pool triple
(`CornerSupply`: forced sfL-atoms in base; forceStar implications in
pool; Υ covering refuted sfR-atoms, imps without a local
counter-witness, and ◯s with locally-forced body), ONE plain size
induction gives both halves:

    (F)  X ∈ Sf^L(G), a ⊩ X  ⟹  Clo (base ++ keptOf Υ base pool) X
    (R)  Y ∈ Sf^R(G), a ⊮ Y  ⟹  RefAt true Υ (base ++ keptOf …) Y

— (F) at a forceStar implication calls (R) at its antecedent (proper
subformula, opposite polarity) and lands it in the kept zone by
brick 1; forced `◯X'` descends by cone-triviality.  Corollary
`corner_lamStar_clo`: `Λ*_a ⊆ Clo(base ++ kept)` — the `hTh`
obligation of the flight branch's `◯∉` cell.

**Two hygiene catches** (both by tooling, per the discipline):
`by_cases` was replaced by explicit `Decidable.em` splits, and —
the real culprit, found by `#choice_path` — **`omega` on a CONJUNCTION
goal pulls `Classical.propDecidable`** through its De Morgan
normalisation (`Lean.Omega.Decidable.or_not_not_of_not_and`); single
comparison goals are clean.  Standing fix: split conjunction goals
before omega.  Recorded in the axiom-hygiene memory.

**Remaining for the guard-free flight closure** (the assembly): inside
`minModS`'s flight branch, build the thin premise family that
discharges `CornerSupply` — `Ax^I` rows for refuted atoms (Υ), `⊃∉`
floats for imps refuted only above (Υ), fresh-corner pushes for ◯s
(seen-budget), the base/pool zones from the same rows — then the
barren join over it (empty stable zones, so strict (J2) is vacuous),
`◯∉` via `corner_lamStar_clo`, replacing the guard.  No calculus
change anywhere.

## §2026-08-28b — THE ASSEMBLY COMPLETE: supply-free, guard-free, frame-free FRJV completeness

The campaign statement is PROVED, kernel-checked, choice-free
(`wip/minmodv_assembly.lean`, pins `[propext, Quot.sound]` guarded):

    completenessV : (∀ b, circPart (Λ*_b) = []) → K.Infallible →
                    ¬ K.valid G → ProvableV G

— `◯` unrestricted on both sides of the goal, NO supply, NO goal guard,
NO frame condition, in the STRICT round-2 calculus, on the round-1
measure `(ht, t, |C|)`.  End-to-end instances re-derived through it
with nothing supplied: the residue cell (`provableV_residue_assembled`)
and the Peirce cell (`provableV_circ_peirce_assembled`).

**How the corner fell.**  Two semantic vacuities sharpened everything:
a refuted implication has a REFUTED consequent, and a refuted `◯` has a
REFUTED body — so at the corner no `◯`-cell is ever demanded (the SEEN
machinery died on the spot) and `rowFor`'s descent is total:

- the thin premise family (`familyRows`): `Ax^I` rows for every refuted
  `Sf^R`-prime + `⊃∉` float rows for every refuted-antecedent
  `Sf^R`-imp, the floats' regular premises built by the recursion at
  the `minEta` witness STRICTLY ABOVE (height drops — the only
  recursive calls the corner makes); nonemptiness by descending the
  refuted skeleton (`familyRows_ne`);
- the float rows' Θ-zones are the FILTERED good zones
  (`Ĝ ∩ Clo(w.ctx) ∩ forced-at-a`), giving `thGoodAt` — so the joint
  atom zone and the kept pool absorb everything forced (`cc_interAt`,
  `cc_pool`) while `hAnot` still discharges (members a-forced,
  antecedent a-refuted);
- all stable zones empty → strict (J2) VACUOUS, hJ1 trivial;
- `CornerSupply` discharges (`cc_supply`) — the over-provisioned
  clauses (`Or.inr`, `hUcirc`) by the vacuities — and the two bricks
  (`corner_coverage`, `keptOf_saturated`) give `(F)`/`(R)` coverage
  over each leaf base;
- `rowFor` descends `Z` structurally to the three barren-join leaves
  (`atLeaf`/`orLeaf`/`circLeaf`: hC/hZ from `(R)`, `⊃∈`'s `Clo` from
  `(F)`), and `◯∉` closes the irregular cell with `hTh` =
  `corner_lamStar_clo`'s content.

**Hygiene catches this round** (tool-found, both banked): `Decidable.em`
match cannot eliminate into data (use `dite`); a bare `simp` on
membership-in-filter over `force`-atoms pulled classical `not_forall` —
hand-roll with `decide_eq_false_iff_not`; `#choice_path` named both.

**What remains of the FRJV completeness question**: lift `hloc`
(promise-join port at circ-carrying worlds — instance-wise families,
NOT a supply, per the peer's refutation) and weaken `K.Infallible` to
root-infallibility (per-wit `wfal`, fallible joins).  The corner — the
open kernel since W4 — is CLOSED.

## 2026-08-28c — hloc-lift round 1: the regular ◯-case closes hloc-free (wip/minmodv_lift.lean)

Matthew's goal: "lift hloc then: the promise-join port".  The design
pass split `completenessV`'s `hloc` into its three consumption points
and closed the first the same evening.

**PROVED** (pins `[propext, Quot.sound]`, choice-free):

  * `corner_lamStar_mem` — at a cone-trivial infallible world,
    `Λ*_m ⊆ base ++ keptOf Υ base pool` as LITERAL membership (not
    just `Clo`-coverage): atoms sit in the joint atom zone; every
    `Λ*`-implication has a refuted antecedent (`forceStar`), so
    `keptOf_saturated` adopts it into the kept chain; `Λ*`-circs are
    impossible at cone-trivial worlds.  This is exactly `RegWitV.cov`.
  * `circRegWit` — the hloc-free regular `◯Z`-witness at ANY world of
    ANY infallible model: `minZeta` picks `e ≥ a` whose whole Rm-cone
    refutes `Z`; `maxRmAbove` walks Rm-up inside that cone to a
    cone-trivial `m` (cone-refutation transports along Rm, so `m ⊮ Z`
    and `m ⊮ ◯Z`); ONE barren `⋈^◯` over the corner family with
    `(R)`-coverage concludes `◯Z` there — no `Z`-row, no descent into
    `Z`, tag `.barren` for free — and the `RegWitV` floats back to `a`
    with `wld := m`.

Why the peer's pledge refutation does not bite here: nothing is
pledged (barren join), and a cone-refuted `Z` can never have
`◯Z ∈ Λ*_m` — `m ⊩ ◯Z` would place a `Z`-forcing successor inside the
refuting cone.  Pledging is safe exactly on cone-refuted formulas,
which is the paper's own discipline; `PledgeSupply`-as-universal
quantified over the unsafe instances too, hence its refutation.

**The refined map** (recorded in docs/next-session.md): the
free-grade prime/or port at circ-carrying worlds looks mechanical
(fallible joins, Λ*-thick premises — the `Λ*`-circs ride through the
modal zones because every premise's invariant carries them); after it
and this brick, EVERYTHING remaining funnels into one residual —
tagged `Z`-rows at arbitrary circ-carrying worlds for `◯∉`'s premise,
where structural descent loses cone-refutation (a cone refuting
`Z₁ ∧ Z₂` splits per world).  That is the §8 corner's V-form and is
genuinely OPEN.  Next step per METHOD.md: refute-first — hunt a
model+goal realising the residual configuration before scoping any
build.

Stack green (8811 jobs), `wip.minmodv_lift` in the wipshared globs.

## 2026-08-28d — THE hloc-LIFT LANDS: the promise-join port, built and green

Same evening as §2026-08-28c, under Matthew's /goal "lift hloc then:
the promise-join port".  Four staged commits, every stage green and
pinned `[propext, Quot.sound]`, choice-free throughout (two
Classical.choice intrusions caught by the pins and removed: push_neg
and a by_cases on a bounded ∀, both replaced by the constructive
filter-match device).

**PROVED** (wip/minmodv_port.lean, wip/minmodv_liftmain.lean):

  * Stage 1 — the free grade: `FreeWitV` (RegWitV minus the tag
    obligation) + `regPrimeF_join`/`regOrF_join`: fallible joins at
    ANY world, `Λ*`-thick premises, the modal zone kept by
    `joinCtxCircF`; family `C :: upsPrime` headed by the fat `Ax^I`
    cell (`axIWitV`), so no emptiness dichotomy.
  * Stage 2 — the pledged joins: `tagPrimeP_join`/`tagOrP_join`:
    chain-tagged rows for CONE-REFUTED prime/or goals; promise family
    = one tagged row per proper `Rm`-successor pledging the goal
    (`htag`'s per-row condition is `RegWitV.tOK` verbatim); (J5) and
    the `restrictC`-zone grounded by each `Λ*`-circ's own
    `Rm`-witness, which is a proper successor hence IN the family;
    `restrictP` survived by forced-ness (`mem_clo_lamStar`).
  * Stages 3–4 — `minModL` (wip/minmodv_liftmain.lean): three grades
    (0 = irregular, 1 = tagged, ≥2 = free) on the assembly's measure
    `(ht, grade, size)`; `ht_le`/`ht_lt_of_le` (height antitonicity)
    for the re-anchored floats; the `(0, ◯Z)`-cell routes through
    `minZeta` (anchor strictly above → tagged row there) or
    `maxRmAbove` (`Rm`-walk to a cone-trivial world ≠ a) or the
    assembly's corner in place (a itself cone-trivial); `circRegWit`
    serves every regular `◯`-goal.  **The theorem:**

        completenessV_lift : TagLeafV K G → K.Infallible →
          ¬ K.valid G → ProvableV G

    where `TagLeafV` is the ONE named residual: a tagged prime/or wit
    at a circ-carrying world where the goal is refuted but some proper
    `Rm`-successor forces it (not cone-refuted).  `hloc` makes it
    vacuous: `completenessV_of_hloc` re-derives the assembly theorem
    through the lift (the supersession gate), and both instance cells
    (residue, Peirce) are re-validated through it.

**The refute-first probe** (wip/frjv_probe.lean, `lake exe frjvprobe`):
closed formulas are constant across infallible models (`◯⊥ ≡ ⊥`
there), so the ρ-matrix cannot test the lift — the probe enumerates
variable-carrying goals over {p,q,⊥} against a battery of small
infallible circ-carrying models (wf-gated, negative control watched
failing) and runs the typed V-engine (`vOps`, a HIT is an FRJVr
derivation) on every refuted survivor.  Strata ≤5/≤6/≤7: 608/2702/
16696 refuted goals, 19/236/1027 at circ-carrying configurations,
**zero misses** — every target derivable, `(LIFT)` unrefuted; the
corpus-replay mode (residue/flight/witness shapes) also all-HIT.
Size-8 (116k formulas, 9-model battery) launched.  The probe also
showed the engine's winning rows are often barren with the `Λ*`-circ
only in irregular Θ-zones — provability routes around retention.

**OPEN, sharply:** discharge or refute `TagLeafV`-freeness — either
(a) a semantic argument that reached interface instances are always
constructible (the probe's zero-miss evidence points this way), or
(b) a kernel-checked cell whose lifted derivation genuinely needs an
un-cone-refuted tagged leaf, which would be the next calculus-round
licence.  Also still open: root-only infallibility (the second
remaining hypothesis), and a hand end-to-end instance on a genuinely
circ-carrying model (M2-style) with `tl` hand-supplied.

## 2026-08-29b — Gbu(G) stage 3 complete over IPC; the three ◯-seams named

Branch `claude/frjv-completeness-693c52`, worktree `strange-thompson-902a24`.

Continuing the track opened in §2026-08-29a (reconstruct `Gbu(G)` from
the recovered arXiv source, prove §5, then derive `Gbu◯` from unmet
obligations rather than guessing rules).

**Done.**  §5 of Fiorentini–Ferrari is now fully mechanised over IPC:

* Lemma 12 `gbuSuccOr` (the `∨` success lemma) — `wip/gbu_db.lean`;
* Theorem 8 `search` (correctness of `BSearch`) — `wip/gbu_search.lean`,
  by well-founded recursion on `Wg`, every case DECIDED (the
  `Decidable (EvalI …)` argument is the paper's own database query, so
  the proof is a procedure, not an appeal to excluded middle);
* `saturated_fderivable` — `Subsumes` is reflexive, so the set of all
  derivable sequents is a saturated database;
* Theorem 9 `gbu_frj_duality`: `⊢_Gbu(G) G ↔ ⊬_FRJV(G) G`;
* Theorem 10: `provableV_of_not_pll` is **FRJV completeness on the
  ◯-free fragment**, relative to a saturated database with a decidable
  evaluation relation.

Everything pins `[propext, Quot.sound]`.

**Open on the IPC layer**: the finite saturated database of §4 with a
decidable `▷` (stage 4).  Saturation is not the obstruction; finiteness
and decidability are.

**The deliverable for the ◯ extension** is `docs/gbu-circ-seams.md`.
Theorem 8 takes ◯-freeness as two hypotheses; they are consumed at
exactly three points, and each determines its rule from the `FRJV` rule
with the matching conclusion:

1. `Ψ, ◯Z ⇒g C` → `L◯` with an **◯-shaped goal** (unrestricted is
   unsound); invertibility free from `Clo.circ`; measure fine.  But ◯
   still enters the critical zone, so Lemmas 11/12 must be re-proved
   over `joinAtP`/`joinOrP`, whose `hJ5` is a NEW database query.  At a
   **prime** goal with `◯Y ∈ Ω` no rule can exist — a candidate site for
   the residual incompleteness, to be tested against the 6-cell residue
   BEFORE any rule is written.
2. `Ψ ⇒g ◯Z` → `R◯`, unconditional and sound; the cost is a condition
   on the database (the `Covers`/`KeptChain` retention obligation, the
   same object as LJF◯'s `CimpAnt`).
3. `Ω →g ◯Z` → `R◯ₙᵢ`, focus-**releasing**; no focus-preserving `R◯ᵢ`
   can exist (its FRJ direction is unsound, and correspondingly no such
   `FRJVi` rule is in the table).  **It breaks the measure `Wg`** — `tp`
   rises with nothing added to the left zone.  Settling the measure is
   the first task; a used-implication history is conjectured (untested)
   to fix it.

**Next session**: (1) settle the `Wg◯` measure; (2) test the seam-1
prime-goal gap against the residue; (3) only then add the three rules
and re-prove Lemmas 11/12, keeping every ◯-free case of `search`
compiling verbatim.

### 2026-08-29c — the `Wg◯` measure, settled

`wip/gbu_measure.lean`.  Two results, both machine-checked.

**Negative.**  The step relation of `Gbu◯(G)` on sequents alone has a
two-cycle, for every `G`: with `Γ = ◯Z ⊃ B, Ψ`,

    Γ →g ◯Z  is a premise of  Γ ⇒g Z    by L⊃ on ◯Z ⊃ B
    Γ ⇒g Z   is a premise of  Γ →g ◯Z   by R◯ni

`not_wf_stepC` (axiom-free), and hence `no_measure_stepC`: **no** measure
from sequents into **any** well-founded order can work.  The conjecture
in §2026-08-29b — that a reordering of `Wg` might do — is REFUTED, not
merely unproved.

**Positive.**  Carrying a store `U` of the implications already focused
on at the current context, the measure

    Wg◯(τ, U) = ⟨ |Sf^L(G) \ Cl(Ψ)| , Σ_{X∈Ψ}|X| , |Ψ^⊃ \ U| , |C| ⟩

lexicographic, decreases on all twenty steps (`wgo_step`), so `stepU_wf`.
`tp` disappears — it existed for exactly one step, `L⊃`'s left premise,
and it is precisely what `R◯ni` increases; `ctxSize` replaces it as the
component the context-shrinking left rules decrease, which is what lets
the store count be reset when the context changes (`L∧` can expose
implications that were not in `Ψ^⊃` before).  `stepC_of_stepU` certifies
that this is bookkeeping, not a different calculus: every `StepU` step
erases to a `StepC` step.

The gate was negative-tested: injecting a non-decreasing step turns
`wgo_step` red and taints the pin with `sorryAx`.

**Consequence for `BSearch◯`**: when Lemma 11's witness is already
banked, the left premise must be supplied from the store rather than
re-derived, and only the right premise is recursed on (its `ctxSize`
drops).  So `U` should store DERIVATIONS.  Lemma 11 itself is unchanged,
so the strategy stays complete.

**Next**: rebuild `SearchOk` over the store-carrying state `SeqU`, then
items 2–4 of `docs/gbu-circ-seams.md`.

### 2026-08-29d — the cycle is REACHABLE (FRJV used to settle it)

Matthew's reminder mid-session — "you can use FRJV to construct
countermodels" — closes the one real gap in §2026-08-29c.  `not_wf_stepC`
is about the abstract step relation, and the fair objection is that
`BSearch` only visits sequents the database does NOT refute, so a cycle
among unreachable states would be harmless.  It is not.  With

    Γ  =  ◯z ⊃ ⊥ ,  p ,  p ⊃ z

`Γ ⊢ z` and `Γ ⊢ ◯z`, so neither `Γ ⇒g z` nor `Γ →g ◯z` is refutable —
for EVERY database (`cyc_notRefuted`) — while `L⊃` on `◯z ⊃ ⊥` and
`R◯ni` connect them in both directions.  `Γ ⊆ Ĝ` for the concrete
`cycG = p ⊃ ((p ⊃ z) ⊃ ((◯z ⊃ ⊥) ⊃ z))`.

Two lemmas were needed and are reusable:

* `frjv_countermodel` — sequent-form soundness of FRJV: a derivation of
  `Γ ⇒ C` carries a model whose root forces `Γ` and refutes `C` (this is
  `lemma39R` plus `preR_root_lbl`, which nothing had packaged before);
* `not_evalR_of_valid` / `not_evalI_circ_of_valid` — a semantically
  valid sequent is refuted by no database.  The irregular case turns on
  the observation that only `circNotIn` and `axIC` can conclude `◯Z`,
  and `axIC` is excluded by a `classForce` computation.

`not_evalR_of_valid` is worth keeping in view for the whole campaign: it
converts "this is PLL-valid" into "no database refutes it", which is the
(BSr1) side of every `BSearch` argument.

## 2026-08-30a — seam 1 CLOSED (the fallible join); §5 reorganised into paper order

Branch `claude/frjv-completeness-693c52`, worktree `strange-thompson-902a24`.

**Item 2 of `docs/gbu-circ-seams.md` answered, and the prediction was
wrong.**  The seam-1 prime-goal gap does not exist.  I had reasoned that
`Ω ⇒g F` (F prime, `◯Y ∈ Ω`) would be neither Gbu◯-provable nor
FRJV-refutable, because the PROMISE join's `hJ5` asks, at `Y = F`, for a
row refuting `F` whose context closes `F`.  What I missed: the promise
join is not the only one.  The FALLIBLE join `⋈^At_F` has no modal side
condition and keeps the whole modal zone.  Kernel-checked, in FRJ◯, not
in the search engine:

* `provableV_counit` — the derivation of `◯p ⊃ p` written out (`Ax^I`
  gives `∅ ; {◯p} → p`; `⋈^At_F` puts `◯p` in the context; `⊃∈`);
* `gbuSuccAtF` / `gbuSuccOrF` — Lemmas 11 and 12 with `Ω ⊆ Ĝ` in FULL
  three-zone form, by swapping `⋈^At`/`⋈^∨` for their fallible twins.
  The `hcirc = []` premise was the only place ◯-freeness was used.
  Negative-tested: reinstating it leaves an unsolved goal.

Two supporting findings.  (1) The **6-cell residue was already CLOSED**
(2026-08-26): 4/6 kernel-checked in `Certified/RhoFRJV.lean`, 2/6 engine
hits at jmax=4; every miss was the join-arity cap.  My memory was a day
stale — the standing rule "search the record before treating a finding
as new" caught it only after I had re-derived part of it.  (2) A
462-cell syntactic sweep (`wip/gbu_residue_probe.lean`) shows the
seam-1 configuration reachable in 283/297 of the cells the engine DID
refute, so it could never have discriminated the six; the residue
concentrates on consequent ρ18 (4/10 vs a 2% baseline) and antecedent
ρ20, i.e. the ∨-side.  And the ρ-corpus is CLOSED, so its only prime
formula is `⊥` and it contains no instance of seam 1 at a genuine atom
(`wip/gbu_seam1_probe.lean` supplies them; all six PLL-invalid cells
HIT, all three valid ones `none`).

**`wip/gbu_circ.lean` reorganised into the paper's own order** (Lemma 7,
Thm 6, Lemma 8, Thm 7, Lemma 9 clauses 11–13, Lemma 10, Lemma 11, Lemma
12, Thms 8–10), with a status ledger at the head, and TWO re-run points
so a change to either calculus edits one declaration:

* `TagClean G D Z` — everything the modal layer takes from FRJ◯.  `◯∈`
  and `◯∉` both carry `t = barren ∨ (t = chain W ∧ Covers Γ W Z)`, so a
  row for `Z` lifts to `◯Z` only when its tag is clean.  Lemma 9's two
  modal clauses (`gbuInv12`, `gbuInv13`) are then THEOREMS, and
  `frjCircKit_of_tagClean` is the single declaration to edit when FRJ◯'s
  tag discipline changes.
* `FRJCircKit G D` — the whole interface as one record.
* The three rules are given SEMANTICALLY, one lemma each, independent of
  any inductive: `sound_lcirc` (pins `[propext]`), `sound_rcirc`
  (axiom-FREE).  Writing the extended inductive later is a one-line
  dispatch per constructor.

`lcirc_goal_must_be_circ` REFUTES the unrestricted `L◯` with a two-world
countermodel, so the ◯-shaped goal is a fact, not a style choice.

**The live obligation, sharpened.**  `gbuSuccAtF`/`gbuSuccOrF` deliver
`Tag.blocked` rows, and `blocked` is NOT clean: `◯∈`/`◯∉` cannot lift
it.  So the fallible route and the `◯`-introduction route currently have
INCOMPATIBLE TAGS.  That, not seam 1, is what stands between here and
Theorem 8◯.

**Next**: (a) settle the tag conflict — either a fallible `◯∈` (the way
`RefAt` relaxed the barren joins) or a route that avoids `blocked`;
(b) rebuild `SearchOk` over the store-carrying state `SeqU`.

## 2026-08-30b — Gbu◯(G) built: P2 adopted, left rule admitted, conservativity gated

Matthew's decisions this session: settle the open question first, then go
with (P2); admit the left rule in the irregular judgment, conservativity
being proved, and RE-CHECK conservativity whenever the rules change.

**The open question (docs/gbu-tag-proposal.md §5) — both horns fail.**
With `Ω = {p, p⊃◯q}`, `Z = q`: `Ω ⊨ ◯q` so `Ω →g ◯q` is refuted by NO
database (`not_evalI_omegaNI`) — (BSr1) holds, `Ax` does not fire, `L◯`
cannot apply — yet `Ω ⊭ q`, so `Ω ⇒g q`, `R◯ni`'s only premise, is not
derivable at all (`not_gbuR_omegaNI`).  `R◯ni` is needed AND
insufficient.  What `Ω ⊢ ◯q` uses is modus ponens, a LEFT rule.

**The tag conflict, settled negatively.**  `◯∈` needs the root's whole
modal cone to refute `Z`; a `blocked` row's model has a fallible world
there, which forces everything.  So excluding `blocked` is forced by
soundness, and `rcirc_not_invertible` / `rcircNI_not_invertible` refute
Lemma 9's clauses 12 and 13 outright, on
`Gtc = (◯p ⊃ p) ⊃ (◯p ⊃ p)` (chosen so `◯p` is in both `Sf^L` and
`Sf^R`, meeting the clauses' own side condition).

**The PLL-completeness reading**, which unifies several loose ends: the
canonical model's `Rm Γ Δ iff {A : ◯A ∈ Γ} ⊆ Δ` IS the joins' `hJ5`; the
fallible worlds PLL's completeness requires ARE `Tag.blocked` and the
fallible joins; a fallible world realises every body at once, which is
why `⋈^At_F`/`⋈^∨_F` need no `hJ5` and why Lemmas 11–12 extended for
free.  And there is no `⋈^◯_F` because a `⋈^◯` must REFUTE `◯Z` at the
root, which a fallible successor makes impossible — so the tag conflict
and the missing fallible `◯`-join are the same fact.

**Built** (`wip/gbu_circ.lean`, all sorry-free):

* `gbuSuccCirc` — Lemma 13, P2's licence, via `⋈^◯` (`hZ : Z ∈ Υ` is
  `⋈^∨`'s `hC` with one element).  Caveat: `⋈^◯` has no fallible
  variant, so the modal-zone case needs `⋈^◯_P` and its `hJ5` — OPEN.
* `GbuRC`/`GbuIC` — the calculus, 12 + 9 constructors, `#slime` 0.  Six
  new rules: `L◯` (regular and irregular), `L⊃ᵢ` at a `◯`-goal, `R◯`
  (irregular premise, per P2), `R◯ni` (regular premise).
* `soundRC`/`soundIC` (Lemma 7) and `pll_of_provableGbuC` (Theorem 6).
* **The conservativity gate**: `deCircR`/`deCircI`, a TOTAL translation
  `Gbu◯(G) → Gbu(G)` for `◯`-free `G`; `ofGbuR`/`ofGbuI` the converse;
  `provableGbuC_iff_provableGbu`.  Divergence D9: the new constructors
  carry the blanket sequent-language condition on their `◯`-formula
  (`Gbu(G)`'s do not, see D2) precisely so the discharge is mechanical.
  **Negative-tested**: injecting an unrestricted `L⊃ᵢ` makes BOTH
  `soundIC` and `deCircI` report the missing case and taints the pin.
  A future rule that can fire on `◯`-free input cannot slip through.

**Next**: Theorem 8◯ — rebuild `SearchOk` over the store-carrying `SeqU`
with the ◯ critical cases; and the modal-zone case of Lemma 13.

### 2026-08-30c — Lemma 13 modal case; `L⊃ᵢ`'s soundness isolated

`sound_limp` (pins `[propext]`) answers Matthew's "`L⊃ᵢ` doesn't look
valid": it is valid, and MORE generally than the rule states — plain
modus ponens, for ANY goal and in either judgment.  The `◯`-shaped goal
on `GbuIC.limpLI` is not a soundness condition; it is there only so the
rule cannot fire on a `◯`-free goal, i.e. purely to keep `deCircI`
total.  What the rule does change is the READING of `→g` (the paper's
frozen context), which is the design cost already accepted.

`gbuSuccCircP` — Lemma 13 for the MODAL zone, via `⋈^◯_P`.  `⋈^◯` has no
fallible variant, and that is forced: a `⋈^◯` must make its root REFUTE
`◯Z`, so its whole modal cone must refute `Z`, which a fallible world
forbids.  The extra hypothesis is `PromiseWorld G Ω Z` — a derivation
refuting `Z` from a `Δ` that covers `Ω`, carries a liftable tag, and
REALISES every body of `Ω`'s modal zone.  That clause is the canonical
model's `Rm Ω Δ iff {Y : ◯Y ∈ Ω} ⊆ Δ` from PLL's completeness theorem,
turned into a database query.  Negative-tested: drop it and `hJ5` is
underivable (the proof needs a sorry).

Both pin `[propext, Quot.sound]` / `[propext]`.

### 2026-08-30d — the two-rule change adopted; Theorem 8◯ localised

Pushed to `origin/claude/frjv-completeness-693c52` (explicit refspec;
`push.default = upstream` and no upstream was set, so nothing had gone
out before — that is why the campaigns looked out of sync).

**Adopted** (Matthew, 2026-08-30): `R◯ni` (regular premise) replaced by

    Ω →g Z
    ──────── R◯i        premise IRREGULAR
    Ω →g ◯Z

and `L⊃ᵢ` restricted by `|A| < |◯C|`.  Motivation: `no_measure_stepC`
forced a store, and the store cannot carry the recursion (the spec's
only useful reading of a banked implication is "its left premise is
built", and the `∉U` branch recurses for exactly that premise —
circular).  With the change the PAPER's weight `⟨unclosed, tp, |τ|⟩`
decreases on every step: `wg_stepO`, `stepO_wf`, no store.  The size
restriction is what kills the cycle of `cyc_notRefuted`, and both
motivating cells survive (`{p,p⊃◯q} →g ◯q` by `L⊃ᵢ`, `{p} →g ◯p` by
`R◯i`).  `#slime` 0 on both families; `deCircI` re-checked conservativity
automatically, per the standing rule.

`no_measure_stepC` and the store-carrying `Wg◯` stay in
`wip/gbu_measure.lean` as the record of WHY `R◯ni` was abandoned.

**Theorem 8◯, case analysis done.**  Three findings.

* GOOD — the regular `◯` goal needs NO promise world.  `L◯` is
  invertible for free (`gbuInv11`) and fires whenever the goal is
  `◯`-shaped, so search strips the modal zone EAGERLY; by the time a
  `◯`-goal sequent is critical its context has no top-level `◯`, and
  `gbuSuccCirc` suffices.  `gbuSuccCircP` is not needed by the search.
* OBSTRUCTION 1 — the irregular `◯` goal `Ω →g ◯Z` has no success
  lemma.  Its rules (`Ax`, `L◯ᵢ`, `L⊃ᵢ`, `R◯i`) are none of them
  invertible: `EvalI` is membership-based, not `Clo`-based, so `L◯ᵢ`
  does not come free the way `gbuInv11` does.  The only `FRJVi` rules
  concluding `◯Z` are `Ax^I◯` and `◯∉`, whose premise is REGULAR — the
  same mismatch `rcircNI_not_invertible` exposed, now confined to ONE
  case.
* OBSTRUCTION 2 — `L◯ᵢ` breaks the invariant `Ω ⊆ Ĝ`: it replaces `◯Y`
  by `Y`, which need not be an atom/implication/`◯`, and the irregular
  judgment has no `L∧`/`L∨` to recover.  `circ_body_escapes_gHat`
  (`G = ◯(p∧q) ⊃ p`) is a kernel-checked instance.  Fixes: admit
  `L∧ᵢ`/`L∨ᵢ` (further departure), or restrict `L◯ᵢ` to bodies in `Ĝ`
  and check completeness of that restriction.

**Next**: obstruction 2 first (it is a choice between two rule sets, and
the answer decides what obstruction 1's success lemma has to cover).

### 2026-08-30e — obstruction 2 CLEARED

`L◯ᵢ` replaces `◯Y` by `Y`, which need not lie in `Ĝ`
(`circ_body_escapes_gHat`, `G = ◯(p∧q) ⊃ p`).  `sfL_dec` settles what can
escape, exhaustively: a left subformula is an atom, an implication or a
`◯`-formula — already in `Ĝ` — or else `⊥`, `∧`, `∨`.  Nothing else.

So `L⊥ᵢ`, `L∧ᵢ`, `L∨ᵢ` were admitted, each at a `◯`-shaped goal like the
other irregular left rules.  Cost, checked in each direction:

* soundness — the regular proofs transplant verbatim (`soundIC`);
* termination — all three shrink `ctxSize`, so the PAPER's weight still
  decreases (`wg_stepO`, `stepO_wf`), no store;
* conservativity — each carries `◯C ∈ Sf^R(G)`, so none can fire on a
  `◯`-free goal; `deCircI` stays total.  Negative-tested: injecting
  `L∧ᵢ` WITHOUT the `◯`-goal condition makes both `soundIC` and
  `deCircI` report the missing case and taints the pin.

`GbuIC` is now 12 constructors (`GbuRC` 12), `#slime` 0 on both.

The design has a clean statement: **at a `◯`-shaped goal the irregular
judgment has exactly the regular judgment's rules; elsewhere it stays
focused.**  That is PLL's `◯`-elimination demanding left access, and
nothing more.  It also bears on obstruction 1: since the two judgments
now have the SAME rules at a `◯` goal, the success lemma the irregular
`◯` goal needs should be `gbuSuccCirc`'s, differing only in whether the
database query is `EvalR` or `EvalI`.

**Next**: obstruction 1 — the success lemma for `Ω →g ◯Z`.

## 2026-08-30f — Obstruction 1 CLEARED: the clean-refutation layer

Obstruction 1 was that the irregular `◯` goal `Ω →g ◯Z` had no success
lemma. The cause was in the DATABASE model, not the calculus.

`FDerivable (.reg Γ C)` is `∃ t, Nonempty (FRJVr G t Γ C)` — the tag is
existentially quantified away — and (DB2) answers a query with a
SUBSUMING row, whose tag is then unknown. But the only two `FRJVi`
rules that conclude `◯Z` are `Ax^I◯` and `◯∉` (`FRJ/CalculusV.lean:250`),
and `◯∉` carries

    htag : t = .barren ∨ ∃ W, t = .chain W ∧ Covers Γ W Z

so it needs a tag the database has already forgotten. That is the same
mismatch `rcircNI_not_invertible` exposed, seen from the other side.

**The fix: ask before the database forgets.** `RefutedCleanly G Ω C` —
an `FRJV` derivation of `Γ ⇒ C` with a liftable tag and `Γ` covering `Ω`
— localises `TagClean` to one derivation instead of imposing it on the
whole database. That matters, because `TagClean D` is FALSE for the real
database: `⋈^At_F` and `⋈^∨_F` store `blocked` rows, and they must, since
fallible worlds are what make `¬◯⊥` refutable.

| | | pin |
|---|---|---|
| `RefutedCleanly` | the localised query | — |
| `evalR_of_refutedCleanly` | clean ⟹ refuted | `[propext, Quot.sound]` |
| `refutedCleanly_mono`, `_clo` | antitone in the covered context | same |
| **`gbuSuccCircI`** | **Lemma 14**: `RefutedCleanly G Ω Z → EvalI D Ω (◯Z)` | same |

Lemma 14 is short, and — the surprise — needs NO query on `Υ`: the
antecedents are already carried by `Γ`'s covering of `Ω`. It is
semantically exactly right. `a ⊮ ◯Z` iff `Z` fails at some `Rm`-successor,
that successor is the root of its own REGULAR refutation, and `Ω` is
forced there too because `Rm ⊆ ≤`. A fallible successor cannot serve,
because a fallible world forces `Z` for free — which is why `◯∉` carries
the tag, and why there is no `⋈^◯_F`.

**The suppliers are complete.** Every shape of `Z` has one, and each was
obtained by splitting an existing lemma at its (DB2) step rather than by
a new proof — `gbuSuccAt` and `gbuSuccOr` are now one-line wrappers:

| `Z` | supplier | rule |
|---|---|---|
| prime | `refutedCleanly_at` | `Ax^R` / `⋈^At` — both `barren` |
| `∨` | `refutedCleanly_or` | `⋈^∨` — `barren` |
| `∧` | `refutedCleanly_and1/2` | `∧R₁/₂`, tag kept, `Covers.andL/.andR` |
| `⊃` | `refutedCleanly_imp` | `⊃∈`, tag kept, `Covers.imp` |
| `◯` | `refutedCleanly_circIn` | `◯∈`, tag kept, `Covers.circ` |
| `◯` (join) | `refutedCleanly_circ` | `⋈^◯` — `barren` |

Negative test: weakening the tag disjunct to `t = .barren ∨ True` makes
`gbuSuccCircI` fail at its `◯∉` argument (`wip/gbu_circ.lean:906`), and
`refutedCleanly_circIn` at its `◯∈` argument. Restored, green.

**FOR REVIEW — a divergence from the paper.** The suppliers above are
closed under exactly the regular search's moves, so Theorem 8◯ should be
re-based with `¬ RefutedCleanly G Ψ C` in place of `¬ EvalR D Ψ C` on the
regular side. That is a STRONGER theorem (`RefutedCleanly → EvalR`, so the
hypothesis is weaker), and the top level survives it: `¬ ProvableV G`
gives `¬ RefutedCleanly G [] G` immediately. But `RefutedCleanly` does not
mention `D` at all, so re-basing weakens the paper's own point — Gbu(G)'s
backtracking-freedom comes from querying the database, and on the regular
side that query would no longer be a lookup. Two readings, and the choice
is Matthew's:

  (i) accept it: Gbu◯ is complete w.r.t. clean FRJV refutations, and the
      database survives on the irregular side only;
  (ii) restore the lookup by making the database tag-aware — add a
      `regC` clause to `FSeq`. Blocked on whether FRJV admits
      tag-preserving weakening, since (DB2) returns `Γ ⊆ Γ'`; FRJ contexts
      are exact, so this is not obviously available.

No rule of `GbuRC`/`GbuIC` changed this session, so the conservativity
gate `deCircR`/`deCircI` is untouched and still green.

## 2026-08-30g — Tag-preserving weakening REFUTED; option (ii) adopted (D9)

**The question.** (DB2) answers a query with a SUBSUMING row, `Γ ⊆ Γ'`.
Option (ii) — restore the database lookup at the modal rules by recording
tags — turns on whether cleanliness survives that enlargement:

> **(W)** If `Γ ⇒ C` has a derivation with a liftable tag, `Γ ⊆ Γ'`, and
> `Γ' ⇒ C` is derivable, then `Γ' ⇒ C` has a derivation with a liftable tag.

**REFUTED**, kernel-checked, `wip/gbu_weakening.lean`, `[propext, Quot.sound]`.

The general obstruction first (`not_clean_of_clo_circ`):

> If `Clo Γ (◯C)` then NO derivation of `Γ ⇒ C` carries a liftable tag.

Proof — three lines, and it is the ◯-clause's existential form that makes
it work. The root forces `◯C`, and forcing is
`a ⊩ ◯A  iff  ∀b ≥ a. ∃c. b Rm c ∧ c ⊩ A`, so SOME `Rm`-successor `c` of
the root forces `C`. `tag_cone` (`FRJ/SoundV.lean:1510`) says every PROPER
successor refutes `C`. Hence `c` is the root, so the root forces `C` —
contradicting `lemma39R`, which has the root refuting the goal.

The witness is the sharp one, `G = ◯p ⊃ p` (`tag_weakening_refuted`):

| | | tag |
|---|---|---|
| `[] ⇒ p` | `Ax^R` | `barren` — clean |
| `[] ⊆ [◯p]` | `gAt G = [p]`, so `rm (gAt G) p = []` | |
| `[◯p] ⇒ p` | `⋈^At_F`, whole modal zone kept | `blocked` |
| `[◯p] ⇒ p` | no clean derivation exists | by the above |

Note what this is: the same fact as `FRJ.provable_circ_imp`, read from the
tag side. `◯p ⊃ p` is refutable only through a fallible successor, and a
fallible successor is exactly what no tag can certify.

**Decision: (ii), via a SEPARATE stratum (divergence D9).** W's failure
does not block (ii); it dictates its shape. Cleanliness cannot be a flag
on a `reg` row, because it is not inherited along subsumption. It can be
a clause of its own, subsumed only by clean rows:

    FSeq.regC Γ C
    FDerivable (.regC Γ C) = ∃t. FRJVr G t Γ C ∧ (t = barren ∨ ∃W. t = chain W ∧ Covers Γ W C)
    Subsumes (.regC Γ₁ C₁) (.regC Γ₂ C₂) = C₁ = C₂ ∧ Γ₁ ⊆ Γ₂
    EvalRC D Ψ C = ∃Γ. D (.regC Γ C) ∧ ∀X ∈ Ψ. Clo Γ X

and then, the point of the exercise —

    evalRC_iff_refutedCleanly :  Saturated G D →  (EvalRC D Ψ C ↔ RefutedCleanly G Ψ C)

`RefutedCleanly` quantifies over derivations; `EvalRC` is a lookup; on a
saturated database they coincide. So **Lemma 14 becomes a (BSr1) query
like every other** (`gbuSuccCircIC`, and the contrapositive
`not_evalRC_of_not_evalI_circ` that the search will consume), and Gbu◯
keeps the paper's backtracking-free character at the modal rules. The
regular side stays on `EvalR`; the divergence from §5 is one extra
database clause, not a change to what the search computes.

Realisability at the interface: `saturated_fderivable` extends by one
line — reflexive subsumption — so the enlarged axiom set is satisfiable.
That is consistency of the interface, NOT a claim that FRJ's saturation
procedure as implemented emits `regC` rows; that is a separate obligation,
and it is stage 4 work, not stage 3.

Cost across the codebase: one constructor, three match arms, one lemma.
Every existing `match s', hsub` stayed exhaustive on its own (the
cross-stratum cases reduce to `False`).

Negative test: allowing `Subsumes (.regC …) (.reg …)` makes
`evalRC_iff_refutedCleanly` report "Missing cases" at
`wip/gbu_db.lean:418`. Restored, green.

No rule of `GbuRC`/`GbuIC` changed, so the conservativity gate
`deCircR`/`deCircI` is untouched.

## 2026-08-30h — Theorem 8◯: regular branch PROVED, three residues named

`wip/gbu_search_circ.lean`, sorry-free, `[propext, Quot.sound]`.
`searchO` is the modal `BSearch` correctness theorem, over THREE modes:

| mode | sequent | (BSr1) query |
|---|---|---|
| `reg` | `Ψ ⇒g C` | `¬ D ▷ (Ψ ⇒g C)` |
| `irr` | `Ω →g C` | `¬ D ▷ (Ω →g C)` |
| `cirr` | `Ω →g C` | `¬ D ▷ᶜ (Ω ⇒g C)` |

The third is forced by `R◯ᵢ`: its licence is `gbuSuccCircI`, whose
hypothesis is the CLEAN lookup, and the two irregular queries are
incomparable. `cirr` also carries the `Υ` queries the clean success
lemmas consume.

**Weight.** The paper's `Wg` is unchanged; a mode-graded `tp` was tried
and REFUTED — `R∧ᵢ` at `C₁ ∧ ◯C₂` turns a non-modal goal into a modal
one, so the mode cannot be graded by the goal's shape. What pays for
`L⊃ᵢ`, whose premises are both irregular, is the rule's own `hsz`.

**Proved outright: the whole REGULAR branch**, `L◯` and `R◯` included.
`L◯` is invertible (`gbuInv11`) so the search exhausts it first, which
is exactly what leaves `Ψ ⊆ Ĝ_at ∪ Ĝ_imp` for `⋈^◯` at `R◯`. The
irregular branch is proved at every non-modal goal, and at a modal goal
over a critical context; the clean branch is proved outright.

**New: Lemma 9 clause 14** (`gbuInv14`) — `D ▷ (Ω' →g ◯Z)` transfers to
any `Ω ⊆ Ĝ` with `Ω ⊆ Cl(Ω')`. Not `EvalI`'s own monotonicity: it holds
because only `◯∉` and `Ax^I◯` conclude a `◯` goal, `◯∉` admits any
`Cl(Γ)`-member of `Ĝ` into its zone, and `Ax^I◯`'s zone is `Ĝ` filtered
by a CLASSICAL valuation — closed under `Clo` because `Clo` has
introduction clauses only (`clo_classForce`). This licenses `L◯ᵢ` and
`L⊃ᵢ`, and removed the supply I expected to need for them.

### The three residues, as named hypotheses

**(S1) `BigAnte`** — `L⊃ᵢ` carries `hsz : |A| < |◯C|`, so modus ponens on
an implication with a large antecedent is unavailable, and the `Υ` query
the clean mode needs cannot be discharged.

    Ω ⊆ Ĝ_at ∪ Ĝ_imp,  A ⊃ B ∈ Ω,  ◯Z ∈ Sf^R(G),
    D ⋫ (Ω →g A),  |A| ≥ |◯Z|   ⟹   Ω →g ◯Z

`hsz` is not removable: without it `Ω = {◯r ⊃ s, ◯s ⊃ r}` cycles
`Ω →g ◯s → Ω →g ◯r → Ω →g ◯s`. A weakening to
`A.isCirc = false ∨ |A| < |◯C|` would kill that cycle and close S1 for
all non-modal antecedents — but it is a change to the FORM of a rule, so
it is PROPOSED here, not implemented.

**(S2) `NonHatCirc`** — and this one is a finding, not a gap to fill.
`L⊥ᵢ`/`L∧ᵢ`/`L∨ᵢ` (obstruction 2) are UNLICENSED by (BSr1). Their
premises need `gbuInv14`, whose `Ω ⊆ Ĝ` hypothesis fails exactly when
the context carries the `⊥`/`∧`/`∨` they decompose. And such a context
can never be covered by an irregular row at all — every `FRJVi` zone is
a subset of `Ĝ` — so (BSr1) is satisfied VACUOUSLY there and carries no
information. The root cause is upstream: `L⊃ᵢ`'s second premise
`B :: Ψ →g ◯C` puts an arbitrary `B ∈ Sf^L(G)` into an irregular
context, breaking the `Ω ⊆ Ĝ` invariant (BSr2) that the whole irregular
judgment rests on. Obstruction 2's repair kept the CALCULUS complete but
did not restore the invariant, and the search can only see the
invariant. Either `L⊃ᵢ`'s second premise becomes regular (and then its
licence needs a clean tag — the `rcircNI` problem again), or (BSr2) is
weakened and `gbuInv14` generalised past `Ĝ`. Matthew's call.

**(S3) `CleanReg`** — the clean-regular search that `R⊃ₙᵢ` releases into
from the clean mode. Its own residue is a critical context carrying a
`◯` at a non-modal goal, where only the FALLIBLE joins apply and no
clean row exists — the same fact as `tag_weakening_refuted`, met from
the other direction.

Top-level corollary `provableGbuC_of_not_provableV` is proved from the
three supplies plus `¬ D ▷ ([] ⇒g G)`, and `not_evalR_root` shows that
hypothesis IS `⊬_{FRJV(G)} G` on the canonical database.

The clean-stratum divergence is renumbered **D9**: `wip/gbu_search.lean`
already used D8 for ◯-freeness-as-a-hypothesis.

## 2026-08-30i — `L⊃ᵢ`'s `hsz` weakened, but NOT to the form I proposed

Matthew authorised the `hsz` weakening. Implementing it refuted the
form I had proposed, so the adopted condition is strictly stronger than
the authorised one — recorded here because that is a deviation.

**What I proposed** (§2026-08-30h):

    hsz : A.isCirc = false ∨ |A| < |◯C|

**REFUTED** (`not_wf_stepW`, `[propext]`). `R∧ᵢ` puts the modality
straight back, giving a two-cycle:

    Ω = { (◯z ∧ ⊥) ⊃ ⊥ }
    Ω →g ◯z ∧ ⊥   is a premise of   Ω →g ◯z        by the weakened L⊃ᵢ
    Ω →g ◯z       is a premise of   Ω →g ◯z ∧ ⊥    by R∧ᵢ

`◯z ∧ ⊥` is not `◯`-SHAPED, so the proposed condition admits it; but it
is not `◯`-FREE, and the conjunct walks straight back to a modal goal.

**What is ADOPTED**:

    hsz : A.hasCirc = false ∨ |A| < |◯C|

`◯`-freeness, not `◯`-shapedness. A `◯`-free goal decomposes only into
`◯`-free goals, so the sub-search under `L⊃ᵢ`'s first premise can never
return to a modal one, and the cycle above cannot form.

**What pays for it: `Wg◯`.** The paper's `tp` is graded by the goal:

    tpC(reg, C) = 2        tpC(irr, C) = 1 if `◯` occurs in C, else 0

Grading by "the goal IS `◯`-shaped" fails — `R∧ᵢ` at `C₁ ∧ ◯C₂` would
raise it, which is what I recorded as refuting mode-grading in §h.
Grading by "the goal CONTAINS a `◯`" works, because that IS monotone
under subformula: every goal decomposition keeps it or lowers it, and
`L⊃ᵢ` into a `◯`-free antecedent strictly lowers it. `wgC_step` re-proves
the paper's own eighteen steps against the graded weight, case for case
against `wg_step`; `StepO`/`wg_stepO`/`stepO_wf` are re-founded on it.

**Effect on the residues.** (S1) `BigAnte` shrinks to antecedents that
BOTH carry a `◯` and are too large:

    Ω ⊆ Ĝ_at ∪ Ĝ_imp,  A ⊃ B ∈ Ω,  ◯Z ∈ Sf^R(G),  D ⋫ (Ω →g A),
    ¬(A is `◯`-free ∨ |A| < |◯Z|)   ⟹   Ω →g ◯Z

(S2) `NonHatCirc` and (S3) `CleanReg` are untouched. `searchO` and
`provableGbuC_of_not_provableV` remain sorry-free at
`[propext, Quot.sound]`, and the whole repository builds.

**Conservativity re-checked**, per the standing instruction. `deCircR`
and `deCircI` are unchanged and still total; negative-tested by
injecting an `L⊃ᵢ` variant with no `◯`-goal condition, which makes both
`soundIC` (`:1415`) and `deCircI` (`:1499`) report "Missing cases" and
taints `provableGbuC_iff_provableGbu` with `sorryAx`. Restored, green.

## 2026-08-30j — S2 CLEARED: the irregular `◯` goal carries its `Ĝ` ancestor

`NonHatCirc` is gone; `searchO` now takes two supplies, not three, and is
still sorry-free at `[propext, Quot.sound]`.

**The diagnosis in §h was right but the conclusion was too pessimistic.**
`L⊃ᵢ`'s second premise `B :: Ψ →g ◯C` puts an arbitrary `B ∈ Sf^L(G)`
into an irregular context, and there the bare (BSr1) is vacuous — no
`FRJVi` zone reaches outside `Ĝ`, so nothing can refute such a context
and `D ⋫ (Ω →g ◯C)` carries no information. What I missed is that the
licence does not have to come from the PARENT. It comes from the last
`Ĝ`-context on the branch, which is unrefuted and lies `Clo`-below the
current one — and `Clo` is transitive, so every left rule preserves it.

    UnrefutedBelow G D Ω C  :=  D ⋫ (Ω →g C)  ∧
      ∃ Ω₀ ⊆ Ĝ.  Ω₀ ⊆ Cl(Ω)  ∧  D ⋫ (Ω₀ →g C)

Two facts make it the right invariant:

* `unrefutedBelow_of_gHat` — on a `Ĝ` context it IS (BSr1) (take
  `Ω₀ = Ω`), so nothing is lost where the paper's invariant holds;
* `unrefutedBelow_step` — at a `◯` goal it survives any context move
  `Ω ⊆ Cl(Ω')`, because `gbuInv14` turns the ancestor back into (BSr1)
  at `Ω'`.

With it, `L⊥ᵢ`, `L∧ᵢ` and `L∨ᵢ` are licensed and the non-`Ĝ` branch of
the search is proved outright, by `sfL_dec` on the offending member.
`unrefutedBelow_of_gHat` is axiom-free bar `[propext]`.

Negative test: weakening the `Ω₀ ⊆ Cl(Ω)` conjunct to plain membership
`Ω₀ ⊆ Ω` (same arity, so no shape error) breaks `unrefutedBelow_step` at
exactly the `clo_trans` transport. Restored, green; whole repo builds.

**Residues remaining: two.**

* **(S1) `BigAnte`** — `L⊃ᵢ` on an antecedent that both carries a `◯`
  and is too large for the measure.
* **(S3) `CleanReg`** — the clean-regular search that `R⊃ₙᵢ` releases
  into from the clean mode; its own residue is a critical context
  carrying a `◯` at a non-modal goal, where only the fallible joins
  apply.

The (S2) numbering is kept in the source so the three are still
distinguishable across the record.

## 2026-08-30k — S3 cannot be cleared: it is FALSE

`CleanReg` is not a gap to be filled. It is refuted, kernel-checked
(`not_cleanReg`, `[propext, Quot.sound]`), by the sharpest cell in the
development:

    G = ◯p ⊃ p,    Ψ = { ◯p },    C = p

* **`D ⋫ᶜ (Ψ ⇒g p)`** (`not_evalRC_circ_self`). A clean derivation of
  `Γ ⇒ p` with `◯p ∈ Cl(Γ)` contradicts `not_clean_of_clo_circ`: the root
  forces `◯p`, so SOME `Rm`-successor forces `p`; `tag_cone` says every
  PROPER successor refutes it; so that successor is the root, and the
  root forces `p`, contradicting `lemma39R`. This is exactly
  `tag_weakening_refuted`'s fact, now stated about the database.
* **But `Ψ ⇒g p` is not derivable** (`not_gbuRC_circ_self`): `soundRC`
  would give `◯p ⊨ p`, and `Kmc` refutes it.

**Consequence, stated plainly: Theorem 8◯ is currently VACUOUS for any
`G` with a modal subformula.** `searchO` takes `CleanReg G D` as a
hypothesis; that hypothesis is false; so the theorem asserts nothing
where it matters. §h reported the regular branch as proved, and it is —
but the theorem it sits in cannot be discharged along this route. The
correction belongs on the record.

**Where the fault is.** `CleanReg` is consumed at exactly one place:
`R⊃ₙᵢ` in the `cirr` mode. `cirr` at goal `A ⊃ B` with `¬ Cl(Ω) ∋ A` has
only `R⊃ₙᵢ`, whose premise is a REGULAR sequent — and the clean query
does not survive that release, because a clean row for `A :: Ω ⇒ B` need
not exist even when no clean row for `Ω ⇒ A ⊃ B` does. Putting the
antecedent into the context can introduce a `◯` whose body is the goal,
which is precisely the configuration `not_clean_of_clo_circ` forbids.

**What I did NOT settle.** The obvious repair is to have `cirr` carry
the parent's `D ⋫ (Ω →g ◯C)` alongside the clean query, so that
`R⊃ₙᵢ`'s premise can go to the PLAIN regular mode via `gbuInv9`. Whether
that is sound depends on a question I have not answered: is
`◯(◯p ⊃ p)` PLL-valid? If it is, then `⊢ ◯(◯p ⊃ p)` must be derivable,
the only applicable rule at `[] ⇒g ◯(◯p⊃p)` is `R◯`, its premise
`[] →g ◯p ⊃ p` is invalid, and **`Gbu◯` is incomplete** — a much sharper
finding than S3, and the one worth settling next. Semantic attempts to
refute `◯(◯p⊃p)` all collapsed (if `b ⊩ ◯p` then some `Rm`-successor
forces `p` and hence `◯p ⊃ p` by monotonicity; if `b ⊮ ◯p` the
implication tends to hold vacuously at `b` itself), which is evidence
FOR validity, but it is evidence, not a proof, and it is recorded here
as OPEN.

Residues now: **(S1) `BigAnte`** — still a genuine open obligation;
**(S3) `CleanReg`** — false, kept in the source only so the shape of the
obligation stays visible.

## 2026-08-30l — `◯(◯p ⊃ p)` is NOT valid; FRJV drove the countermodel

The question left OPEN in §k is closed, NEGATIVELY, and I got it wrong
twice over first.

**Matthew's argument.** If `◯(◯p ⊃ p)` were a theorem then so would be
its substitution instance at `p := ⊥`,

    ◯(◯⊥ ⊃ ⊥)  =  ◯¬◯⊥  =  q5  =  ρ7

and ρ7 is provably distinct from `⊤` in the ρ-order.

**The verdict was already in the repository.** `PLLND.RNC.rnc_ref_1_5`
(`wip/rncCert.lean:32`) kernel-checks `¬ ConfluentU.DerivU [q1] q5` on

    ⟨3, ≤ = [(1,0),(2,0),(2,1)], Rm = [(1,0)], Fal = {0}, V = ∅⟩,  w = 2

— a chain `w₂ ≤ w₁ ≤ w₀` with `w₀` fallible and one non-reflexive modal
edge `w₁ ⊳ w₀`. The standing rule (memory: RNC certificate lookup) is to
DECODE AND LOOK UP before searching. I did not. I asserted a semantic
hunch instead, recorded it as "evidence for validity", and it was wrong.
Second error, same turn: told to get a countermodel I hand-built a
Kripke structure by transcribing that certificate, which is not the
calculus finding anything. Matthew: "don't just construct a countermodel
from thin air. Drive FRJ◯ to find it."

**Driven.** `provableV_Gcc : ProvableV (◯(◯p ⊃ p))`, three steps, each
forced by the rule set, compiled first try:

| | rule | result | tag |
|---|---|---|---|
| 1 | `Ax^I`, then `⋈^At_F` | `◯p ⇒ p` | `blocked` |
| 2 | `⊃∉` with an EMPTY moveable zone | `∅ ; ∅ → ◯p ⊃ p` | — |
| 3 | `⋈^◯` | `∅ ⇒ ◯(◯p ⊃ p)` | `barren` |

Step 1 is the fallible atomic join, which keeps the whole modal zone —
the extracted world reaches `p` only through a fallible successor, which
is exactly why `◯p ⊃ p` fails there. Step 2's side condition
`¬ Cl(Θ) ∋ ◯p` is met by taking `Θ = ∅`: the antecedent is closed by the
PREMISE's context, not by the moveable zone. Step 3 must be the JOIN and
not `◯∈`, because step 1's tag is `blocked` and `not_clean_of_clo_circ`
forbids `◯∈` there. The dirty tag is the whole content of the cell.

Then `soundnessV` gives `not_pll_Gcc : ¬ PLL (◯(◯p ⊃ p))`, and
`modR_countermodel` gives `countermodel_Gcc : ∃ K, Countermodel K Gcc`
— the model EXTRACTED from the derivation, not transcribed into it. All
`[propext, Quot.sound]`, `#guard_msgs`-pinned; whole repo builds.

**Consequence for Gbu◯.** The incompleteness I feared in §k does not
arise: `⊢ ◯(◯p ⊃ p)` is not an obligation, so `R◯`'s irregular premise
is not refuted by that cell. The repair direction for (S3) is therefore
back on the table — have `cirr` carry the parent's `D ⋫ (Ω →g ◯C)`
alongside the clean query, so `R⊃ₙᵢ`'s premise can go to the PLAIN
regular mode via `gbuInv9`. That is the next thing to try.

## 2026-08-30m — S3 re-framed; four of its five cases discharged

**FRJV sweep, partial: no incompleteness found.** 205/462 cells run,
every banked `⊬` cell among them HIT, zero MISS. `tools/frjv-sweep-check.py`
(new, registered in `TOOLS.md` §3) closes the "compare externally" gap in
`sweepMain`'s docstring: it extracts the banked `⊬` cells from `RNDB/`
— `sepEntry`/`nleEntry`/`frjCertEntry`/`escEntry`, each a kernel-checked
`¬ Deriv [ρi] ρj`, so PLL-level — and joins them against the sweep. A
MISS on a banked cell is an incompleteness candidate; a HIT on a banked
`⊢` cell is a soundness alarm. Neither has appeared.

**S3: the approach was wrong, not just the statement.** I kept trying to
patch the search around a false hypothesis. `CleanReg` is false and
cannot be discharged; what makes the false nodes go away is an
INVARIANT, not a supply. The clean mode is entered from
`(irr, Ω, ◯C)` by `R◯ᵢ`, so it can carry the parent's
`D ⋫ (Ω →g ◯C)` — and the `◯p ⊃ p` cell that refutes `CleanReg` sits
under `(irr, ∅, ◯(◯p ⊃ p))`, which IS refutable (`provableV_Gcc`), so
that node is unreachable on a saturated database.

Two new results carry it:

* **`gbu_of_clo`** (`[propext]`) — `Cl(Ψ) ∋ C` implies both `Ψ ⇒g C` and
  `Ψ →g C`, stated over any supercontext so `R⊃ₙᵢ` can extend it. `Clo`
  has introduction clauses only and `Gbu◯` has a rule for each, so this
  part of the obligation needs no database at all.
* **`evalI_circ_and1/_and2/_imp/_circ`** — the `◯`-goal refutation lifts
  along the clean mode's own rules. Both `FRJVi` rules that conclude a
  `◯` goal cooperate: `◯∉` because `∧R`/`⊃∈`/`◯∈` keep the tag and
  `Covers` has a clause for each, and `Ax^I◯` because `classForce` is a
  homomorphism for exactly those connectives — the antecedent's value in
  the `⊃` case coming from `clo_classForce`.

**Four of the five `cirr` rules therefore maintain the invariant.** The
residue is one rule:

| rule | premise | lifts? |
|---|---|---|
| `R∧ᵢ` | `Cᵢ` | ✓ `evalI_circ_and1/2` |
| `R∨ᵢ` | `Cᵢ`, into `irr` | ✓ nothing needed |
| `R⊃ᵢ` | `B` | ✓ `evalI_circ_imp` |
| `R◯ᵢ` | `Z` | ✓ `evalI_circ_circ` |
| **`R⊃ₙᵢ`** | `B` at `A :: Ω`, REGULAR | **✗** |

`R⊃ₙᵢ` needs `D ▷ (A,Ω ⇒g B) ⟹ D ▷ (Ω →g ◯(A ⊃ B))`. `gbuInv9` gets as
far as `D ▷ (Ω →g A ⊃ B)`; the missing step is from there to the modal
goal. `◯∉` would need a CLEAN REGULAR row for `A ⊃ B`, which an
irregular one does not give, and `⊃∈` propagates its premise's tag —
dirty here, because the premise carries a `◯`-antecedent
(`not_clean_of_clo_circ`).

Semantically the step is unproblematic: a world refuting `A ⊃ B` sits
above a fresh barren root that also refutes it (forcing is monotone
upward), and a barren root discharges every `tag_cone` obligation
vacuously. So what FRJV lacks is a way to introduce a fresh barren root
below an existing refutation while keeping a chosen `Ĝ`-context — the
regular-side analogue of what `⋈^◯` does modally. That is a CALCULUS
proposal, not a search fix, and it is now the live question for FRJV
completeness. Not implemented: changing a rule's form is Matthew's call,
and this one needs its own soundness case (the fresh root must force the
kept context, which is exactly the `Λ*` obligation).

## 2026-08-30n — S3 without amending the calculus: carry the PLAIN query

Matthew: "is there ANY other way to deal with `R⊃ₙᵢ` without amending
the original calculus?" There is, and it needs no new lemma at all for
that rule.

**The clean mode should carry `¬ D ▷ (Ω ⇒g C)`, not `¬ D ▷ᶜ (Ω ⇒g C)`.**
The plain query is strictly stronger (`evalR_of_evalRC`), so nothing is
lost — and `R⊃ₙᵢ`'s REGULAR premise then gets its own (BSr1) directly
from a lemma proved back in the IPC layer:

    gbuInv6 :  D ▷ (A,Ω ⇒g B)  →  D ▷ (Ω ⇒g A ⊃ B)

No new rule, no changed rule, no supply. Checking the rest, the plain
query propagates through every `cirr` rule by an existing inversion —
`gbuInv2` at `R∧ᵢ`, `gbuInv5` at `R⊃ᵢ`, `gbuInv6` at `R⊃ₙᵢ`; the prime
and `∨` cases close by contradiction via `refutedCleanly_at`/`_or` —
with ONE exception: `R◯ᵢ`, which needs

    D ▷ (Ω ⇒g Z)  →  D ▷ (Ω ⇒g ◯Z)

i.e. Lemma 9 clause 12. That clause is REFUTED in general
(`rcirc_not_invertible`) — **but its counterexample is `Gtc` with
`Ψ = {◯p}`, a context CARRYING a `◯`**, and the clean mode's contexts
are `Ω ⊆ Ĝ_at ∪ Ĝ_imp`, `◯`-free. The counterexample does not reach the
case that is needed. So the residue is the restricted clause:

**(★) `Ω ⊆ Ĝ_at ∪ Ĝ_imp`, every antecedent of `Ω`'s implications
refuted, `◯Z ∈ Sf^R(G)`: `D ▷ (Ω ⇒g Z)` ⟹ `D ▷ (Ω ⇒g ◯Z)`.**

and since `refutedCleanly_circIn` already lifts a CLEAN row through
`◯∈`, (★) follows from

**(★★) under the same hypotheses, `D ▷ (Ω ⇒g Z)` ⟹ `D ▷ᶜ (Ω ⇒g Z)`**

— on a critical `◯`-free context with dead implications, every
refutation can be taken CLEAN. Plausible for the right reason: the
suppliers available there are `refutedCleanly_at`, `refutedCleanly_or`
and the shape lifts, and every one of them concludes at `barren`.

So the whole of S3 now rests on ONE database lemma, provable or
refutable without touching a rule. The amendment I proposed in §m (a
fresh-barren-root rule) is NOT needed unless (★★) turns out false.

Sweep meanwhile: 205+/462 cells, every banked ⊬ cell HIT, zero MISS.

## 2026-08-31a — (★★) REFUTED; and the sweep finished with SIX misses

### (★★) is false

`not_starstar` (`wip/gbu_weakening.lean`, `[propext, Quot.sound]`).
Instance: `G = ◯p ⊃ p`, `Ω = ∅`, `Z = ◯p ⊃ p`.

* The hypotheses hold trivially — `∅` is critical, `◯`-free, and has no
  implications at all, so the `Υ` condition is vacuous.
* `∅ ⇒ ◯p ⊃ p` IS refutable: `⋈^At_F` then `⊃∈` (`evalR_imp_self`).
* It is NOT cleanly refutable (`not_refutedCleanly_imp_self`): `⊃∈`
  propagates its premise's tag, and the premise's context closes `◯p`,
  which `not_clean_of_clo_circ` makes dirty. The `chain` escape —
  pledging the GOAL — is closed by `tag_cone`: the modal successor `◯p`
  supplies forces `p`, hence forces `◯p ⊃ p`, so it cannot be a proper
  cone member of a `chain (◯p ⊃ p)` root.

The `⊃` case is exactly where an induction proving (★★) would leave its
own hypotheses, since `⊃∈` hands the sub-derivation the context `A :: Ω`.
Refute-first found it in the first place I looked.

### (★) survives, and the reduction was the error

Reducing (★) to (★★) through `refutedCleanly_circIn` was too LOSSY: it
demanded a CLEAN row where (★) needs only a row. At the (★★)
counterexample (★) is not even in scope (`◯(◯p ⊃ p) ∉ Sf^R(◯p ⊃ p)`),
and at the `G` where it is — `Gcc = ◯(◯p ⊃ p)` — its conclusion holds
outright, by `provableV_Gcc`. The corrected target is

**(★′) `D ▷ (Ω ⇒g Z)` ⟹ `D ▷ (Ω →g Z)`** over a critical `◯`-free
context with dead implications,

after which `gbuSuccCirc` (`⋈^◯`, which concludes at `barren`) gives
`D ▷ (Ω ⇒g ◯Z)` with no cleanliness demand. (★′) holds at the (★★)
counterexample by `⊃∉` with an empty moveable zone — step 2 of
`provableV_Gcc`.

### The sweep finished: SIX candidate incompleteness witnesses

462/462 cells. 280 banked `⊬` cells; **274 HIT, 6 MISS**:

    ρ12 ⊬ ρ18    ρ13 ⊬ ρ18    ρ19 ⊬ ρ18
    ρ20 ⊬ ρ12    ρ20 ⊬ ρ13    ρ20 ⊬ ρ18

This CORRECTS the interim reports in §m and §n, which said zero misses —
the misses are concentrated late in the matrix and the partial runs had
not reached them.

These are not budget artefacts. Every one reports `r=8` against
`rounds=12` with `lamCapped=false dbCapped=false`, i.e. the saturation
reached a FIXPOINT before the round cap; re-run at `maxRS/IS=20000` the
first still misses at `r=8`. A higher-budget pass (rounds=30, lamCap=60)
is running.

Five of the six target ρ18 = `((◯¬◯⊥ ∨ ¬¬◯⊥) ⊃ (◯⊥ ∨ ¬◯⊥)) ∨
(◯¬◯⊥ ∨ ¬¬◯⊥)` — a DISJUNCTION — and three have ρ20 = `q8 ⊃ q7` as
source. A disjunctive goal is refuted by `⋈^∨`, so the shape to
interrogate first is the `∨`-join's side conditions.

Standing caveat (TOOLS.md): a MISS is not-found-within-bound, never a
verdict. But a converged saturation with no binding cap is much stronger
evidence than a timeout, and six of them clustered on one target is a
pattern, not noise. **The working assumption that FRJV is complete is no
longer safe**, and these six cells are the place to settle it.

## 2026-08-31b — the ∨-join hypothesis was WRONG; two true theorems, no explanation yet

I proposed that the six misses come from `⋈^∨`'s irregular premises.
**The sweep's own data refutes that**, and I should have looked before
building: `VCELL 1 9 HIT` and `VCELL 1 18 HIT` — FRJV refutes both
`q9 = ◯¬◯⊥ ∨ ¬¬◯⊥` and `ρ18` from `⊤`. My step "`⋈^∨` needs an
irregular refutation of each disjunct" is false: the disjunct condition
is `RefAt`, which is deliberately RELAXED (that is what "`RefAt`-relaxed
disjunct conditions" means in the rule's own docstring), so a disjunct
need not be any premise's `rhs`.

Two theorems came out of the attempt. They are TRUE and pinned, and they
do not explain the misses:

* **`not_clean_imp_self`** — `◯Z ⊃ Z` has no cleanly tagged regular
  refutation, for ANY `Z`. `⊃∈` propagates its premise's tag and the
  premise's context closes `◯Z`; the `chain` escape (pledging the goal)
  is closed by `tag_cone`, since the successor `◯Z` supplies forces `Z`
  and hence forces `◯Z ⊃ Z`. This generalises
  `not_refutedCleanly_imp_self` off the atom.
* **`no_irregular_circ_imp_self`** — `◯(◯Z ⊃ Z)` has no irregular
  refutation at all. Only `◯∉` and `Ax^I◯` conclude a `◯` goal; `◯∉`
  needs the clean row the previous theorem forbids, and `Ax^I◯` needs
  `classForce ats (◯Z ⊃ Z) = false`, impossible because `◯` is
  transparent to `classForce` and the body is the classical tautology
  `¬x ∨ x`.

Both `[propext, Quot.sound]`. `q5 = ρ7 = ◯¬◯⊥` is this shape at `Z := ⊥`,
so `ρ7` is irregularly irrefutable — a real structural fact about FRJV,
just not the one that explains the sweep.

**What the data actually says.** The six banked misses are

    (12,18) (13,18) (19,18) (20,12) (20,13) (20,18)

Four target ρ18, three have ρ20 as source — but `⊤ ⊃ ρ18` HITs, and each
of ρ12, ρ13, ρ19, ρ20 hits 15–18 other targets. So neither the goal
shape nor the source alone discriminates: it is the PAIR. The next step
is data, not another hypothesis — `lake exe frjvrun cell 12 18` dumps
the saturated database's regular rows for one miss, and that is running.

## 2026-08-31c — (★) resolved by refutation of the specification it served

Directive: "now go back to proving (★)".  (★) is not provable-or-refutable
as posed, because it is not needed and because the clause it was meant to
repair is itself false.  Two results, both in `wip/gbu_search_circ.lean`,
both `[propext, Quot.sound]`.

**1. (★) is unnecessary.**  It arose only in the redesign of the `cirr`
mode that carries the plain regular query, at `R◯ᵢ`.  But `rcircI`'s
premise is IRREGULAR, and the `irr` mode accepts it directly — the query
transfers by the already-proved

    gbuSuccCirc :  D ▷ (Ω →g Z)  ⟹  D ▷ (Ω ⇒g ◯Z)

whose contrapositive IS (BSr1) for the premise.  Recorded as

    cirr_circ_to_irr :  Ω ⊆ Ĝ_at ∪ Ĝ_imp → ◯Z ∈ Sf^R(G) →
      (∀ A ⊃ B ∈ Ω, D ▷ (Ω →g A)) → ¬ D ▷ (Ω ⇒g ◯Z) →
      UnrefutedBelow G D Ω Z

With `R⊃ₙᵢ` closed by `gbuInv6` (§2026-08-31a), the `cirr` mode needs
neither (S3) nor (★).

**2. The `irr` clause of `SearchOkO` is FALSE**, at a cell neither mode
touches: `G = Ω-goal = Gcc = ◯(◯p ⊃ p)`, `Ω = ∅`.  Both sides of the
irregular duality are empty.

* `not_evalI_Gcc : ¬ EvalI (FDerivable G) Ω Gcc` — for EVERY `G` and
  EVERY `Ω`, from `no_irregular_circ_imp_self` (§2026-08-31b).
* `not_gbuIC_Gcc : ¬ Nonempty (GbuIC G [] Gcc)` — and this is FORCED:
  `soundIC` gives the irregular judgment the same semantic reading as
  the regular one, `∀w. w ⊩ Ψ → w ⊩ C`, and `Gcc` is refuted by the
  model `GccWitness` extracts (`countermodel_Gcc`).
* hence `not_searchOkO_irr : ¬ SearchOkO Gcc (FDerivable Gcc) (.irr, [], Gcc)`
* hence `residues_unsatisfiable` : for any decidability suppliers,
  `¬ (BigAnte Gcc D ∧ CleanReg Gcc D)`.  The residues are not open —
  they are jointly unsatisfiable, so no discharge of (S1)/(S3) and no
  repair of `cirr` can make `searchO` non-vacuous for modal `G`.

The `∨` case of the regular mode makes this reachable rather than an
artefact of the ∀-statement: it picks a disjunct by testing
`D ▷ (Ω →g Cᵢ)`, and by `not_evalI_Gcc` that test can NEVER succeed at
`Cᵢ = ◯(◯Z ⊃ Z)`, so the search commits to such a disjunct
unconditionally, whatever is available on the right.

**Diagnosis.**  The fault is on the FRJV side: an incompleteness of the
IRREGULAR judgment.  `⊬ ◯(◯Z ⊃ Z)`, yet FRJV has no irregular refutation
of it, because `◯∉` demands a clean regular row for `◯Z ⊃ Z` and
`not_clean_imp_self` forbids one.

**Calculus proposal, for review — NOT implemented.**  A fresh barren
root below an existing refutation, keeping a chosen `Ĝ`-context:

        Γ ⇒ C          Θ ⊆ Ĝ,   Θ ⊆ Cl(Γ)
    ─────────────────────────────────────────  (R^bar)
                    Θ → C

i.e. `◯∉` with the cleanliness DEMAND replaced by the CONSTRUCTION of a
clean root.  Soundness obligation: the fresh root forces `Θ`, refutes
`C`, and has modal cone `{root}`.  The third conjunct is the one to
screen first — `◯` refutation at the new root quantifies over the whole
upper cone, not just the root.

## 2026-08-31d — FRJW opens; see `docs/frjw-plan.md`

New campaign, new branch `frjw-dev`. The plan document is
`docs/frjw-plan.md` and it is self-contained: what FRJW is (FRJV plus
`Lift`, minus `⊃∉`), why, what is already machine-checked, and stages
W1–W6 with their obligations. Read that, not this file, to start.

Terminology fixed here: an object of `FRJVr`/`FRJVi` is a **disproof**,
regular or irregular. "Proof" is reserved for the provability calculi
— Gbu◯, LaxND, G4c, SC. `ProvableV G` reads the wrong way round: it
means *G has an FRJV disproof*.

Retired, do not inherit: `searchO`, `BigAnte`, `CleanReg`
(`residues_unsatisfiable`).

## 2026-08-31e — route change: Gbu◯ completeness via LJF◯ focalisation

FRJW W1–W4 are DONE and pushed on `frjw-dev` (family + conservativity +
fresh soundness `soundnessW` + the duality-gap witness at `◯(◯p ⊃ p)`),
with the pre-W5 check `wip/gbu_ndrules.lean`: SC's `laxL` is a derived
rule of Gbu◯ in both judgments; `laxR` over an irregular premise is
`rcirc`/`rcircI` verbatim; `laxR` at the regular judgment is OPEN and
is focalization-shaped (sticks at `randR`/`rimpI` polarity, resp.
`limpLI`'s size condition).

Matthew's decision: do NOT pursue completeness through the FRJ
database/search route (old W5/W6) — previous attempts kept failing
there.  Go via **LJF◯ focalisation**: `bridge_iff` in `LJF/OBridge.lean`
(already on `frjw-dev`; the calculus map's "unmerged t1 branch" note was
stale and is corrected) gives `LaxND ↔ LJF◯`; the new work is a
structural translation `T : LJF◯ → Gbu◯`, then
`gbuC_complete : Nonempty (LaxND [] φ) → ProvableGbuC (ofPLL φ)`.

The full amended plan — chain, judgment map, risk register R1–R3
(antecedent hyper-focus at `LFoc.impL`; `limpLI`'s size condition;
`Sf`/`Clo` plumbing), stages F1–F4, and what stands down — is the
"Route change" section of `docs/frjw-plan.md`.  Read that to continue.

## 2026-08-31f — F4 PROVED: Gbu◯ is complete in itself

    gbuC_complete : Nonempty (LaxND [] φ) → ProvableGbuC (ofPLL φ)

Sorry-free, `#guard_msgs`-pinned **[propext, Quot.sound]** (choice-free),
in `wip/gbu_ljfo.lean`; support/transport in
`wip/gbu_ljfo_support.lean` / `wip/gbu_ljfo_transport.lean`.  Route:
`bridge_iff` (LJF◯ focalisation) → `tInv` (mode-generic CPS translation
LJF◯ → Gbu◯; the `Kit` two-mode architecture, forced by two
kernel-checked screens: `GbuIC` non-monotone, no modus ponens) →
`nf_negOfO`.  The licenced `|◯C|` adaptation of `GbuIC.limpLI` is
consumed at exactly one site (`irrKit.impOpen`).  Full stage record
appended to the "Route change" section of `docs/frjw-plan.md`.

## 2026-08-31g — exclusion banked; FRJW engine live

Gbu◯/FRJW duality: the exclusion half is banked both ways
(`wip/gbu_frjw_exclusion.lean`, [propext, Quot.sound]).  The W-engine
exists: `FRJ/Search/OpsW.lean` (`wOps` = `vOps` − ⊃∉ + Lift), register
entry `Engines.frjwRefute`, TOOLS.md row; smoke-validated on the Gcc
gap cell (irregular row via Lift where FRJV provably has none).  The
open target is the dichotomy `decideGbuW : ∀ G, ProvableGbuC G ⊕
DisprovableW G` — plan and ordered next steps in the "FRJW completeness
thread" section of `docs/frjw-plan.md`.

## 2026-09-01h — searchW complete: the Gbu◯/FRJW cell dichotomy is PROVED

`searchW` (wip/gbu_frjw_search.lean) is sorry-free and pinned
[propext, Quot.sound], with the root corollary `dichotomyW :
DisprovableW G ⊕' GbuRC G [] G` over any saturated database with
deciders.  The day's arc: RefAt-relaxed barren (J2) on ⋈^◯ (Matthew-
approved calculus change; soundnessW re-proved, Classical.choice-
free); the (antecedent, goal) pair-V chase measure; the kept-chain
manufactures; the goal-set invariant; and the closure by TOTALITY
(every Sf^R-form refutable-or-derivable at a critical cell, De Morgan
duality of RefAt vs the intro rules).  Architecture + innovation
exposition: docs/searchw-architecture.md.  Remaining for decideGbuW:
the concrete saturated database per G (engine-fixpoint obligation).

## 2026-09-01 (evening) — closure stage: decideGbuW modulo DBClosed

Main thread per Matthew's directive (disproof attempts backgrounded,
proofs frontal).  `wip/gbu_frjw_closure.lean`, all pinned
`[propext, Quot.sound]` or lighter, frjw-dev @ d449957:

* T-A (kept-chain dominance) PROVED, with parameter growth.
* T-B monotonicity PROVED for all 21 FRJW rules (barren/fallible/
  promise joins, the ⊃∈ᵢ second-zone split, maximal-Θ Lift/◯∉).
* Universe wellformedness: goalWr/goalWi/tagWr (+ banked wfR/wfI).
* The assembly: WRow (derivation-carrying rows), scan deciders,
  DBClosed (21-clause closedness contract over stored sequents),
  choice-free skolemisation (findSub/IrrPick/RegPick), the T-C
  induction tCr/tCi, and
  `decideGbuW_of_dbClosed : (db) → DBClosed G db → ProvableGbuC G ⊕' DisprovableW G`.

OPEN: the constructor of (db, DBClosed) per G — saturation +
join extensionality (∀-n clauses reduce to nodup sublists) +
finite-universe termination.  A2/A3 attackers running in background.
Also: the Calculus Ledger artifact reverted to its 31-Aug state and its
source checked into git (docs/pll-calculus-ledger.html); `#cf_search`
(choice-free lemma search) added to Meta/Audit, TOOLS.md §5.

## 2026-09-01 (late evening) — GOAL CLOSED: decideGbuW for every PLL formula

`wip/gbu_frjw_saturate.lean` (frjw-dev @ a97787b), all sorry-free,
choice-free, [propext, Quot.sound], #guard_msgs-pinned:
closureDB G + closureDB_closed (the saturated closed database, per G,
by canonical-key saturation with a pigeonhole over the finite
wellformed universe); decideGbuW G : ProvableGbuC G ⊕' DisprovableW G;
the simultaneous completeness pair frjw_complete / gbuw_complete; the
semantic crown provableGbuC_iff_pll / disprovableW_iff_not_pll; and
decidePLL G : Decidable (PLL G).  Full project build green.
Compaction owed (Matthew): strip the vestigial searchW invariant and
the T-B _mono scaffolding; consider fusing the manufacture layers.
A2/A3 attackers (engine-side, still-open targets) run in background.

## 2026-09-02 — compaction stages 1–2 (frjw-dev); stage 3 proposed

Stage 1: searchW goal-set invariant stripped (consumed nowhere), the
nine T-B `_mono` defs archived in place.  Stage 2: the corner's chase
apparatus stripped — totality makes it redundant; `decRP` dropped from
searchW/dichotomyW/decideGbuW_of; orphans removed.  Search file
1189 → 939 lines; pins byte-identical; full build green; smoke cells
re-run PASS.  Every retirement carries its supersession table in
docs/frjw-compaction.md (no re-opened constraints).  STAGE 3 PROPOSED,
awaiting Matthew: retire the pair-V measure (V is never pushed; revert
to wgC = (unclosed, tpC, seqSize)).  An Opus plan for the recursion
explainer + reusable-tactic survey is in flight.
Later 2026-09-02: `decideGbuWData G : GbuRC G [] G ⊕ (Σ' t Γ, FRJWr G t Γ G)`
(Matthew's bare-calculi form, both sides as derivation objects) added
in wip/gbu_frjw_saturate.lean, pinned [propext, Quot.sound]; smoke
cells atom/unit exercise it.  Stage-3 dry run (retire the pair-V
measure) compiles at 852 lines in scratch, awaiting Matthew's go.

## 2026-09-02 (mid-morning) — compaction stage 3 landed; stage 4 = the explanation

Matthew: "Continue to stage 3 and once that's done, get the Opus
agent to rerun the presentation plan: this is a feed in to stage 4 as
explaining the proof strategy is key."  Stage 3 executed: the pair-V
measure retired, `searchW` back on `wgC = (unclosed, tpC, seqSize)`
with `wgLt_wf`; search file 939 → 852 (1189 → 852 overall, −28%);
wip chain rebuilt by explicit target, pins unchanged, smoke cells
PASS; supersession table in docs/frjw-compaction.md (no re-opened
constraints); architecture doc §2/§4 annotated.  The Opus plan
(docs/frjw-recursion-explainer-plan.md, written against stage 1) is
being rerun against this HEAD as the stage-4 brief: explain the proof
strategy, with the inversion-lemma bank presented as STRATEGY (rule by
rule, proved once) and its uniform consumption in `searchW` as the
tactic-shaped part (decide a store query; positive side absurd by
"the store would have had a row").

## 2026-09-02 (late morning) — the C-items land while the stage-4 brief is written

Matthew: "Do C.3, C.7 and C.6 while Opus runs."  C.3 (`d633a37`):
`Focus`/`focusCtx`, `clo_focus`, `forall_cons`, `Focus.lt1`/`lt2` in
`wip/gbu_frjw_search.lean`, 852 → 737; every left rule now "focus,
cover, descend, apply".  C.7 (`60aee6d`, Opus subagent): `stepAll` as
`(emitters G db).flatten`, one `sub_stepAll` for nineteen `Or.inl`
chains, `wip/gbu_frjw_saturate.lean` 2531 → 2434.  Both: chain rebuilt
by explicit target, pins unchanged, smoke 7/7 PASS, pushed to frjw-dev.
Table in docs/frjw-compaction.md ("The C-items").  C.6 (closure T-C
closers) in flight with a second subagent.
Later: C.6 landed (`1fbdef7`, closure 1804 → 1803, but the `mutual`
block 226 → 183 and `wSubsumes_trans` 21 → 0 inside it); the stage-4
plan arrived (Opus, against `aa13537`; 1913 lines; first version
archived under docs/archive/); its §C.10 dead-declaration sweep done
(search 737 → 725).  Core now 4962 lines.  STAGE 4 = the explanation:
Part E of the plan is the spine (seven items, E.iii "how the two
calculi meet: the inversion-lemma bank as a table" first).  The plan
rejects a `first`-over-the-bank tactic and `byDecNeg` with reasons.

## 2026-09-02 (afternoon) — stage 4 delivered: the explainer, the traces, the complexity comparison

Matthew's six comments on the brief (motive to be explained; B.3
proof-state trace preferred over B.2, then E.iii, E.iv; the search
state correlated with the proof state on two concrete runs, a proof
and a disproof; "cell" to be defined; the calculi presented first; as
much detail as possible; a complexity comparison with the IPC paper
and the extra `◯` components).  Delivered, all against `b2f2525`:

* **docs/frjw-explainer.md** (≈ 2400 lines): §1 the two calculi
  (`Gbu◯` 24 rules, `FRJW` 21 rules with the join side conditions
  tabulated, `Cl`, `≐`, tags, `Covers`, `RefAt`, `KeptChain`, the
  store, the queries, the invariant, the cell statement); §2 cells;
  §3 motives (the three of the development, and how they appear
  interactively); §4 the 22-snapshot proof-state trace of `searchW`
  by the method of docs/annotated/README.md (raw transcript at
  docs/annotated/frjw-searchW-transcript.txt); §5 the inversion bank
  (23 lemmas, 39 sites, `gbuInv5` in full); §6 the corner and
  `totalityW` (De Morgan table, the atom dilemma, the two-level
  diagram); §7 the two runs `p ⊃ ◯p` (proof) and `◯p ⊃ p` (disproof)
  plus `◯p ⊃ (◯p ∧ ◯p)`, cell by cell against the snapshots, with four
  T-C snapshots for the disproof tree
  (docs/annotated/frjw-tC-transcript.txt); §8 the comparison digest;
  §9 what is not claimed.
* **wip/frjw_trace.lean + wip/frjw_trace_out.txt** (Opus subagent,
  `8c86301`): store round by round, root scan, and the returned
  derivation/disproof printed as a tree off the term
  `decideGbuWData` returned; `roundsEq … := rfl` pins the driver's
  round decomposition to `stepNew`.  The strength law does not compute
  in eight minutes; `p ⊃ ◯p`, `◯p ⊃ p`, `◯p ⊃ (◯p ∧ ◯p)` do in 12–17 s.
* **docs/frjw-complexity-comparison.md** (Opus subagent, 904 lines):
  paper source read directly; IPC baseline at `05994d5` (3712 lines);
  the orbit at `b2f2525` 39 567 lines, ≈ 34 730 `◯`-attributable;
  split intrinsic ≈ 40% / overhead ≈ 6% (floor) / residue ≈ 41% /
  unclassified ≈ 13%; the dominant driver is that the paper's cheap §6
  completeness route is unavailable for `◯` (documented argument,
  UNCERTAIN as a formal claim).  Recommendations: archive the FRJ◯ and
  FRJV lines physically, promote the W-chain out of wip/, retire the
  corner's dead kit and `SaturateV` after checks.
* **Stale records fixed** on the comparison's findings, all verified
  before editing: `wip/gbu_circ.lean` "six new constructors" → eight;
  its ledger rows Thm 8/9/10 OPEN → CLOSED for FRJW; its "Lemma 9, 10
  clauses" → 9 (checked in frj-corr.tex: `lemma:gbuInv:1`–`:9`);
  docs/frjw-compaction.md's "nine `_mono` defs" → eleven.

Matthew (mid-session): "do the promotion when it feels right to you":
the wip/ → FRJ/ promotion is authorised at my discretion; planned
after this delivery, with the core-admission gate.

## 2026-09-02 (late afternoon) — the syntactic bridge: the crown decides LaxND provability

Matthew: "Prove the FRJ.Kripke bridge to finite_model_property next."
Statement-level check first (METHOD): the crown's `PLL` is SEMANTIC
(`∀ K : FRJ.Kripke, K.valid A`, finite rooted POSETS); the FMP's finite
models are preorders; the ≤-quotient does not preserve `◯`-forcing,
REFUTED by the four-world model `wip/quot_cm.lean` (kernel-checked,
`[propext]`: `b ≈ b'`, `b ⊨ ◯p`, no common `Rm`-successor of `b`, `b'`
forcing `p`).  Route taken instead: syntactic soundness of `Gbu◯` for
natural deduction, `laxOfR`/`laxOfI : GbuRC/GbuIC G Γ C → LaxND (Γ.map
toPLL) (toPLL C)` (`wip/gbu_laxnd.lean`, 24 cases, compiled first
time), then (`wip/gbu_frjw_laxnd.lean`) `laxND_of_PLL`,
`PLL_iff_laxND : PLL (ofPLL φ) ↔ Nonempty (LaxND [] φ)`,
`finite_poset_model_property`, and `decideLaxND : Decidable (Nonempty
(LaxND [] φ))`, ALL `[propext, Quot.sound]`.  So the crown decides
natural-deduction provability choice-free, PLL has the finite POSET
model property (stronger than `finite_model_property`), and
`laxND_of_provableGbuC` is the syntactic partner of the LJF◯ route's
`gbuC_complete` (Matthew's condition for that route's publishability).
Both new modules are in the `wipshared` globs; they import
`wip.gbu_circ`/`wip.gbu_frjw_saturate` and move with the promotion.
Explainer §10.  Also this afternoon: notation ruling (Ξ for the FRJW
stable zone, `docs/notation.md`), and the promotion+rename subagent
redirected to leave the LJF◯ route in wip/ (core = 13 files + the
hoisted `Transport`).

## 2026-09-02 (evening) — promotion landed: the chain is core, the register applied, the residue packed

Matthew: "do the promotion when it feels right to you"; "promote the
core, which I think excludes LJF◯ route to GBUW completeness"; "we need
to pack up the residue, left in wip I suppose; compilation is tricky
when files move".

* **Promotion** (subagent's commit, cherry-picked): fourteen modules
  `wip/gbu*.lean` → `FRJ/Gbu/{Base, DB, Search, Measure, Circ,
  Transport, W/Dichotomy, W/DB, W/CircDB, W/Corner, W/Search,
  W/Closure, W/Exclusion, W/Saturate}.lean`; `transportRC`/`transportIC`
  hoisted out of the LJF◯ support into `FRJ/Gbu/Transport.lean`;
  `W/Exclusion`'s stray import of the LJF◯ route removed
  (`pll_of_provableGbuC` was in `gbu_circ` all along).  Then the two
  bridge modules moved by hand: `FRJ/Gbu/LaxND.lean`,
  `FRJ/Gbu/W/LaxND.lean`.  New lakefile library `FRJGbu` (sixteen
  modules, explicit list: the `"FRJ.Gbu.*"` glob fails with "bad
  imports" on v4.31.0, recorded not diagnosed) in `defaultTargets`, so
  a bare `lake build` now verifies the chain.  Closure of the crown:
  36 modules, no `wip.`, no `LJF.`.  LJF◯ route stays in `wip/`.
* **The Greek rename** (subagent's second commit): `St Th stab th Lam
  → Ξ Θ Ξs Θs Λ`, 3194 occurrences across the W family and
  `FRJ/Gbu/`, no proof text changed.  Three residues FOR MATTHEW'S
  REVIEW, recorded in `docs/notation.md`: `ThLam → ΘΛ` (compound zone,
  not in the table); `Fin`-indexed families in `W/Corner`, `W/Closure`,
  `W/Saturate` read `Ξ`/`Θ` where the register wants `Ξs`/`Θs` (not
  mechanical, a by-hand pass if wanted); six V-family named arguments
  in `FRJ/SoundW.lean` keep the Roman label `(th := Θs)`.
* **Verification**: bare `lake build` green (8718 jobs); the nine
  residual wip modules green by explicit name (8603 jobs); 131 pin
  lines of the sixteen moved files byte-identical to the originals at
  `0a4d8f3`; smoke 7/7 PASS (dated block in
  `wip/decidepll_smoke_out.txt`); `frjw_trace.lean unit tree` prints;
  V-family diff empty.
* **Record**: `docs/frjw-compaction.md` "Promotion" (table, closure,
  supersession check: none re-opened; the "build wip by explicit
  name" discipline LAPSES for the chain and STANDS for the residue);
  `docs/calculus-map.md` now has a `FRJW` section with the crown's
  statements and the syntactic bridge, and the `Gbu◯` section's file
  list updated; `wip/README-gbu-residue.md` is the packed residue (per
  file: what, status, build command, importers); file-map notes at the
  head of `docs/frjw-explainer.md` and `docs/searchw-architecture.md`
  (anchors stay hash-pinned at `b2f2525`).
* **Not done**: the register sweep of the rest of the repository
  (Matthew: the Greek/Roman mix occurs elsewhere); the deferred
  compaction items (archive FRJ◯/FRJV physically, retire the corner's
  dead kit and `SaturateV`, `W/Exclusion` namespace).  Each needs its
  supersession check first.
* **Ruling** (Matthew, after the report): "The notation is fine as it
  is.  It's never perfect but now it's good."  The three residues are
  accepted as they stand; no family rename pass.  Recorded in
  `docs/notation.md`.

## 2026-09-02 (evening, later) — the practical decider campaign opens: A2 REFUTED by design; the output layer designed

Matthew: item 3 of the campaign list is outstanding; "I meant the
untrusted but efficient engine and checker.  We already have something
similar since early PLL efforts"; "Go ahead with the A2 probe"; then
the correction "design design design rather than brute force.  Do not
use the ρ-tables to check new designs.  Inappropriate.  We'll rewrite
all the CLAUDE and AGENTS files to make this behaviour less rigid";
and the output request: "for a proof, a TM proof term and its Lax
type … for a countermodel, a nicely formatted svg of the countermodel,
minimised and also generated from the calculus (an easy switch …).
can you delegate this design to Opus please and wire in when the
untrusted engine arrives."

* **The correction, applied.**  A 19-cell sweep of the wscreen corpus
  had been launched; stopped after five trivial cells, discarded.
  Memory `design-not-brute-force` records the rule: derive the answer
  or the witness from the rule's structure, check ONE designed cell,
  never feed ρ-cells to a new design.
* **A2 REFUTED** (`docs/a2-arity.md`).  The restriction `Θ^⊃/Υ` of
  `⋈^At` and `RefAt.ups` admit an implication `pⱼ ⊃ q` into a join
  conclusion only when some premise has goal `pⱼ`; one goal per
  premise; so `Gₙ := (⋀ⱼ (pⱼ ⊃ q)) ⊃ q` needs an n-ary join at the
  root.  Checked on the designed cells n = 2, 3, 4 with
  `tools/A2Probe.lean` (`lake exe a2probe`; gate watched failing with
  `--dropjoins=1`): at every bound k < n the k-bounded store has an
  unsubsumed arity-(k+1) `⋈At` row and no root disproof; the root
  appears exactly at k = n; the n = 2 store at k = 2 is closed under
  all arities (full check).  A fact about F&F's own `⋈^At`, not the
  `◯` extension.  With `jmax = 3` the engine cannot refute `G₄`.
  Side findings: the engine at `jmax = pmax = k` and the verified
  k-bounded saturation subsume each other on these cells (A3 gap
  empty there); the verified emitters are far too slow to be an
  engine (299 keys in 149 s vs 26 rows in 2 rounds).
* **What replaces A2** (OPEN, designed): (B1) same-goal premises are
  redundant, so join arity ≤ number of distinct irregular goals ≤
  |Sf^R G|; (B2) promise arity ≤ |⋃Ξ^◯|.  Each to be tested on one
  designed cell, then proved; they make the checker's join clauses a
  G-dependent clique enumeration.
* **Output layer designed** (Opus subagent, cherry-picked as
  `docs/decider-outputs-design.md`, 1015 lines): "TM proof term" =
  `PLLND.Tm` (`LaxLogic/PLLTerms.lean`, `val`/`bind`, printer
  `Tm.pretty`), lax type = the term's index, so agreement with the
  checked formula is definitional; blocking gap: every route into `Tm`
  is `Nonempty`-valued because `LaxND.iden` carries `Prop`
  membership; fix `varOfMem` + `ndToTm : LaxND Γ φ → Tm Γ φ`
  (compiled in scratch, `[propext]`, 1–2 h).  Countermodels:
  `modR → tabOf → Tab.minimise` exist; minimisation
  untrusted-but-checked by `Kripke.decForce`; no bisimulation
  quotient (the ≤-quotient is refuted, `wip/quot_cm.lean`); SVG by
  hoisting `tools/Cert.lean`'s `Tab` renderer, not `PLLDiagram`;
  switch `--view=min|calc|both` default `min`, `both` = two files.
  The layer attaches to the decider's RESULT type, so it can be built
  now against `decideGbuWData` and switched to the fast route later.
  Six decisions for Matthew in its §5; effort 17–26 h for the layer.
* **Not verified by the agent**: whether the two views ever differ on
  a reachable cell (its batch produced nothing in 15 min); the arity
  claim (taken from my brief; now `docs/a2-arity.md`).

## 2026-09-02 (night) — the B1/B2 designed cells: B1 survives, B2 refuted and corrected to B2′

Matthew: "Do the B1 and B2 designed cells next"; and on `⊕'` in the
explainer: answered, `decideGbuW`'s sides are `Prop`s so `⊕'` (`PSum`)
is forced; the `⊕` form is `decideGbuWData` (bare derivations).

The join conclusion contexts are pure list functions of the family,
so a designed cell is an explicit family decided by the kernel, no
saturation: `wip/b1b2_cells.lean` (in `wipshared`), ten cells and two
controls, all `decide`, pins `[propext, Quot.sound]`.
* **B1** (a premise sharing another's goal is redundant): SURVIVES.
  Barren `⋈^At` with goals c₁, c₁, c₂ and the kept chain through
  `RefAt.imp`: dropping either duplicate subsumes; the control
  (dropping the unique-goal premise) fails and loses exactly the kept
  `c₂ ⊃ w`.  The same family under a promise world in the promise
  `⋈^At`, modal part live: both drops subsume.
* **B2** (promise family cut to a hitting set for `⋃Ξ^◯`): REFUTED
  by design before the cell, then by the cell: `restrictC` keeps
  `◯Y ∈ ⋂Θ^◯` only with a witness world, and the hitting set may drop
  it (`b2_naive_refuted`, lost formula `◯m₂`).
* **B2′** (hitting set for the modal formulas of `⋃Ξ^◯` and the
  witnessed part of `⋂Θ^◯`, so arity ≤ |Ĝ^◯|): SURVIVES its cell.
Record in `docs/a2-arity.md` §5.  Next: the general lemmas (B1),
(B2′) about `WSubsumes` and the join contexts, then `checkClosed`'s
join clauses as a distinct-goal clique enumeration.

## 2026-09-02 (late night) — B1 and B2′ PROVED as general lemmas; the output-layer decisions taken

Matthew: "Prove the general B1 and B2′ lemmas next", with three
questions answered in the reply (why decidability survives unbounded
arity: finiteness of the canonical universe plus closure, no search;
`Gbu◯` is G3-style with contraction absorbed, not G4-contraction-free;
the L⊃ loop is cut by `totalityW`'s structural pass with `reccall`
paid by `unclosed`), and on `⊕'`: forced for `decideGbuW` (both sides
`Prop`), the `⊕` form is `decideGbuWData`.

* **`wip/b1b2_lemmas.lean`** (in `wipshared`), all pins
  `[propext, Quot.sound]`: under a reindexing `e` of the irregular
  family that is injective off the dropped index, surjective onto the
  rest and goal-covering, the six conclusion-context functions
  (`ctxAt`, `ctxOr`, `joinCtxAtF`, `joinCtxOrF`, `joinCtxAtP`,
  `joinCtxOrP`) are monotone (`*_sub`) and the side conditions
  transfer (`j1_comp` … `j6_comp`); `b1_joinAt` packages the
  duplicated-goal drop with `Fin.succAbove`; `b1_joinAt_subsumes`,
  `b1_joinAtP_subsumes` give the `WSubsumes` forms.  B2′: under a
  reindexing of the promise family hitting every witnessed modal
  formula of `⋃Ξ^◯ ++ ⋂Θ^◯`, `joinCtxAtP_cut`, `joinCtxOrP_cut`,
  `j5_cut`–`j7_cut`, `b2_joinAtP_subsumes`.  Proof = aggregate
  monotonicity + the (J1) cover (`cover_of_j1` via the constructive
  `exists_or_forall`) + `keptOf_mono` (from `keptOf_saturated` and
  `refAt_mono`).  One choice leak found and removed: Mathlib's
  `Fin.succAbove_ne` carries `Classical.choice`; `succAbove_ne'` is a
  hand proof over values.
* **Decisions taken** on `docs/decider-outputs-design.md` (recorded
  there): D1 `Tm`; D2 `ndToTm` (his remark about a direct route from
  the `⊕` decider answered: a direct `GbuRC → Tm` is the 24-case copy
  of `laxOfR` with term formers; `ndToTm` reuses it); D3
  untrusted-but-checked; D4 hoist and extend `tools/Cert.lean`'s
  renderer; D5 `Tools/Decide.lean`, `lean_exe pll`, `#decide`; D6 as
  recommended.  SVG convention amended: arrowheads on both relations,
  `≤` dashed, `Rm` solid (a subrelation, a filling-in).
* **Next**: the checker-level corollary (join clauses of `DBClosed`
  reduce to distinct-goal, witness-minimal families, via the
  reindexing pack of `W/Saturate.lean`), then `checkClosed`.

## 2026-09-02 (night, later) — the pre-build checks for `checkClosed`: READY TO BUILD

Matthew `/goal`: "complete the checks in preparation for the build;
report when ready to build".  Record: `docs/checkclosed-checks.md`.

* **Statement to build**: `DBClosedDG` (join clauses over irregular
  families with pairwise distinct goals and promise families of size
  ≤ |dedupF (gCirc G)|), `dbClosed_of_dg : DBClosedDG → DBClosed`,
  `checkClosed : Bool` with `checkClosed_sound`, `decideGbuW_of_check`.
  The full contract stays the consumer's interface: `tCr`/`tCi`
  instantiate the join clauses at the derivation's own arity (with
  duplicate goals) and `impInI`/`axIC` at the derivation's own Λ/`ats`.
* **All 21 clauses classified**: eleven are store-polynomial scans;
  `impInI` (2^|Θ|) and `axIC` (2^|gAt|) are G-exponential and
  intrinsic (rows with different Λ are `WSubsumes`-incomparable;
  `vacZoneA` not monotone in `ats`); the eight join clauses reduce by
  B1/B2′ to arity ≤ |Sf^R| and promise arity ≤ |Ĝ^◯|.  After the
  reductions the checker is store-polynomial, G-exponential: the
  class of the universe itself.
* **The one gap found**: `joinCirc` carries the RefAt-RELAXED (J2)
  (essential: the corner discharges it with certificates,
  `Corner.lean:205–215`), and the proved B1 assumes the strict one.  A
  2-cycle refutation (`x` owes link `L`, `L` owes `x`) cannot be
  written because `Cl` sees an implication only through its
  consequent, so certificates descend in formula size: B1 holds there
  by size induction, PLAUSIBLE, not proved (build item 1); the shape
  is kernel-decided in `wip/b1b2_cells.lean` (`b1_relaxed_dropA/B`:
  strict (J2) false, relaxed true, both drops subsume).
* **A3 finding**: the engine's `⋈^◯` fires with the strict guard
  lifted by `.ups` (`OpsW.lean:292`); an engine store can miss relaxed
  instances and fail the check.  Repair = `refAtB` guard in the engine
  (build item 6).
* **Build plan** (§6 of the record): six items, 33–54 h un-corrected;
  gate watch for the checker = delete one join-built row from a closed
  store and see `false`.

## 2026-09-02 (night, last) — `checkClosed` BUILT: the practical decider certifies engine stores

Matthew `/goal`: "build it."  The six items of `docs/checkclosed-checks.md`
§6 are built (status table in its new §8), sorry-free, pins
`[propext, Quot.sound]` throughout.  The statement:

    checkClosed G db = true  →  DBClosed G db                          (dbClosed_of_check)
    checkClosed G db = true  →  ProvableGbuC G ⊕' DisprovableW G       (decideGbuW_of_check)

* **Files** (all `wip/`, registered in `lakefile.toml`, build by name):
  `b1b2_relaxed.lean` (B1 for the relaxed `joinCirc`, by formula-size
  induction; Opus), `b1b2_hitting.lean` (`hittingCut`, B2′; Opus),
  `dbclosed_dg.lean` (`Shape.toDistinct`, `DBClosedDG`,
  `dbClosed_of_dg`), `check_scan.lean` (thirteen `chkX` + soundness;
  Opus), `check_join.lean` (eight join checks over `famsDG`/`pfams`
  with `findSub`, soundness by the S5 reindexing pack),
  `check_closed.lean` (`checkClosed`, `checkClosed_sound`,
  `dbClosed_of_check`, `decideGbuW_of_check`, `rowsOfDBO`,
  `engineRows`, `decideByEngine`).
* **A3 repaired** (`FRJ/Search/OpsW.lean`): `mkJoinCircRelaxedW` fires
  `⋈^◯` under the RefAt-relaxed (J2) when the strict guard fails
  (`relaxedJ2B` / `relaxedJ2_of_B`), wired into `wOps.mkJoinBarren`;
  `⋈At`/`⋈∨` stay strict, matching their clauses.  No change to any
  rule's form.
* **Gate watched failing** (`lake exe checkprobe`, `tools/CheckProbe.lean`,
  output `wip/checkprobe_out.txt`): 20 cells (the `wscreen` set + `G₂`,
  `G₃`), engine at `jmax 3, pmax 2`: every store certified, every
  decision agrees with the G4c oracle (0 ALARM, 0 FLAG); deleting the
  join-built rows → `false` on all 14 stores that have them; deleting
  the first row → `false` on 20/20.  Cells whose arity cap was binding
  (`caps=jmax,pmax`) still certify — the B1/B2′ corollary doing its
  job.  `checkClosed` runs under a millisecond on these stores; the
  engine ≤ 2 s.
* **Choice-leak lesson, again**: `simp`/`simpa` proofs under this import
  set pull `Classical.choice` (four times in `check_join.lean`); term
  proofs throughout.  Mathlib's `Fin.succAbove_ne` leaks; hand proof
  `succAbove_ne'`.
* **Not done**: promotion of the `wip/` files to `FRJ/Gbu/W/Arity.lean`
  + `Check.lean`; the output layer (`ndToTm`, countermodel SVGs,
  docs/decider-outputs-design.md) is next; larger cells than the
  twenty are an empirical question (a FLAG is never a verdict).

## 2026-09-03 (morning) — the output layer BUILT: `lake exe pll` with proof terms, minimised countermodels, SVGs

Matthew `/goal`: "build the output layer ndToTm the minimised counter
model and the SVG displays".  Every BUILD item of
`docs/decider-outputs-design.md` §5's output layer is in (status table
in its new §8), wired to the engine + verified checker, so the tool is
fast.

* **`varOfMem` + `ndToTm`** (`LaxLogic/PLLTerms.lean`, appended,
  `#guard_msgs`-pinned `[propext]`): the computable Curry–Howard
  direction; `iden h ↦ .var (varOfMem h)` at the first occurrence.
* **`tools/Svg.lean`** (`PLLSvg.svgOfTab`): the shared renderer, hoisted
  from `FrjCert.toSvg` (left in place for ρ-certificates) and extended
  per Matthew's convention: `≤` Hasse DASHED grey, `Rm` (every
  non-reflexive pair) SOLID blue and offset, arrowheads on both,
  longest-chain layering, filled node + `⊥` = fallible, root red,
  atom labels with a full-forced-set hover, caption block, white
  background.
* **`tools/Decide.lean`** (`lean_exe pll`, lib `DecideTools`): parser →
  `FRJ.Arity.decideDataByEngine` (new, `wip/check_closed.lean`,
  `[propext, Quot.sound]`: engine store → `checkClosed` →
  `decideOfStore`) → `Answer φ`/`answerOf` (the §4.4 seam).  PROVED:
  `Tm` term printed and emitted as a re-elaboration snippet (`tmSrc`
  with named implicits; `--check-term` = the frjcert two-pass guard).
  REFUTED: raw + minimised `Tab`, SVG per `--view=min|calc|both`, and a
  kernel certificate two-pass checked BY DEFAULT.  Exit codes
  0/1/2/3 = checked / Lean-rejected defect / parse error /
  not-closed-within-bound (frontier, never a verdict).
* **`tools/DecideCmd.lean`**: `#decide φ to "out.svg" [view …]`,
  modelled on `#draw`; interpreted engine, for small formulas.
* **Evidence**: `◯p ⊃ p` REFUTED with a CHECKED certificate
  (`[propext, Quot.sound]` guarded); `◯◯p ⊃ ◯p` PROVED with the
  design's own worked term `(λ. (let val• := #0 in #0))`, snippet
  axiom-FREE; the strength law `(p ⊃ ◯q) ⊃ (◯p ⊃ ◯q)` — > 8 min as a
  proof object — PROVED in 301 ms; ten further cells all with known
  verdicts.  §7.4 MEASURED: the views differ on `◯(p∨q) ⊃ ◯p∨◯q`
  (7 → 3 worlds) and `◯p ∨ ¬◯p` (3 → 2).
* **Gates watched failing**: certificate with the formula swapped to
  provable `p ⊃ p` → Lean REJECTS (decide disproves); term snippet
  with the type index altered → elaborator REJECTS.  Both exit 1.
* **Deferred**: named-variable printer (`Tm.pretty` stays de Bruijn),
  `--normalize` (the strength term shows the un-normalised cut redex;
  `Tm.normalize` exists), the external-trace `reconstruct` layer.

## 2026-09-03 (afternoon) — the import diet, the pin ratchet, and the 99-cell batch

Matthew ran `lake exe pll "◯p ⊃ p"` from a CLI and hit two defects of
the output layer: the whole of Mathlib building first, and the tool then
sitting silently on `checking … (pass 1)`.  Both measured and fixed;
record in `docs/decider-outputs-design.md` §9.

* **A — `--check` is now OPT-IN** (revising D6).  The verdict is already
  certified in-process (`checkClosed` runs; `checkClosed_sound` /
  `decideGbuW_of_check` are compiled theorems); the two-pass re-check
  validates the emitted FILE, which matters before banking a cell, not
  on every run.  **B — checking spawns `lean` directly**, inheriting
  `LEAN_PATH`, instead of re-entering Lake (measured: 10.85 s per pass
  warm, 8.2 s of it Lake overhead, for 1.8 s of Lean work).
* **C — the import diet.**  `FRJ/Basic.lean` carried a blanket
  `import Mathlib` and `LaxLogic/PLLFormula.lean` an
  `import Mathlib.Tactic`; every FRJ/LaxLogic consumer inherited the
  library.  `FRJ.Basic` now needs **Batteries only** (its every `Finset`
  mention is a comment saying Finset was AVOIDED for `Classical.choice`);
  `PLLFormula` is Mathlib-free, its legacy `Set`-valued island split to
  `LaxLogic/PLLSubformulaSet.lean` (used nowhere else in the
  development).  New `Meta/Tactics.lean` (the tactic bundle, one
  auditable line per tactic) and `Meta/Portable.lean` (`Fin.succAbove`,
  `exists_succAbove_eq`, `succ_injective`, `succAbove_right_injective`,
  `List.mem_sublists`, `sublistsLen`, `mem_sublistsLen` — proved
  locally, choice-free).
  **Mathlib 8169 → 1309 modules (100% → 16%)**; CategoryTheory,
  MeasureTheory, NumberTheory gone entirely.
  **STOPPED at 16% on Matthew's ruling** — `Mathlib.Init` alone is 1307,
  so the rest is all-or-nothing and would need `Set` out of `PLLKripke`
  (379 sites).  The policy is about the RUNTIME CLOSURE, not a ban:
  `PLLFinsetKit` took `import Mathlib` straight back, being outside it.
* **The pin ratchet** (a pin may LOSE axioms, never gain them):
  **36 pins weakened** `[propext, Quot.sound]` → `[propext]`
  (`Quot.sound` came from Mathlib simp lemmas, not the mathematics), and
  **three candidate updates REFUSED** — two `sorryAx` (broken proofs
  after a lemma went missing) and one `Classical.choice` from a `simp`
  in my own new `Meta/Portable.lean`, which would have landed inside
  `checkClosed_sound`.
* **SVG + printer** (Matthew's requests): `≤` cover edges carrying `Rm`
  are drawn as the `Rm` arrow ONLY, default on
  (`SvgOpts.elideCoveredRi`); `Tm` printing moved into the tool with
  `λ'` for the monadic binder — `bind t u` prints `((λ'. u) t)`,
  dropping `let val•` (the blob is U+2022).  Dropping the `PLLRun`
  import also cut 25 modules from the closure.
* **The 99-cell batch** (`batch/`, Matthew's spec: graded ◯/⊃
  complexity, ∨ and ∧ throughout, 0/1/2 variables, 10 s each, checks
  off): **57 PROVED, 40 REFUTED, 2 undecided**; 80 SVGs, 97 `.lean`
  certificates kept for a later batch check.  It found TWO defects:
  (i) 16 cells `NOT CLOSED` at any budget — diagnosed as **all 21
  clauses passing and `nodup` failing** (the engine dedupes by
  subsumption, leaving equal sequents), fixed by `dedupRows`;
  (ii) a **100× regression I introduced** — the first `sublistsLen`
  filtered `2^|l|` sublists per call, taking
  `(◯p ∧ ◯q) ⊃ ◯(p ∧ q)` from 1442 ms to >120 s, restored to 1453 ms by
  the direct recursion.  **Method point: substituting a local definition
  for a Mathlib one is a PERFORMANCE change as well as a proof
  obligation; only a timed corpus catches it.**
* **Not done**: engine efficiency (untouched; the 2 undecided cells and
  the 8.2 s worst case are its frontier), `Set` out of `PLLKripke`,
  named-variable printer, `--normalize`.

## 2026-09-06 (evening) — HALT: the uniform-interpolation search for PLL paused at Matthew's instruction (19:20)

**The instruction.**  "I think this is a good place to pause the search
for UI.  Four or five kinda independent attempts, serious, building tens
of thousands of lines, and repairs are ongoing while the tower gets ever
more complex and higher.  We'll just bank the results and lick our
wounds, if there are any.  And perhaps this task is not even ours to take
on, it is Rosalie Iemhoff's.  So this is an instruction to HALT, tidy up
your work before you stop completely but no more builds."  The five
WP12d modules were already built (exit 0, 71 s); nothing was built after
it.

**Where route (B) stands, banked.**  The record is
`docs/ui-ljfo-clause-table.md` §4.7–4.34 (§4.34 is the halt), the
blueprint `docs/ui-routeB-blueprint.md`/`.html`, the per-package records
`docs/n4-*.md` and `docs/pq*.md`, all on `frjw-dev`.

* PROVED, `[propext, Classical.choice, Quot.sound]` unless stated:
  soundness of the interpolant pair for LJF◯; unconditional cofinality
  at the processing phase (`LJF/OFuelPCofinal.lean`, the 25-minute
  family `LJF/OFuelPFam.lean`); N3 both ways; N4 on ◯-free stations
  (`n4_circFree_uncond`, by transport from `uniform_interpolation_IPC`);
  N5 relative to N4; N6: uniform interpolation for PLL at IPC formulas
  outright (`ipc_ui_routeB`, agreeing with Pitts, `routeB_agrees_IPC`),
  and for PLL relative to N4 alone (`pll_ui_of_stabilisationAll`).
  The loop-checked recursions: `QBound` (`interpQ` terminates, the
  measure `κ·W + ν`), the easy halves of `PQEquiv`, fuel monotonicity of
  `interpP`/`interpG`/`interpR`; the pair recursion `interpR`: literal
  stabilisation at EVERY station (`rBound`, choice-free), soundness,
  `pll_ui_R`, the processing phase of its family at every record, record
  monotonicity, set-equal weakening; the repaired reduction
  `pll_ui_R_escW`; a one-world semantics for LJF◯ with soundness
  (`no_inv_of_model`, the first refutation oracle for `Inv`).
* REFUTED (kernel-checked): the per-station reset; the naive
  per-fuel induction hypotheses for `PQHard`, both halves; the
  formula-level escapes (unsuitable, §4.33); `SatE2RD` (§4.34, a
  statement fault); the station-growth repair `(grow)` (§4.34).
* OPEN: N4 for PLL, i.e. `StabilisationAllP`; equivalently `PQHard`
  (route through `interpQ`) or `SatE2RW` + `SatA2RW` (route through
  `interpR`), with the p-free binder crossing `EscBindOpenR` the named
  missing clause of the escape design.  Uniform interpolation for PLL
  itself: OPEN, in neither direction, as it has been throughout.

**If the search is ever resumed** (not scheduled; Matthew's call):
§4.34's assessment proposes carrying the recording-site interpolants on
the left of the obligations (`RecCtx`), which removes the escape and the
crossing on the ∃p side on paper; the ∀p side at a cut record with a
foreign goal is the untested case.  Two designed cells are named there.
Nothing of this is built.  The alternative recorded by the WP12d run is
to give up the localised loop for a budgeted layered bisimulation (the
Visser template, memory `visser-amalgamation-template`).

**Housekeeping left as is.**  `lakefile.toml`'s `wipshared` list carries
every `wip/ui_routeB_*` module; the interpF drafts and the `_probe/`
harnesses were never retired; `LaxBlueprint/` untouched by this campaign;
the structural refounding of `OFuelPFam` (§4.20) remains a design.  The
agent worktree `agent-a5401eae81cb0a74d` is merged (691623b) and left in
place per the standing rule.
## 2026-09-11 — QLL/CLP: the CLP draft mechanised in two passes (branch `lax-obligations`, worktree `review-pr16`)

The draft is Fairtlough–Mendler–Walton, "First-order Lax Logic as a framework
for CLP" (10 Sep 1997, unpublished).  Plan and review:
`docs/qll-clp-review.md` (§0 the `Rm` critique, §1 value to CLP theory, §2
implementation, §3 the application, §4 the plan with its status).

- PROVED, `◯`-free pass: Lloyd / van Emden–Kowalski for Horn programs
  (`Herbrand`, `HerbrandFix`); Thm 7.5 at worlds 0, 1 (`HerbrandLLP`); proof
  trees with constraint leaves, `Θ ⊢ total(p) ⊃ S`, Table 2, Thm 9.4, Cor 9.8
  (`CLPCore`, `CLPOper`); world 2 as the least model over the constraint
  relations, both directions (`HerbrandCLP.world2_free`).
- PROVED, `◯` pass: Thm 6.3, Lemmas 8.3/8.4, Thm 9.7, Thm 6.8 (arbitrary
  tables, refinement through instances), Prop 6.6 first half, Cor 9.8 by the
  draft's route (`CLPAbstract`); Lemma 7.2 and Thm 7.5 for `i = 0, 1, 2` on the
  four-world frame (`HerbrandCLP`).  All `[propext]` / `[propext, Quot.sound]`.
- REFUTED: modelling `◯` with `Rm = Ri` (`ModalRelation`: such models validate
  `(◯A ⊃ ◯B) ⊃ ◯(A ⊃ B)`, which QLL does not prove); `HFrame` now carries its
  own modal relation.
- Built and run: `CLPEngine` (SLD search whose answers carry proof trees checked
  by a proved-sound checker; certified ℚ solver with witness and Farkas
  certificates); Examples 6.1 and 9.5 run by the engine *inside the kernel*
  (`CLPExamples`); `CLPBench` (not imported): adders to 449 clauses, mortgage,
  scheduling.  Draft artefacts found: Example 2.1's figures (see the plan doc).
- REFUTED: the draft's Prop 6.6, second half (`HerbrandCLP.p66_refuted`,
  one-world countermodel); true with the table's constraints lax-true
  (`p66_with_lax`).
- Built: abstract proofs as let-flattened λ̄c terms, accepted by `certify`
  (`CLPCertify`); the direct reading of Fig. 3 is refused (`notInferable`).
  Small terms only: `Kit.freshFor` doubles name length per nested binder, and
  `certify` on a 3-bit adder's term exhausted memory (38 GB, killed).  Do not
  run `certify` on deep terms until `freshFor` is made linear (task flagged).
- Wolfram: `scripts/clp-wolfram.sh` runs `LaxLogic/QLL/CLPWolfram.lean`
  against the bridge `~/Lean/mathematica-in-lean` (same toolchain and mathlib
  commit, put on `LEAN_PATH`, not a Lake dependency).  Wolfram is an untrusted
  solver and optimiser; its answers are checked by `certifyVerdict` /
  `lowerBoundCert`.  `TOOLS.md` (not on this branch) owes an entry for the
  script at merge.  Fourier–Motzkin now refuses an elimination step that would
  exceed its row cap before building it (a designed cell had driven it to 24 GB).
- NOT BUILT: stage 1 (Gentzen system); Def 6.5 as formulas.
- Evening: `docs/qll-clp-writeup.md` rewritten (14 sections): how constraints
  are solved, the mapping to Jaffar–Maher's transition system and Theorem 6.1,
  the abstraction/refinement reading, why two (then four) Herbrand worlds,
  every example recomputable by hand and grouped by domain and technique, and
  a table of the unsimplified constraints with causes and en-route remedies
  (none implemented).  `docs/qll-clp-pruning-and-cut.md`: research note on
  CLP pruning vs Prolog's cut (quiet pruning, left-zero monoids); no
  implementation, by instruction.
- `LaxLogic/QLL/BodyCirc.lean` (new, not imported by `QLL.lean`), answering
  Matthew's question whether `◯` should be allowed in clause bodies: with a
  PLAIN head a body `◯` is strictly stronger (it discharges a constraint) —
  `body_circ_to_plain` PROVED, converse REFUTED by a two-world countermodel;
  with a MODAL head the two forms are interderivable (`clause3`/`clause4`,
  first-order `fo_I_to_II`/`fo_II_to_I`, and with `◯` under an existential,
  `fo_ex_I_to_II`/`fo_ex_II_to_I`, the shape a clause body actually has), so
  a body `◯` buys nothing in
  an abstract program.  `circ_circ_iff`: `◯◯A ⊣⊢ ◯A`, so `◯`-depth cannot
  layer — that needs a family of modalities.  Worked first-order program
  (`exQ`, kernel-run) shows constraints firing indirectly through a matching
  head, with the indirect clause's table entry `⊤`: no extra constraint term
  and no relaxation.
- The inclusion lemma (`BodyCirc`, [propext]): `AProof.entries` lists the
  table entries `(w, t̃, z)` a derivation summons; `entries a ⊆ entries a'`
  gives `π₁|a'|_T ⊢ π₁|a|_T` for every table (`ext_prv_of_entries_subset`),
  equal entry sets give `⊣⊢`.  This is the abstract-level preference between
  derivations that differ only in how they prove `◯S`: intensional content
  = the entries, everything else is identified by the monad laws.
- `LaxLogic/QLL/HeadFlatten.lean` (new, not imported): variable-only heads
  lose nothing given equality — `∀y. S y ⊃ P(f y)` and its Clark flattening
  `∀x. (∃y. x = f y ∧ S y) ⊃ P x` are interderivable, one direction from
  reflexivity, the other from substitutivity in `P`; the same two axioms
  suffice for a `◯P(f y)` head (`◯E` lifts substitutivity).  Native to the
  ◯-free fragment; the constraint framework's contribution is that `=` is a
  constraint solved in the domain.  We have no Herbrand equality solver, so
  constructor heads are logically available and computationally not.
- CORRECTION (Matthew): `◯(P₁ ∧ P₂) ⊣⊢ ◯P₁ ∧ ◯P₂` does NOT "handle"
  groupings under extraction — on the left one constraint may relate both
  witnesses, on the right not.  Mechanised in `BodyCirc`: `circ_and_split`/
  `circ_and_join` (provability), `dstr`/`dup` (the two realiser maps),
  `dstr_dup` (identity up to ⊣⊢), `not_dup_dstr` (REFUTED: the round trip
  turns `(⊤, ⋆)` into `(⊤ ∧ ⊥, ⋆)`); `AProof.ext_andC`: Fig. 3's `∧◯` is the
  double strength, so cross-subgoal constraints live only in the table.
- `LaxLogic/QLL/CLPMachine.lean` (new, not imported): SLD and SLD◯ in ONE
  format — states are partial proof trees (`PTree`/`ATree`, open leaves =
  the goal list), a step expands one leaf (`Expand`/`ExpandA`, identical
  rule shapes, `cstr` ↦ `top`).  PROVED: every SLD step projects to a
  Table 2 `Step` (`SLDStep.goal_step`); typing preserved, closed tree is a
  `CProof`; Theorem 9.4 as a run invariant `c ⊣⊢ c₀ ∧ total q`
  (`SLDSteps.store`); soundness wrt QLL for both machines (`SLDSteps.prv`,
  `SLDCSteps.prv`); forward simulation SLD ⟹ SLD◯ under `toA`
  (`Expand.toA`, `SLDSteps.toA`, heads not constraints).
- Later the same evening, also PROVED in `CLPMachine`: LIFTING — a Table 2
  step from a tree's goal list is an expansion of that tree (`Step.lift`),
  and runs lift (`Steps.lift`); with `SLDSteps.goal` this is the run-level
  correspondence Table 2 ⟷ SLD on single goals.  THE SWITCHING LEMMA —
  `ExpandAt` indexes the expanded leaf; expansions at different leaves
  commute without pruning (`ExpandAt.diamond`), stores equal up to ⊣⊢.
  Pruning put back: for `ok` closed under provable weakening (satisfiability
  is; the implemented `satOK` is NOT, being incomplete on nonlinear stores),
  pruned runs are exactly the unpruned runs whose final store passes `ok`
  (`SLDSteps.noPrune_iff`) — pruning changes which prefixes are explored,
  never which trees are reachable with an acceptable store.  Still OPEN:
  SLD◯ ⟹ SLD under toA for `ok := ⊤`; completeness (typed tree ⟹ run);
  the Herbrand corollaries.
- 2026-09-13: THE PAPER, as a standalone Verso document (Matthew's choice,
  local build authorised): `CLPPaper/` (root `Paper.lean`, twelve sections
  under `Sections/`), `CLPPaperMain.lean`, `[[lean_lib]] CLPPaper` in
  `lakefile.toml` (NOT in defaultTargets), rendered by
  `scripts/clp-paper-render.sh` into `_out/clp-paper/{html-single,html-multi}` (superseded 2026-09-14: `scripts/clp-paper.sh`, see below)
  and served over HTTP (never file://).  Modelled on `LaxPaper/`; every
  theorem node carries `(lean := "…")`, 110 names verified; builds in ~20 s
  on top of the built library, renders in ~30 s.  `BodyCirc`, `HeadFlatten`,
  `CLPMachine` are now imported by `LaxLogic/QLL.lean` so `lake build` covers
  them and the paper can import them.
- 2026-09-13 (later): the disjunct decoration `A ∨ ◯B` BUILT in `BodyCirc.lean`
  and in the paper (§ "Decorating a disjunct" of `Sections/Modality.lean`,
  eight nodes `mod_disj_*`): `◯(A ∨ ◯B) ⊣⊢ ◯(A ∨ B)`, `A ∨ B ⊢ A ∨ ◯B`, the
  converse REFUTED (`not_prv_or_circ_to_or`, two-world model `m2`),
  `AProof.ext_orL/orR` (rfl), `AProof.ext_top_of_pure` (all summoned entries
  `⊤` ⟹ extracts `⊤`), `AProof.once_of_pure` (every other answer entails it: a
  sound `once`), and the kernel-run instance `exD` (`Q(t) ⊂ R(t) ∨ ∃s. B(s) ∧
  t ≥ s+2`, `R` free): two answers `⊤` and `s ≥ 5 ∧ z ≥ s+2`, `extD_top`,
  `onceD`.  The correction to the earlier pending note: what makes a branch
  free is `⊤` table entries, not "summons no entries".  Still stated, not
  built: `◯(∧Γ ⊃ M)` and `¬◯B`.
- PDF of the paper (NOT committed; `_out/` is gitignored; superseded 2026-09-14 by `scripts/clp-paper.sh`): `scripts/clp-paper-pdf.sh`
  renders with `--with-tex`, patches Verso's `main.tex` (DejaVu Sans Mono from
  TeX Live instead of the system font it asks for, DejaVu Sans as glyph
  fallback for `◯ ℚ ⊨ ⊫ ⋃ ⋂ ⋁ ⊬`, A4) and runs `xelatex` three times: 39 pages,
  0 missing glyphs.  The TeX backend prints each node's statement only (no
  Lean name, no status chip); the browser route (`print.html` = html-single
  plus a print stylesheet, printed by headless Brave) keeps the node panels
  with code and status but is 87 pages / 9.5 MB and Brave never exits on its
  own (run it under `gtimeout`).


## 2026-09-14 — the paper workflow: vanilla Verso, PDF with the Lean statements, the `verso-paper` skill

Matthew, after seeing the first PDF: links in my replies resolve in my
worktree and are dead for him; the blueprint genre is for the one document
GitHub Pages serves; a standalone paper about finished work should be vanilla
Verso, with a printable PDF that carries every Lean statement, an HTML
companion, and conventional-notation transcriptions next to the Lean.  Done:

- `CLPPaper/` converted to vanilla `VersoManual` (56cf4fb): each result is
  prose → `` $$`math` `` → `{docstring Name +allowMissing}`, which prints the
  declaration's signature and docstring from the compiled library in HTML
  **and** TeX (the blueprint nodes' code never reached TeX).  One `{docstring}`
  per name per document; `scripts/blueprint-to-vanilla.py` did the node
  rewrite, `scripts/lean-to-math.py` the first transcription pass.
- Build: `scripts/clp-paper.sh [--serve]` → `docs/clp-paper/{html-single,
  html-multi,tex}` + `docs/clp-paper.pdf`, both gitignored (built artefacts;
  the source and scripts are what is pushed).  Generic:
  `scripts/verso-paper.sh <lib> <Main> <out> <pdf>` and
  `scripts/verso-tex-pdf.sh <texdir> <pdf>` (Verso asks for a system font a
  Mac lacks: DejaVu from TeX Live by file name, per-glyph fallback, A4,
  breakable verbatim; expect `tex errors: 0`, `missing glyphs: 0`).
  Replaces `clp-paper-render.sh` and `clp-paper-pdf.sh`.
- The process: `docs/verso-paper-workflow.md`; the skill:
  `.claude/skills/verso-paper/SKILL.md` (parameters: genre, engine, outputs,
  code included/linked, transcription, branch, output paths, delivery).
- Delivery rule from now on: push, say "pull" (fast-forward into `tphols`),
  SendUserFile the PDF; never a file link.
- OPEN on the paper itself: the content ("extremely poor atm", Matthew) —
  this round tested the process, not the prose.  Numbering of results is by
  Lean name only (no theorem counters in vanilla Verso); a document-local
  `theorem` directive with a TeX renderer is the next step if numbered
  cross-references are wanted.
- Later on 2026-09-14: `CLPPaper/Src.lean` adds two document-local roles:
  `{srcLink}`Name`` (path:line linked to GitHub at the build commit, in HTML
  and PDF via `\oldhref`) after every `{docstring}`, and
  `{buildStamp}`CLPPaper/VERSION`` (version · branch@hash[+] · build time) as
  the first line of the paper; `CLPPaper/VERSION` = 0.3, bump per delivered
  draft.  `scripts/verso-html-local.py` rewrites the one-page HTML so it
  reads from `file://` (Verso's `<base href="./">`, `find/?…` permalinks and
  `href=""` contents all became directory listings for Matthew).  The skill
  is ALSO installed at `~/.claude/skills/verso-paper/` because project skills
  are read from the main checkout's `.claude/skills/`, not from a worktree
  or another branch (`/verso-paper` was unknown in his `tphols` session and
  in mine).  Reader's flow: `git -C ~/Lean/qll-review merge --ff-only
  lax-obligations`, `lake build`, `scripts/clp-paper.sh --open`.
- Later still (2026-09-14): Matthew's standing requirement restated — the
  tool must go from the Lean sources to the paper with NO manual repair of
  output, and the mathematics must correspond to the sources.  So
  `CLPPaper/Math.lean` adds `{stmt}`Name``: the declaration's type rendered as
  display mathematics at build time (binders → quantifiers, hypotheses →
  premises, the object language `Prv/PEq/Form/Tm/Q` through a notation table,
  generic fallback, typewriter last resort; non-propositions print nothing).
  Every result is now prose → `{stmt}` → `{docstring}` → `{srcLink}`; the
  hand-written display formulas before docstrings were removed;
  `lean-to-math.py` is demoted to an authoring aid, not a build step.  Bug
  found and fixed: `generic`/`form` recursed forever on a partially applied
  `Form` constructor (SIGABRT 134 in the section build) — arity guards.

## 2026-09-15 — branch `syntax-reorg`: tagged turnstiles, and `LaxLogic/` reorganised

Matthew: "design a new syntactic approach using true argument [tag] notation
getting rid of ⊢- and ⊨- and while you do it, reorganise the directories and
files … Make sure every file compiles; use a fresh branch."  Branched from
`lax-obligations` @ bf6b462.  The record, with rejected alternatives and the
full module mapping: `docs/syntax-reorg-2026-09-15.md`.

- **Notation** (`LaxLogic/Util/Turnstile.lean`, Lean core only).  `Γ ⊢[R] A` is
  `R Γ A` with the tag a true argument (the calculus itself, possibly partially
  applied: `Γ ⊢[G4h n] C`); `⊨[R]` for semantic consequence; `⊬[R]`/`⊭[R]` are
  `¬ R Γ A` for a Prop-valued relation and `¬ Nonempty (R Γ A)` for a
  Type-valued one (LaxND).  Plain `⊢ ⊨ ⊬ ⊭` use the scope's defaults
  (`attribute [scoped turnstile_default] R`), chosen by context then formula
  type when several are open; printing drops the tag exactly when that is
  unambiguous.  Converted: `⊢-` (LaxND), `⊨-` (PLL Consequence), `⊢q` (Prv),
  `⊩q` (SetPrv, a Set context), `⊫` (QLL Consequence).  Not converted (next):
  PLL `⊩` for SetDeriv, `⊢qll p : A`, the other calculi's registration, the
  Toolkit challenge corpus's private `⊬`.  Pins: `LaxLogic/Util/TurnstileTests.lean`
  (watched one fail).  The seven search/draw commands now parse their context
  at precedence 56.
- **Layout.** 115 top-level modules moved to `PLL/{Syntax,ND,Normalisation,
  Semantics,Realisability,Sequent,G4,UI,SemUI,Search,Timing}`, `Belief/`,
  `Focusing/`, `Util/`; names = old names minus the `PLL`/`Belief` prefix;
  declaration names and namespaces unchanged.  First commit pure renames
  (git rename detection carries other branches' edits), second the import and
  path rewrite across LaxLogic/, wip/, papers, tools/, prover-toolkit/,
  scripts/, docs/ (this file excepted).  `scripts/reorg-2026-09-15.py
  --rewrite` re-applies the rewrite on any branch that merges this one.
- **Built.** Every LaxLogic module and both paper libraries, after each step.
  `LaxLogic.QLL.CLPWolfram` needs the Wolfram bridge and is compiled only by
  `scripts/clp-wolfram.sh`, as at baseline.

## 2026-09-15 (evening) — `syntax-reorg`: sequent contexts and PLL formula notation

Matthew: "build the formula category, PLL first, with sequent-style
contexts"; "Γ, A for A :: Γ is indeed conventional and convenient both
sides"; "we don't have to use ⊃ … Use a double headed arrow".  Record:
`docs/syntax-reorg-2026-09-15.md` §2.1.

- **Contexts.** `Γ, A, B ⊢ C` is `B :: A :: Γ` (list) or
  `insert B (insert A Γ)` (set), in input and in printing; `A, B ⊢ C` is
  `[A, B]`; `⊢ C` the empty context.  `LaxLogic/Util/Turnstile.lean`.
- **Formulas.** `◯A`, `A ∧ B`, `A ∨ B`, `A ↠ B`, `⊥`, scoped in `PLLND`
  (`LaxLogic/PLL/Syntax/Formula.lean`).  No quotation brackets: the same
  notation inside and outside sequents.  `∧ ∨ ⊥` are not overloaded notations
  (that broke `FinComp` and `CtxCompleteness`): a scoped macro sends them to a
  type-directed elaborator that yields the formula connective only where a
  formula is expected, and `And`/`Or`/`Bot.bot` everywhere else.
- **Precedence.** Sequent 26 (formula side and context entries 27, `↠` 27).
  Costs, all reported as errors: `P ∧ (Γ ⊢ A)` needs parentheses; `¬ Γ ⊢ A`
  is written `Γ ⊬ A`; a context without a context variable starts with an
  identifier and is ambiguous when list and set defaults are both in scope.
- **Binder guard.** The comma of `∀ x : T, …` / `∀ φ ∈ Ds, …` is not read as a
  context comma: a zero-width check before the context identifier
  (`Guard.ctxIdent`).  Without it the first build failed at
  `LaxLogic/PLL/ND/Theorems.lean:159`.
- **Candidate elaboration** runs without error recovery; with recovery a failed
  candidate became `sorry` and `⊢` was reported ambiguous (first build:
  `PLL/ND/Consequence.lean`, `QLL/Complete.lean`).
- **Library edits** (11 lines).  Parentheses around a sequent after `∧`:
  `PLL/Semantics/Completeness.lean` ×3, `QLL/Complete.lean` ×1.
  `¬ Γ ⊢ A` → `Γ ⊬ A`: `PLL/Semantics/Completeness.lean`, `QLL/Complete1.lean`,
  and `PLL/Semantics/FinComp.lean` ×4 (there after `∨`, so parenthesised).
  One `#guard_msgs` pin now prints `SC [◯A₀] A₀` (`PLL/Search/Run.lean`).
- **Built** (evening): every `LaxLogic/` module named individually (8751 jobs),
  `LaxPaper`, `CLPPaper` and the 107 baseline-compiled `wip/` modules (9165
  jobs), `scripts/clp-wolfram.sh` exit 0.  The `sorry` warnings are the eight
  pre-existing ones, in seven files.  TurnstileTests pins: the ambiguity message was watched
  failing (line wrapping) before it was fixed.
- **Next.** QLL formula notation (`◯[q]`, `◯[∀]`, `◯[∃]`, quantifiers) and
  the QLL proof-term judgement.

## 2026-09-15 (late evening) — `syntax-reorg`: QLL modalities and quantifiers

Matthew: "now do QLL: ◯[q], ◯[∀], ◯[∃] and quantifiers".  Record:
`docs/syntax-reorg-2026-09-15.md` §2.2.

- **Notation** (`LaxLogic/QLL/Notation.lean`, scoped to `LaxLogic.QLL`):
  `◯[∀] A`, `◯[∃] A`, `◯[q] A`; `∧ ∨ ↠`; `∀' A`, `∃' A` over a de Bruijn body
  (Mathlib's model-theory notation); `∀ x, A`, `∃ x, A` with `x : Tm` standing
  for `.fvar "x"`, closed by the binder.  `⊥ ⊤` in
  `LaxLogic/QLL/NotationOrder.lean`, because the QLL core imports no Mathlib.
  Active downstream of `QLL/Lc.lean` and `QLL/Deriv.lean`.
- **Printing** both ways: `Γ, ◯[∀] A ⊢ ◯[∃] A ∨ B`, `Γ ⊢ ∀' A → Γ ⊢ ∃' A`; a
  body of constructors prints with fresh names (`∀ y, ∃ z, … Tm.fvar "x"`).
- **Shared connectives.** `LaxLogic/Util/Connectives.lean` now holds `↠` and the
  type-directed `∧ ∨ ⊥ ⊤` for every development, registered by
  `attribute [scoped connective imp] Form.imp`; PLL moved onto it (pins
  unchanged).  Needed because two scoped `↠` notations are overloaded when
  both developments are open.
- **Inside `LaxLogic.QLL`**, `∀ x, b` / `∃ x, b` with one untyped binder are
  formulas only where `Form` is expected; elsewhere Lean's own (built-in
  elaborator, or `Exists fun x => b`).
- **Built:** every `LaxLogic/` module by name (8754 jobs), both papers and the
  107 baseline wip modules (9168 jobs), `scripts/clp-wolfram.sh` exit 0; two
  deliberately wrong pins watched failing.
- **Not changed.** `Surface.lean`'s `qf[…]` still uses `◯∀ ◯∃ ⊃`;
  `Form.pred` has no notation; the proof-term judgement `⊢qll` is next.

## 2026-09-15 (night) — `syntax-reorg`: the typing judgement, predicates, surface layer

Matthew: "now do the ⊢qll judgement and also the surface syntax it's ok to
change other modules.  find a good notation for predicates".  Record:
`docs/syntax-reorg-2026-09-15.md` §2.3.

- **Judgement.** `Γ ⊢ p : A` is `Derives p Γ A` (plain inside `LaxLogic.QLL`),
  `Γ, u : B ⊢ p : A` extends the context by `(u, B)`, `Γ ⊬ p : A`,
  `Γ ⊢[Derivable] p : A`.  `⊢qll` is gone.  Mechanism:
  `attribute [turnstile typing] R` in `LaxLogic/Util/Turnstile.lean`; with no
  typing judgement in play, `Γ ⊢ A : T` is still a type ascription.
- **Predicates.** `P(x, a)` is `.pred "P" [x, .fvar "a"]`, `f(t)` a function term
  where a `Tm` is expected, `P()` an atom (`LaxLogic/QLL/Notation.lean`).  An
  unbound identifier in these argument positions, and in a judgement's proof
  term or entry, is a free variable; printing is the converse.
- **Surface layer** now matches the infoview: `◯[∀]`, `↠`, `∀ x, A`, `val[∀]`,
  `let[∀]`; every bracket use, rendered-string pin, `CLPEngine.showForm` and the
  checker's error messages converted.  `qf[…]`/`qp[…]` evaluate to literal
  constructor terms; literal proof terms print `qp[…]`, literal judgements
  `qd[…]`/`qj[…]`.
- **Built:** every `LaxLogic/` module by name (8754 jobs), both papers and the
  107 baseline wip modules (9168 jobs), `scripts/clp-wolfram.sh` exit 0; two
  deliberately wrong judgement pins watched failing.
- **Left as is** (cosmetic, both parse back): `Γ ⊢ (qp[λu. u]) : A` has outer
  parentheses (Lean's parenthesizer), `qd[ ⊢ …]` has a space.
- **Matthew, mid-session:** the surface brackets may become unnecessary now
  that the term notation carries judgements; and baking our own syntax may not
  be sensible given Lean's own features.  Assessment owed in the reply.

## 2026-09-16 — the branch consolidation: four lines merged into `main`

`main` was 966 commits behind the work.  Merged, in the order predicted by
`docs/branch-map-2026-09-16.md` and on Matthew's instruction, with
`publication/core` left out:

    ci/lean-action-branch-filter   fast-forward to 1b6a763
    blueprint-dev-chapter          7762096   1 conflict  (902 files changed)
    FRJX                           5b89507   4 conflicts (the predicted unions)
    syntax-reorg                   2b67671   25 conflicts (exactly as predicted)
    post-merge repairs             b55c55e

`tooling` stays separate by Matthew's decision; `publication/core` is an archive
to extract from, not a merge.  **`main` is committed locally only, not pushed.**

**The conflict prediction was accurate as a file count, and that is its limit.**
Four defects survived a conflict-free textual merge, each a collision between two
lines that edited *different* files, so git had nothing to report:

1. A second `⊬` parser: the `NDCore.lean` union restored `Underivable` and its
   `infix:70 " ⊬ "` that `syntax-reorg` had deleted, so every underivability
   statement became a `choice` node (five modules failed).
2. Precedence: the blueprint line's new `stabCard` material writes `[] ⊬ φ`
   under `∧`, which parsed at `infix:70` but not at the framework's sequent
   precedence 26 (three sites in `CtxCompleteness.lean`, four more in `wip/boxq11.lean`).
3. `FRJX` added `FRJVi.liftI`; `FRJ/CalculusW.lean`, which `FRJX` does not
   carry, left `toWi` non-exhaustive.  `FRJWi.lift` has the same signature, so
   the missing case is forced.
4. Git carried `FRJX`'s `liftI` hunks into `FRJ/Gbu/Circ.lean` across the
   `wip/gbu_circ.lean` → `FRJ/Gbu/Circ.lean` promotion; the wip copy names the
   zone `Th`, the promoted file `Θ`, so two ported lines named an unbound `Th`.

Next time: predict with `merge-tree`, but budget a build-and-repair pass of the
same size — the damage is in the files git does *not* flag.

**Verification.**  `lake build` (defaults `LaxLogic`, `FRJGbu`): 8746 jobs,
exit 0.  Every `LaxLogic/` module by name, 211 of them (`QLL.CLPWolfram`
excepted, it needs Wolfram): 8770 jobs, exit 0.  `lake build LaxPaper CLPPaper
LaxBlueprint`, which also pulls in the `wip/` modules the blueprint cites:
9152 jobs, exit 0.  Four
`sorry` warnings, all the halted UI route (`SemUILayered`, `SemUIHenkin` ×2,
`SemUIChar`), unchanged from baseline; every `#guard_msgs` axiom pin passes, so
no `sorryAx` leaked into FRJ.

**Notation note** (Matthew's question, same day): `Γ ⊬[R] A` is the supported
spelling and is not sugar one can do without — for a *Type*-valued relation
`¬ (Γ ⊢[R] A)` does not typecheck (`Type 1` against `Prop`); the honest long
form is `¬ Nonempty (Γ ⊢[R] A)`, which is exactly what `⊬` elaborates to.  For a
`Prop`-valued relation it is `¬ R Γ A`.  The one rule to remember is precedence:
a sequent sits at 26, so under `∧`, `∨` or `¬` it needs parentheses.

## 2026-09-16 — the proof-status ledger, and a gate that has been watched failing

Matthew is away for a fortnight; this is the campaign he asked for, on branch
`ledger`.  Full record: `docs/ledger-campaign-2026-09-16.md`.

**The question.** After four lines merged into `main`, nothing said which of the
repository's stated results are machine-checked IN THE MERGED TREE, under which
axioms, and which are OPEN — and a conflict-free merge had just broken four
things silently.  `docs/calculus-map.md`, the designated provenance reference,
predates the merge.

**The record.**  `scripts/ledger.lean` asks `Lean.collectAxioms` about every
declaration of every built module and writes `docs/status-ledger.jsonl`;
`scripts/ledger-report.py` renders `docs/status-ledger.md`.  17,449
declarations in 395 modules: 8,635 theorems, 8,370 axiom-free, 81 carrying
`sorryAx` (4 in the library — the halted UI route — and the rest in `wip/`),
2 `native_decide`-tainted.

**The gate.**  `scripts/check-ledger.sh`: 0 clean, 1 REGRESSION (a new
`sorryAx`, a new axiom, a new taint, a vanished declaration), 2 STALE
(additions only), 3 could not run.  It runs in CI on `main` with `--built-only`,
failing the run on 1 and annotating on 2.  Watched failing twice: the
classifier by `scripts/test-ledger-diff.py` (six mutations, including the cases
where it must stay silent), and the whole path once by hand —
`Turnstile.generic_mono` rewritten to `sorry`, module rebuilt, `gate exit 1`
naming the declaration, then restored and clean again.

**Two things worth knowing.**

- **`native_decide` does not cite `Lean.ofReduceBool` under Lean 4.31.**  It
  mints a per-declaration axiom, `X._native.native_decide.ax_1_1`.  Every
  description of the taint check in this repository's prose names the three
  fixed axioms, which would see nothing.  Both spellings now count.
- **The estate will not load into one environment**: the `ToolkitTest/` punched
  copies re-declare the names they test, and several roots define `main`.  The
  driver partitions on refusal — module plus everything importing it — so the
  partition is a function of the module list alone.

**Reconciliation.**  `scripts/claim-scan.py` + `scripts/reconcile-claims.py`
check the prose against the record (`docs/claim-reconciliation.md`): 3,358
claims of proof status, of which **only 845 (25%) name a Lean declaration**.
660 confirmed, 922 citations name nothing built, and nothing is genuinely
contradicted — the two flagged rows are one accurate sentence that says
"machine-checked modulo two named holes".  The number that matters is the 2,513
claims no machine can check.

**Repairs.**  `lake build LJF` was broken by the merge (the root and the
lakefile still globbed the deleted `LJF.Base`/`LJF.Complete`); fixed and
verified, 3102 jobs.  `docs/calculus-map.md` and `docs/next-session.md` cited
pre-merge flat paths — including the provenance table itself — now rewritten and
checked to exist.  The 64 `wip/` files with bare imports (`import rnEmbed`) are
repaired; they still do not build, because none is in a target, and putting 64
unverified modules into one is Matthew's call.

**For Matthew on return, three decisions:** `batch/`, `_probe/` and `Archive/`
(302 files no target builds); the `Tools/` versus `tools/` case collision, which
builds on macOS only and is a landmine for any case-sensitive checkout; and
whether the bare-import `wip/` chain should join a target or be archived.

## 2026-09-16 (afternoon) — the estate widened, and proofs shared instead of copied

Continues the ledger campaign above; branch `ledger`, merged to `main` as it
goes. Two documents carry the detail: `docs/ledger-campaign-2026-09-16.md` and
`docs/proof-simplification-plan-2026-09-16.md`.

**The estate is now everything that builds.** Every library in `lakefile.toml`
was built, not just the default targets: `FRJO`, `BiLax`, `Reject`, `Rewrite`,
`Meta`, `RNDB`, `Certified`, `DecideTools`, `Tools`, `proofstates` — 570
modules, 28,321 declarations. `FRJO` had never been built at all, which is how
`docs/disproof-handoff.md`'s PROVED claim about `FRJO/Recon.lean` had sat
outside every check.

**Two gates were red and are green.** `Production` (the axiom sweep) came from
the pre-merge lineage and `LaxLogic/Obligation/Examples.lean` from
`syntax-reorg`; the demonstration module's deliberate `sorried`/`downstream` are
now held out by module with the reason in the gate. `Experimental` was red from
five more `wip/` files writing `Γ ⊬ A` under `∧`/`¬` at the old precedence.
`wipshared` stays red and is documented instead: `wip/frjw_gcc.lean` names a
`V.WCounter` lemma absent from the merged tree — the FRJW and FRJX lines meeting
for the first time, and their mathematics, not a mechanical repair.

**The ledger now refuses stale object files.** It reads `.olean`s, and a stale
one reports a module as it was: on this day it put 63 declarations back into the
record, carrying `sorryAx`, that commit `438cf25` had deleted months earlier.
`scripts/ledger-run.py` fails with the `lake build` lines to run.

**`FRJ/Sound.lean`, `SoundV.lean`, `SoundW.lean`: fifteen proofs became five.**
The five join cases of soundness are now one calculus-free lemma each in
`FRJ/SoundCore.lean`, instantiated by twelve-line wrappers. No statement
changed. 5,832 lines → 4,829. The design point: the proofs could not be
abstracted over the derivation, because they use `preR d` by REDUCTION, not
through an interface; stating the core about the join pre-model itself makes
each wrapper hold by `rfl`.

**`SaturateV` said 21 things twice** — byte-identical, mentioning nothing of
`FRJVr`, resolving to `FRJ`'s originals once removed. 291 lines. The other 34
byte-identical declarations are NOT redundant: they mention `IrrWit`/`MRWit`/
`FRWit`/`OWit`/`PledgeFam`, which differ in one field, `FRJr` against `FRJVr`.
Text similarity overstates what can be shared; the number that matters is how
many "identical" declarations mention something itself doubled.

**The G4/G4H/G4P triplication (886 lines) is refused**, with reasons: four of
the five families are eliminations, which cannot be abstracted over a record of
operations, and the duplication is load-bearing — `G4` is the object of a
published separation, `G4ipComplete` is the rule-8 fragment result, and
`G4h.inv` is height-preserving where `G4.inv` has no height.

## 2026-09-17 — one proof instead of two, and a table instead of two

Branch `ledger`, continuing the simplification campaign
(`docs/proof-simplification-plan-2026-09-16.md`). Two refactors landed, one
design was refused with a certificate, and two more were designed.

**`itp_fuel_mono` and `itp_budget_mono` were one proof.**
`LaxLogic/PLL/UI/G4UITrunc.lean` ran the same 574-line induction twice,
differing only in which of the two numerals carries the `+ 1`. Both are now
instances of

    itp_step_mono (sf sb : Nat → Nat)
      (hsf : ∀ f, sf (f + 1) = sf f + 1) (hsb : ∀ b, sb (b + 1) = sb b + 1)

at `(· + 1), id` and `id, (· + 1)`, both equations `fun _ => rfl`. 4,036 lines
→ 3,489. **The only thing the abstraction breaks is reduction**: a concrete
`b + 1` iota-reduces where `sb (b + 1)` does not, and `hsb` restores it at
exactly six `cases b` branches plus eight `hsb b' ▸ ih… (b' + 1)` transports;
`hsf` does the same at the two `itpE_succ`/`itpA_succ` unfoldings. Nothing else
in 582 lines changed. This closes Stage C of the plan: candidate 1 done,
candidate 5 refused, candidate 3 here — and it is the first candidate whose
size estimate held (survey ~551, actual 547).

**A 445-row table written out twice.** `tools/RCFuel.lean` and
`tools/RCellsGen.lean` each carried a byte-identical 446-line `cells`; it is
now `tools/RCells.lean` (no imports, namespace `RCells`, added to the `Tools`
library glob — without which a `lean_exe` root cannot see it). RCFuel 477 → 31
lines, RCellsGen 620 → 174. The check that matters is not the build:
`.lake/build/bin/rcellsgen` reproduces the committed `wip/rcells.lean`
byte-for-byte, 2,247 lines.

**The estate had a second hole of the `FRJO` kind.** Neither generator's
declarations were in the ledger before today. The campaign built every
*library*; a `lean_exe` root belonging to no library was outside the estate.
Seventeen pre-existing declarations entered the record with this change.

**The gate says the refactors changed nothing.** 19 additions, **zero
regressions**, no axiom change to any existing declaration —

```
ledger: 19 addition(s)/improvement(s)
  NEW         PLLND.itp_step_mono  (LaxLogic.PLL.UI.G4UITrunc)
  NEW         RCells.cells  (tools.RCells)
  …
```

**Refused: the `LaxND` congruence split (candidate 9).** Fourteen proofs split
on all twelve `LaxND` constructors, 300 measured lines; `LaxND.mapCtx` reaches
three of them (54 lines) and reintroduces the casts `NDCore` was built to
avoid. With `f` abstract, `.impIntro`'s conclusion and the goal differ by
`hImp ▸`, an `Eq.rec` on a `Type`-valued index, and `conservativity`'s arms
typecheck only because `p.erased` iota-reduces per constructor. This is the
fourth refusal and the first of mechanism **(d)** — the abstraction stops
something reducing that the concrete form reduced by iota. A designed watched
failure is recorded in the plan as the certificate.

**Designed, not yet built:** candidate 7 (the guarded-membership census: 238
sites, 114 chains, 961 scaffolding lines, one `mem_ite_list` iff-lemma used as
a simp-set behind a `mem_tbl` macro — the constraint is *over*-reduction, the
guards must reach the producing `rw [if_neg …]` unnormalised) and candidate 8
(the LJF weakening triple: 528 identical lines, of which 252 need no new code
at all because `Sub.cons` already exists and is written out by hand at 53
sites). Both in `docs/proof-simplification-plan-2026-09-16.md`.

## 2026-09-17 (afternoon) — 238 guarded-membership sites became 96

Branch `ledger`, candidate 7 of the simplification plan, Stage D.

The three uniform-interpolation files spent 961 lines on `simp only … /
split at hin / next … =>` scaffolding around tables whose dead branches are
literally `[]`. One iff-lemma replaces it:

    mem_ite_list : (x ∈ if c then l₁ else l₂) ↔ (c ∧ x ∈ l₁) ∨ (¬c ∧ x ∈ l₂)

used as a *simp lemma* — with `List.not_mem_nil`, `and_false`, `false_or`,
`or_false` — behind a `mem_tbl` macro, so a cascade of any depth collapses in
one step. Mathlib's `mem_ite` has the shape `(p → a ∈ s) ∧ (¬p → a ∈ t)`,
which does not collapse; `cases inst` rather than `by_cases`, to keep
`Classical.choice` out of the pins. A second lemma `ite_none_eq_some` does the
same for the `Option`-valued `filterMap` rows, replacing
`split`/`injection`/`subst` with one `obtain`.

**The constraint is over-reduction, not under-reduction.** 80 of about 160
live leaves bind their guard and feed it straight back to the producing
`rw [if_neg h₁, if_pos h₂]`, so `not_or`, `not_not`, `not_and`, `ne_eq` and
`Decidable` normalisation are deliberately absent from the simp-set.

| file | before | after | `split at` |
|---|--:|--:|--:|
| `G4UITrunc.lean` | 3,489 | 3,126 | 202 → 82 |
| `G4UI.lean` | 1,856 | 1,846 | 27 → 13 |
| `G4UIStab.lean` | 457 | 431 | 9 → 1 |

Net 399 lines, or 436 of scaffolding against the 37 the lemmas cost. **Gate: 3
additions — the two lemmas and the macro — and zero regressions**, over 142
rewritten proof sites.

**Both probes were run before anything was rewritten**, and the watched failure
fired: `mem_tbl` reports `simp made no progress` on
`match b with | 0 => [] | b'+1 => …`, so the budget group keeps its `cases b`.

**And the largest remaining group turned out to be that same boundary.** The
census counted 22 sites "written with `·` bullets rather than `next`" as a
parser limitation worth another ~60 lines. Extending the parser matched them
and the build failed at nine sites: those `split`s are on a **matcher**
(`match C with …`), not on an `if` — which is *why* they were written with
bullets, since splitting a matcher leaves no guard proposition for
`next h =>` to bind. Reverted in all three files and recorded. **One `if`, one
collapse; one matcher, one `cases`.** 96 is the floor this design reaches, not
a deficiency in the rewriter.

## 2026-09-17 (late) — one lemma for 24 join arms

Branch `ledger`. `preR_closed` was proved three times — `FRJ/Extract.lean:657`,
`ExtractV.lean:282`, `ExtractW.lean:277`, 189–190 lines each — and the
measurement that decided the refactor is sharper than any similarity score:
**all 13 arms are byte-identical between V and W**, and 10 of the 13 between R
and V.

All 24 join arms are now instances of one 16-line lemma:

    join_closed (hM : ∀ i, ClosedLbl (Ms i))
      (hroot : ∀ i, ∀ X ∈ Γ₀, Clo ((Ms i).lbl (Ms i).root) X) :
      ClosedLbl (PreModel.join ιe ιc Γ₀ Ms iP)

**What each arm keeps is exactly what differs**: the `preI_spec` /
`occI_steps` / `Step.join*` prelude that witnesses the join context sitting
below the component's root — the `Step` constructor differs per arm *and* per
calculus, which is why it is the hypothesis and not the lemma.

| file | before | after |
|---|--:|--:|
| `FRJ/Extract.lean` | 941 | 880 |
| `FRJ/ExtractV.lean` | 509 | 422 |
| `FRJ/ExtractW.lean` | 503 | 416 |

235 lines, against an estimate of 265 — short by exactly the predicted amount,
for exactly the predicted reason. `lake build` green, 8,748 jobs.

**The two mechanisms that sank the `OCore` station factoring are simply absent
here**, and one grep says so: `termination_by`/`decreasing_by` do not occur in
any of `FRJ/{Sound,SoundV,SoundW,Extract,ExtractV,ExtractW}.lean`. Both
recursions are equation-compiler recursions over the mutual inductive, and
passing a recursive call under a lambda already compiles in both blocks today
(`FRJ/Sound.lean:712`, `FRJ/Extract.lean:526`).

**Still designed and not built: `tag_cone`**, ≈ 230 lines, where `joinAtP`,
`joinOrP` and `joinCircP` are 133 of the 164 lines per copy. Its probe is a
one-line `:= hu` against an abstract `joinPModel`; the existing text already
performs that ascription at `FRJ/Sound.lean:749`.

## 2026-09-17 (evening) — the LJF weakening triple, and a gate that could not run

Branch `ledger`, candidate 8, done by an agent in its own worktree and merged
here. `Sub.cons` (`LJF/OCore.lean:132`) was written out by hand, byte-for-byte
its own proof body, at 27 sites; and two new lemmas `rowHyp`/`rowSub` after
`splits_sub` absorb 78 of the 138 argument slots at the 69
`atkQimp`/`atkDyk`/`atkCimp`/`atkPark` call sites. `LJF/OCore.lean`
4,116 → 4,041, `OFuelSound.lean` 1,171 → 1,111, `OFuelPSound.lean`
1,305 → 1,239: **201 lines**, gate clean with two additions.

**The estimate was 410 and the shortfall is a correction to the census**, not a
failure: Family B is 27 sites and not 53 (36 of the rest are
`Sub.cons _ (Sub.grow _)` and 16 `Sub.cons _ (Sub.trans (Sub.grow _) hsub)` —
compositions, not instances), and 21 `hX` + 15 `hrest` route through `hsub`,
whose inclusion is `Sub (Y :: done) Γ'`, **one cons wider** than the lemmas'
`Sub done Γ'`. Bridging that is generalisation, not extraction, and is no
shorter.

No `assumption` failure: both lemmas return a `Prop` proof and swallow nothing,
so the derivations stayed direct call-site arguments and `ljf_dec_sound`'s farm
still sees them.

**The finding worth more than the lines: `scripts/check-ledger.sh` in default
mode could not run in a fresh worktree at all.** A checkout stamps every source
newer than every cloned `.olean`, so the mtime proxy fires on all 579 modules;
the script then asks lake to rebuild them, and `docs/ledger-modules.txt`
carried **`Tools.Engines` beside `tools.Engines`** — a duplicate minted by the
case-insensitive filesystem, invisible on macOS, 53 declarations recorded
twice. `lake build Tools.Engines` reports `unknown target`, so the run aborted
at exit 3 with no ledger generated. The 2026-09-16 `Tools`/`tools` repair fixed
the lakefile and the imports and never reached the record. Removed.

## 2026-09-17 (night) — `tag_cone`, and a gate that mistook de-duplication for loss

**`tag_cone` was three copies of one proof**, `FRJ/Sound.lean:722`,
`SoundV.lean:603`, `SoundW.lean:631`, 165 lines each — of which `joinAtP`,
`joinOrP` and `joinCircP` are 133. One lemma `FRJ.tagConeP_core`
(`FRJ/SoundCore.lean`, 74 lines) over the abstract `joinPModel`, taking the
covering hypothesis, the per-component `hall`, the `joinCtx?P_clo` supplier,
`hΓ` and the two recursive calls as function parameters; six wrappers of seven
lines each. `tag_cone` itself: 165 → 82 in every file. Net **175 lines**;
`lake build` green, gate clean with one addition, and
`FRJ.tag_cone`/`V.tag_cone`/`W.tag_cone` all still `[propext, Quot.sound]`,
sorry-free.

**The probe decided it before anything was written**, as Stage C's `rfl` did:
a one-line `:= hu` against the *abstract* `joinPModel`, compiled alone. It
passed, so no wrapper had to keep the eight-line ascription and the design ran
at full size. A second, unstated risk — whether the four-member mutual block
accepts `fun i => tag_cone (dps i)` as an argument — was cleared by compiling
one arm through one wrapper first; `lemma39R` was already doing exactly that
(`FRJ/Sound.lean:711`).

**Left deliberately**: each `joinAtP`/`joinOrP` wrapper still opens its own tag
by hand (`rcases htag`, `rcases ht`, `injection`, `subst` — nine lines, six
times). A second lemma over `htag`/`ht` returning `Covers Γ' (Ds 0) Z` would
take another ~42 lines for ~14 of its own. That is a fact about the tag
algebra, not the model.

**The gate mistook a de-duplication for a loss, and is now fixed.**
`docs/ledger-modules.txt` carried `Tools.Engines` beside `tools.Engines` — two
module names for one file on a case-insensitive filesystem, 53 declarations
recorded twice. Removing one made the gate report **53 REGRESSIONS**: the
classifier recognised a MOVE only when a name *arrives* in a new module, and
here it was already present in both. `ledger-diff.py` now checks, before
calling a departure GONE, whether the same declaration with the same axioms,
`sorry` and `native` flags survives elsewhere; if so the line is **DUPE** and
STALE, and if the survivor disagrees in any of those it is still GONE. Both
halves are watched failing in `scripts/test-ledger-diff.py` — eleven cases now,
all behaving.

**One cache defect for whoever clones `.lake` next**: `LJF/O.olean` is absent
from the `merge-main` build cache although its hash and trace files are there,
so the first gate in a fresh worktree dies on it. `lake build LJF.O` rebuilds
it cleanly but costs ~25 minutes (`set_option maxHeartbeats 8000000`).

## 2026-09-17 (night) — the `FRJ/Gbu` W-copy hoist, and a premise that was not the obstacle

Branch `worktree-agent-ade7dc555024ee46f`, cut from `ledger` at `e037be1`.
Candidate 10 of `docs/proof-simplification-plan-2026-09-16.md`, which the
survey had described as "the `enumOf`/cover preamble in `FRJ/Gbu`, ~540 lines,
a `coverOf` lemma". The preamble is not what is doubled: **seven whole
declarations were proved twice**, once over FRJV in `FRJ/Gbu/DB.lean` +
`Circ.lean` and once over FRJW in `FRJ/Gbu/W/DB.lean` + `W/CircDB.lean` —
`refutedCleanly_at`, `refutedCleanly_or`, `refutedCleanly_circ`, `gbuInv7`,
`gbuInv8`, `gbuInv10`, `gbuInv14`. `diff` on the seven pairs touches only the
statement line, the `EvalI`/`FRJVi` → `WEvalI`/`FRJWi` renames, and one
`RefAt.ups` adapter.

**The probe passed, and the stated obstacle dissolved rather than costing a
parameter.** The `⋈^◯` premise (J2) is genuinely not alpha-equal across the
families — `A ∈ upsilon rhs` in FRJV (`FRJ/CalculusV.lean:192`), the relaxed
`RefAt true (upsilon rhs) (joinCtxOrVBase Ξs Θs ++ kept) A` in FRJW
(`FRJ/CalculusW.lean:172`) — but the abstract rule field carries the STRICT
(FRJV) premise, and FRJW's instance weakens it by `RefAt.ups`, the same
adapter the W call site already carried. A weaker rule instantiates a stronger
abstract field for free; only a rule asking for MORE would have needed
`joinCirc`'s own premise predicate as a further parameter. Worth carrying
forward: check the DIRECTION of a premise divergence before paying for it.

**What is now shared** (`FRJ/Gbu/DB.lean`, all calculus-free): four rule-field
types `AxRRule`/`AtRule`/`OrRule`/`CircRule`, the constructor field types
verbatim; three manufacture cores `refutedCleanly_at_core`/`_or_core`/
`_circ_core` over abstract `Ri`/`Rr` with the rule as an explicit hypothesis;
the zone-bookkeeping lemmas `impZoneSplit` (clause viii) and `orZoneMerge`
(Lemma 10). Two adapters per family, `irr_of_evalI` ((DB1) at an irregular
row) and `evalI_of_irr` ((DB2), zones repaired), keep `FSeq`/`WSeq` out of
every core. In `FRJ/Gbu/Circ.lean`, beside `clo_classForce`: `liftZoneGrow`
and `vacZoneGrow`, the arm bodies of clause 14. Eight two-line instances
(`axRRuleV`…`circRuleW`) and seven wrappers of 8–11 lines per family.

**Refused, with a watched failure: `gbuInv14`'s case split.** The fifth
refusal of the campaign and the G4 mechanism again — clause 14 opens with
`cases d` on the irregular derivation, and the constructor sets differ
(`FRJVi` has `impNotIn` and `liftI`, `FRJWi` has `lift` and no `impNotIn`). An
abstract premise family has nothing to case on:

```lean
example {Ri : Form → List Form → List Form → Form → Type}
    {G : Form} {Ξ Θ : List Form} {Z : Form} (d : Ri G Ξ Θ (.circ Z)) : True := by
  cases d
-- error: Tactic `cases` failed: major premise type is not an inductive type
--   Ri G Ξ Θ Z.circ
```

So only the arm BODIES were hoisted; each arm is three lines in each family
now and the 52-line bodies are 25 and 24.

**Numbers.** `FRJ/Gbu/DB.lean` 724 → 964, `Circ.lean` 2,582 → 2,519,
`W/DB.lean` 568 → 376, `W/CircDB.lean` 542 → 438; total 4,416 → 4,297. The
figure to read is the **296** that left the two W files, which was duplication
only — `gbuInv9`, `pledge_of_le` and the pledged-lookup layer are W-specific
and untouched. The net is smaller because the V bodies did not vanish, they
BECAME the cores; the price of naming what differs is 62 lines of rule-field
signature. No statement changed, and no recursion moved.

## 2026-09-18 — a PROVED result the ledger could not see, and one broken import

Branch `ledger`. The prose-vs-record reconciliation was re-run over the merged
tree (`scripts/claim-scan.py`, `scripts/reconcile-claims.py`): **3,370 claims,
1,751 of them citing a declaration (51%), 1,013 CONFIRMED, 70 STALE-OPEN, 3
CONTRADICTED.** Two of the three are the one accurate sentence already known
("machine-checked **modulo two named holes**", whose holes share the line with
the verdict word). The third was real, and it is worth recording in full.

`docs/ui-routeB-blueprint.md:57` marks N3 — `hasUI_of_stabilises`,
`stabilises_of_hasUI′` — **PROVED both ways `[propext, Classical.choice,
Quot.sound]`**, citing `wip/ui_routeB_n4.lean`. The ledger said `sorryAx`.

**The claim was true and the ledger could not see it.** `wip/ui_routeB_n4.lean`
imported `LJF.Complete`, a module the 2026-09-16 merge deleted in favour of
`LaxLogic/Focusing/LJFComplete.lean`, so the file has not compiled since the
merge and is not in the estate. The only declaration of that name the ledger
could find was the **blueprint stub** in `wip/ui_routeB_blueprint.lean`, which
carries a `sorry` because that is what a blueprint file is for. One import line
repaired, the module builds (8,613 jobs), and the ledger now says

    LJFO.hasUI_of_stabilises  def  sorry:false
      axioms [propext, Classical.choice, Quot.sound]

exactly as the blueprint table claims.

**This is the `FRJO` hole a second time**: a documented PROVED result sitting
outside every check because nothing built its module. The difference is that
this one was *caused* by the merge, and the sorried stub of the same name made
it look like a contradiction rather than an absence.

A static sweep of every `import` line in the tree against every module that
exists finds **exactly one** other unresolvable name outside `Archive/`, the
Verso dependency and the `FrontierSampler` sub-tree: none. `LJF.Complete` was
the merge's only orphan.

**And the one import was holding thirty modules, not one.** With `LJF.Complete`
repointed, every `wip/ui_routeB_*` module outside the estate builds — all
**thirty** of them, in 4½ minutes: the whole halted `interpR` line
(`r_bind`, `r_bound`, `r_esc`/`esc2`/`escd`/`escw`, `r_guard`, `r_meas`,
`r_mono`, `r_proc`/`procd`, `r_refute`, `r_rows`, `r_seenmono`, `r_sound`,
`r_ui`, the `n4q_*` loop-checked route, `pqequiv`, `pqmono`, `wp4`). They had
been invisible to every check since 2026-09-16.

**They are sorry-free.** Over the environment they generate — 29,214
declarations — the counts are still **23 `sorryAx` and 2 `native_decide`**, and
not one of the 23 is in a restored module (they are the four `SemUI` holes, the
two `Obligation.Examples` demonstrations, four `ToolkitTest` fixtures, and
`wip/{G4conf, cascadeBox, ui_routeB_blueprint}`). The halted search's working
files pass their open cases as typed obligations, exactly as CLAUDE.md rule 1
requires, and none of them asserts anything with a `sorry`.

**What the restoration did to the reconciliation.** Re-running the scan against
the regenerated record (29,214 declarations, 628 modules, still 23 `sorryAx`
and 2 `native_decide`):

| | before | after |
|---|--:|--:|
| CONTRADICTED | 3 | **2** |
| DANGLING (cited name not in the estate) | 523 | **180** |
| CONFIRMED | 1,013 | **1,309** |
| STALE-OPEN | 70 | 133 |

The third contradiction was `hasUI_of_stabilises` and it is gone. **343 of the
523 dangling citations were not dangling at all** — they named declarations in
the thirty modules nothing had built. The two remaining CONTRADICTED rows are
the single accurate sentence "machine-checked **modulo two named holes**",
whose holes share a line with the verdict word.

The rise in STALE-OPEN from 70 to 133 is the same effect seen from the other
side: prose that says OPEN about declarations the ledger can now see are
kernel-clean. Those 133 are a reading list, not a defect — each is a sentence
that may have been overtaken, and the halted UI route is exactly where one
would expect that.

**`scripts/check-imports.py` is new**, registered in `TOOLS.md` §7 and wired
into CI ahead of the ledger step: every `import` in the tree names a module
that exists — 2,343 imports across 1,030 modules, one second, no build. Watched
failing on the historical case (restore `import LJF.Complete` and it names the
file). `TOOLS.md` gains a §7 registering it beside `check-ledger.sh` and the
two reconciliation scripts, which had never been in the register.

## 2026-09-18 — `Saturate` ↔ `SaturateV`: the other 34, and a family abstracted through its constructors

Branch `worktree-agent-aa0efe3983bc6584a`, cut from `ledger` at `1bd4113`.
Stage B of `docs/proof-simplification-plan-2026-09-16.md` finished. The
2026-09-16 pass had deleted the 21 declarations that were redundant outright
and stopped at the other 34, which are byte-identical text for genuinely
different theorems: five witness records differ in exactly one field, the
derivation field, `FRJr` against `FRJVr`, and deleting the declarations that
mention them would have silently retyped the V layer to the paper calculus.
Nothing was deleted here. The records were parameterised over the family and
the declarations are now proved once.

**The measurements reproduce.** On `1bd4113`, post-deletion: **51 shared
declaration names** (72 − 21) and **33 byte-identical** (34 by the earlier
parse). All 33 are genuinely different theorems — the six whose own text
names no witness record state their results in `SatStmt`/`GStmt`/`AllMet`/
`CircSupply`, which are doubled in turn. The sixteen constructors the layer
applies were extracted and diffed: **identical signatures in `FRJi`/`FRJr`
and `FRJVi`/`FRJVr`**, which is what made the design cheap, and it was
checked rather than inferred from the similarity score.

### Four probes, each compiled alone before the next, all four PASSED

The declared hazard was the recorded `OCore` mechanism — `visit`, `visitG`
and `visitMax` are well-founded recursions whose `decreasing_by` farms
discharge obligations with bare `assumption` (`FRJ/Saturate.lean:1051-1062`
at HEAD). It did not fire, and the reason is the useful part: the `OCore`
failure came from putting a recursive call **under a lambda**, which removes
the call-site variables the farm reads. Nothing here moves a call; the
change is to the recursion's RESULT TYPE and to three leading arguments, and
the measure `(ht K a, t, C.size)` never mentions the witness type.

1. `MRWitOf` beside `MRWit` with `abbrev`s at both families, plus an existing
   declaration restated through the abbreviation. PASSED. A reducible
   `abbrev` is transparent to dot notation both ways: `.andR2` resolves
   against the field type `Rr G t ctx C₂` once `Rr` is instantiated, and
   `w.weaken` finds `MRWitOf.weaken`.
2. `visit`'s farm with the parameterised type at its call sites. PASSED,
   exit 0, zero errors.
3. **A third probe the brief did not call for, and it was necessary.** Probes
   1 and 2 clear only the type level; **17 of the 33 apply a constructor of
   the doubled inductive family**, which record-parameterisation does not
   reach. `metR_and_core` over abstract `Ri`/`Rr` with the constructors as
   fields: PASSED. The instantiation form matters — `abbrev metR_and :=
   metR_and_core satRulesR` fails (*don't know how to synthesize implicit
   argument `K`*: a bare implicit binder is instantiated eagerly), and
   **strict implicit** leading binders (`⦃K : Kripke⦄`) fix it, buying a
   one-line instantiation instead of a six-line restated signature — about
   200 lines over the file pair.
4. `visit_core`, the recursion itself over the abstract family. PASSED; the
   only error in that compile was probe 3's eager-implicit fault at the
   instantiation line, and the farm closed.

### Why this one worked where G4 and `gbuInv14` were refused

**The layer only INTRODUCES.** No declaration in either file does `cases d`
or `induction d` on a derivation; every elimination is on a membership proof,
a formula or a decidable proposition. That is exactly the condition the two
inductive-family refusals identify as missing: a record supplies
introduction forms, so an introduction-only layer abstracts over the family
through a record of its constructors, and an elimination does not.

`SatRules Ri Rr` (`FRJ/Saturate.lean`, 16 fields, 106 lines) carries those
constructors, each field the constructor's type verbatim; two instances
`satRulesR`/`satRulesV`, eight lines each. The five records are `IrrWitOf`
(`FRJ/Minimal.lean`), `MRWitOf`, `FRWitOf`, `OWitOf`, `PledgeFamOf`
(`FRJ/Saturate.lean`); the seven statement families became `SatStmtOf`,
`AllMetOf`, `AllMetFOf`, `CircSupplyOf`, `GStmtOf`, `MaxStmtOf`,
`PledgeSupplyOf`. Every old name survives as an `abbrev`, so no call site
outside the two files changed.

**What is NOT shared, and the direction is the reason.** `metR_prime` and
`metR_or` differ by one call each: FRJV's `joinAt` asks for MORE than the
paper's — a `restrict_keptChain` premise and `joinCtxAt_eq_base` in the
context equation. The Gbu finding applies in the unfavourable direction here:
a weaker rule instantiates a stronger abstract field for free, a rule asking
for more cannot. So `FRJr.axR`, `.joinAt` and `.joinOr` are deliberately
absent from `SatRules`, and the two builders are ordinary parameters of the
three recursions, typed `MPrimeOf Ri Rr` and `MOrOf Ri Rr` — 14 lines of
signature, and rule 4 of the plan (the weakest hypotheses the call sites
already supply).

**An axiom reading independent of the gate**, taken from the built
environment with `#axioms_within` (the only sound oracle, CLAUDE.md rule 1),
and negative-tested first so the check was watched failing:

```
$ lake env lean probe_axioms.lean      # 11 declarations, exit 0, no output
$ lake env lean probe_neg.lean         # the same file with Quot.sound removed
probe_neg.lean:5:0: error: 'FRJ.visit' depends on Quot.sound, which the
  bound does not allow.  declared: [propext]
```

`FRJ.visit`, `FRJ.V.visit`, `FRJ.visit_core`, both `allMet_of_supply`, both
`completeness_of_supply`, both `completeness_of_endpoints` and the two rule
instances are all within `[propext, Quot.sound]`: no `sorryAx`, no
`Classical.choice`, no native taint. The layer was built to stay
`Classical.choice`-free and still is.

Two adapters carry the cost of the strict-implicit binders: `MPrimeOf`/`MOrOf`
declare theirs strict implicit (that is what buys the one-line
instantiation), while `metR_prime` and `metR_or` keep the binders they have
always had, since a binder annotation is part of a signature. `mPrime`/`mOr`,
four lines per family, bridge them — and a `fun` against a strict-implicit
expected type must name those binders, or `hloc` binds to `K` and the
elaborator reports *argument `hloc` has type `Kripke` of sort `Type 1`*.

**Numbers.** `FRJ/Saturate.lean` 1,559 → 1,886, `FRJ/SaturateV.lean`
1,331 → 613, `FRJ/Minimal.lean` 531 → 538; total 3,421 → 3,037, **384 lines**.
The figure to read is the **718 that left `SaturateV`**, duplication only —
`provableV_root_countermodel`, `not_pledgeFam_of_circ_mem`, `metI_circO`,
`metI_circ_syn`, `metR_prime`, `metR_or` and the V completeness wrappers are
V-specific and untouched. **Byte-identical shared declarations: 33 before,
0 after**; all 50 remaining shared names are one-line `abbrev`
instantiations of a single core. No statement changed and no recursion moved.

### The gate: 229 GONE, and the gate has not learned RENAME

`scripts/check-ledger.sh --built-only` **exits 1**, and this is reported
rather than worked around:

```
ledger: 28205 declarations from 598 modules (45 loaded separately)
ledger: 229 REGRESSION(S)
  GONE        FRJ.IrrWit.casesOn  (FRJ.Minimal) — declaration no longer in the build
  GONE        FRJ.IrrWit.cov  (FRJ.Minimal) — declaration no longer in the build
  …
  GONE        FRJ.MRWit.toFree  (FRJ.Saturate) — declaration no longer in the build
  …
  GONE        FRJ.V.PledgeFam.mk.sizeOf_spec  (FRJ.SaturateV) — declaration no longer in the build
  … and 29 more
ledger: 199 addition(s)/improvement(s) — regenerate `docs/status-ledger.jsonl`
```

**Every one of the 229 is GONE. There is no SORRY, no AXIOM, no NATIVE and
no `MOVED*` line**, which is the reading that matters: nothing gained an
axiom, a `sorryAx` or a `native_decide` taint. The 229 classify exhaustively:

* **206** are auto-generated names of the five renamed records —
  `mk`, `rec`, `recOn`, `casesOn`, `ctorIdx`, `noConfusion(Type)`,
  `mk.inj`/`.injEq`/`.sizeOf_spec`/`.congr_simp`, and one per field. They
  exist under `…Of`: `FRJ.IrrWitOf.der`, `FRJ.MRWitOf.der`,
  `FRJ.FRWitOf.der`, `FRJ.OWitOf.der`, `FRJ.PledgeFamOf.dps` were checked
  in the built environment. The V copies have no separate counterpart
  BECAUSE THAT IS THE HOIST: 229 out and 199 in is the 30-declaration
  de-duplication.
* **23** are `X.congr_simp` and `X.eq_def` equation lemmas that Lean
  generates for a `def` with a body and not for an `abbrev` that is a
  partial application; the cores carry them as `X_core.eq_def`.
* **Six of the 206 are hand-written**: `MRWit.toFree`, `.toOWit`,
  `.weaken` in each of the two namespaces, now `MRWitOf.toFree`,
  `.toOWit`, `.weaken`, one copy serving both. Their types were read back
  from the environment and are the originals generalised over `Rr`.

So the gate is reporting the de-duplication itself. It learned MOVE on
2026-09-16 — same name, same axioms, different module — and the
name-analogue is missing: a RENAME is a name that left and a name that
arrived in the same module with the same axioms. Whether to teach it that,
or to record these 229 by hand, is Matthew's call; `--update` was not run.

One incidental repair: the 2026-09-16 Stage B deletion left `MinZetaNS`'s
docstring stranded in `FRJ/SaturateV.lean`, where it had attached itself to
`CircSupply` and documented the wrong declaration. Replaced.

## 2026-09-18 (late) — `SaturateV`'s other 34, and a gate that cannot see a rename

`FRJ/Saturate.lean` ↔ `FRJ/SaturateV.lean`, the half left open on 2026-09-16.
Twenty-one declarations were deleted then as redundant outright; the other 34
byte-identical ones were **not** redundant, because they mention one of five
witness records — `IrrWit`, `MRWit`, `FRWit`, `OWit`, `PledgeFam` — differing
in one field, `FRJr` against `FRJVr`. Those five are now parameterised over the
rule family (`MRWitOf Rr`, with `MRWit := MRWitOf FRJr` and
`V.MRWit := MRWitOf FRJVr`), and the 34 are shared.

`FRJ/SaturateV.lean` 1,331 → 613; `Saturate.lean` 1,559 → 1,886;
`Minimal.lean` 531 → 538. **384 lines**, 718 of them out of `SaturateV`.
Byte-identical shared declarations: 33 before, **0** after. `lake build` green.

**Four probes, all passed, and the third was not in the brief.** Probes 1–2
cleared the type level and, decisively, `visit`'s `decreasing_by` farm — the
`OCore` mechanism did not fire, because that failure came from putting a
recursive call *under a lambda*, and nothing here moves a call. But 17 of the
33 **apply a constructor of the doubled inductive family**, which record
parameterisation does not reach; a builder core over abstract `Ri`/`Rr` with
the constructors as fields was needed, and passed. **Why this worked where G4
and `gbuInv14` were refused**: the layer only *introduces* — every
`cases`/`rcases`/`induction` in either file is on a membership proof, a
formula, or a decidable proposition, never on a derivation. A record supplies
introduction forms; an elimination has nothing to case on.

`metR_prime`/`metR_or` are **not** shared: FRJV's `joinAt` asks for *more* than
the paper's (`restrict_keptChain`, `joinCtxAt_eq_base`). The FRJ/Gbu finding
ran the favourable way — a weaker rule instantiates a stronger abstract field
for free — and this one runs the other way, so they stay parameters.

**The gate said 200 REGRESSIONS, and it was right to.** A rename is invisible
to it: it learned MOVE (same name, new module) on 2026-09-16 and DUPE (a
duplicate dropped while the same declaration survives elsewhere) on
2026-09-17, but a name that *leaves and arrives in the same module* is neither.
Adjudicated by hand, name by name: **194 of the 200 are names the elaborator
mints** — constructors, recursors, `casesOn`, `noConfusion`, `sizeOf_spec`,
`injEq`, `eq_def`, `congr_simp`, `ctorIdx`, and every field projection — and
**6 are hand-written**, `MRWit.toFree`/`.toOWit`/`.weaken` in each namespace,
now one shared copy each (`FRJ/Saturate.lean:210`, `:524`, `:1133`) over the
abstract rule type. Zero SORRY, zero AXIOM, zero NATIVE, zero `MOVED*`, and
`#axioms_within` reads `[propext, Quot.sound]` for `visit`, `V.visit`,
`visit_core` and both `completeness_of_*`, with the bound negative-tested
first.

**A question for Matthew, left open rather than taken** (plan document, "For
Matthew: should the record count elaborator plumbing?"): **19.2% of the record
— 5,417 of 28,249 rows — are names the elaborator mints from another
declaration's name.** `scripts/ledger.lean`'s `skip?` already drops `f.eq_3`
and `f.match_1` on exactly that reasoning; the constructor/recursor family was
never added. Dropping them would end this class of false regression for good
and make the count mean "declarations someone wrote" — but it changes a headline
number by a fifth, which is a redefinition of the unit of account, not a bug
fix. His call.

## 2026-09-19 (00:15) — the 180 dangling citations, and a module of the estate that had stopped compiling

Branch `worktree-agent-a6c1d9d9c54fb5303`, from `ledger` `d64965c`. Triage:
`docs/dangling-triage-2026-09-18.md`. All 180 classified, no bucket empty:
**31 outside the estate**, **14 genuinely absent**, **13 renamed**, **9
deleted on purpose**, **113 not a declaration**.

**The repair that matters is not a citation.** `wip/minmodv.lean` — in
`docs/ledger-modules.txt`, 69 declarations in the record — has not compiled
since `249c935` (yesterday, 20:42): parameterising the witness records made
`FRJ.IrrWit` an `abbrev` for `IrrWitOf FRJr`, so dot notation resolves under
`IrrWitOf` and the projection declared as `IrrWit.toV` (`:558`) no longer
answers `.toV` (`:585`). One token repaired; the module builds, and the ledger
over it returns **69 declarations, zero GONE, zero added, zero changed**. No
gate saw it: the ledger reads `.olean`, the cached one predated the rename by
two days, and every import resolves, so `check-imports.py` was blind too.
What broke was a name.

**Three classes in bucket 4, only one anticipated.** (a) 17 modules build that
no target names: 790 declarations, 3 `sorryAx`, including the archived
sorry-free FRJLax development (587; its archiving in `2c18829` checked, holds).
(b) Two do not build. (c) **Seven citations are `private`, so the ledger
cannot see them at all**: `skip?` drops `_private.…` by `Name.isInternal`.
Building does not fix those.

Four citation repairs; DANGLING 180 → 177, CONFIRMED 1,426 → 1,427.
Gate, triage oleans removed so it measures the committed change alone:
`lake build` green (8,748 jobs), `check-ledger.sh --built-only` →
`ledger: clean — 29170 declarations, unchanged`, exit 0.

## 2026-09-19 (01:50) — Round D executed and measured, and the ledger's third gate defect

Two things landed on `ledger` in the small hours; both are in the record with
certificates.

**1. Round D of `docs/ljf-simp-round1.md`: refuted as written, repaired, run
for one pair, and then measured into a recommendation not to do the rest.**
Document: `docs/ljf-round-d-2026-09-18.md`.

Round D asked for one family parametrised by an emission RECORD, instantiated
twice. That cannot be implemented, and the obstruction belongs to termination,
not to Lean: handing a mutual sibling to a function throws away the call site,
so the checker must bound the recursion at an *arbitrary* argument, and a
syntactic measure cannot. The certificate is a nine-line `Tree` file in the
document. The same move *succeeds* in `LJF/OFuelSound.lean` because there the
measure is the **fuel**, and `f < f + 1` holds for every argument. **A
recursive call passed under a lambda survives a fuel measure and not a
syntactic one** — this is the sharpest statement yet of the mechanism behind
the `OCore` station refusal and the `aSound` half-refusal.

The repair keeps every recursive call syntactic and indexes the family by a
**mode**. `TLF`/`ULF` → `XLF` over `LFMode`, whose `A` constructor carries the
A-side's extra data (`L`, `hV`, the two membership oracles) and whose `E`
carries none; the target positive is computed by `LFMode.target`; the
lexicographic measure's first component is a `match` on the mode, written
inline. Removed bodies verbatim in `Archive/ljf-round-d-superseded.lean`.

Four traps, each one compile, each in the document: `set_option
maxHeartbeats … in` binds to the NEXT command (a declaration inserted between
it and the `mutual` silently dropped the block to 200,000, and the symptom was
a `simp` timeout in an unrelated member); the measure must be written inline,
because the farms' `simp only` has no clause for a named `LFMode.rank`;
mode-polymorphic arms leave `m` a variable, so `decreasing_by` opens with
`all_goals (try cases m)`; a computed *result* type must be `abbrev`.

**The measurement is the result.** The file GREW 23 lines (4,462 → 4,485): the
mode is ~50 lines of fixed overhead. Body sharing for the other six pairs,
measured: `TpElim`/`UpElim` 0.47 (34 lines), `TInv`/`UInvG` 0.33 (14),
`TpInv`/`UpInvG` 0.27 (13), `TStab`/`UStab` 0.24 (18), `TpLF`/`UpLF` 0.08 (2),
`TRF`/`URF` 0.04 — **one** line, their `.init` arms doing different
mathematics. **Round D's 350–500-line estimate is not supported; do none of
the six.** What the change is kept for is TIME: the slowest single file in the
repository falls **11 min 27 s → 9 min 42 s, −15%**, same-day, same imports.
The campaign's standing lesson for the fifth time: *similarity of the clause
patterns overstates what can be shared; the number that matters is how much of
the body is common.*

Gate: 4 GONE (`LJF.TLF`, `LJF.ULF`, and their elaborator-generated `.eq_def`
lemmas), 22 NEW (`LFMode` and its eliminators, `LFMode.target`, `XLF`), and
nothing else — no SORRY, no AXIOM, no NATIVE, no `MOVED*`, and **not one
CHANGED line**, so every other declaration in the 4,485-line file kept its
exact axiom set. `lake build` green at 8,748 jobs.

**2. The ledger could not see a `private` declaration. Third gate defect, now
fixed.** Found from the other end by the triage above (§4c).

Lean mangles `private theorem foo` in `M` to `_private.M.0.foo`. `skip?` tested
that mangled name, and two of its five tests fire for reasons that have nothing
to do with the declaration: `isInternal` matches the leading `_` of `_private`,
and `isInternalDetail` returns `true` on any `.num _ _` component. So **every
`private` declaration in the repository was dropped from the record**. Counted
from source, inside `docs/ledger-modules.txt` alone: **366 declarations, 225 of
them theorems, in 73 modules** — `FRJ.Gbu.Circ` 24, `LaxLogic.PLL.Sequent.Craig`
21, `FRJ.Gbu.W.Search` 21, `FRJ.Gbu.Search` 17.

This is a defect, not the unit-of-account question left open for Matthew, and
`skip?`'s own docstring settles it: generated equation and matcher lemmas are
excluded "because they carry no content of their own — they inherit their
definition's axioms". A `private theorem` is hand-written mathematics with its
own proof and its own axiom set.

`skip?` now applies every test to `privateToUserName n`, and the row is
recorded **under the name the prose cites** with `"private":true`. One
consequence closed in the same change: `ledger-diff.py` keys on
`(module, decl)` in a dict, and un-mangling makes a collision possible for the
first time (a module may hold both `private theorem foo` and `theorem foo`), so
`ledger.lean` scans the sorted rows for a duplicate key and reports it rather
than let one row overwrite the other and read as drift later.

Watched on one module before paying for the estate: `LaxLogic.PLL.Sequent.Craig`
**14 recorded declarations → 35**, exactly the 21 the source scan counts, every
one `[propext, Quot.sound]` and clean.

## 2026-10-05 — tactic extraction steps 1 and 3 gated, and `tooling` is cherry-pick only

The 2026-09-19 session ended in an out-of-memory crash mid-build. Nothing was
lost; this section closes it out.

**The crash is explained, and it was not the subagents** (both were grep-and-read
only, no builds). It was `lake build && lake build LJF` treated as one run.
Measured on 2026-10-03, one module at a time, with a 5-second sampler:

| build | wall clock | peak `lean` RSS | peak compressed | peak swap |
|---|--:|--:|--:|--:|
| `LJF.OFuelPFam` | 28 min | **17.8 GB** | 26.9 GB | 22.4 GB |
| `LJF.OFuelPCofinal` (imports its 227 MB olean) | **3.2 s** | **0.2 GB** | 1.4 GB | 0 |
| `scripts/ledger-run.py` over the whole estate | 34 min | 8.8 GB | 10.2 GB | 0 |

Three things follow. The cost is **one module's elaboration**, not the import
closure — a downstream file pays almost nothing for a 227 MB dependency. The
full-estate ledger run, which imports ~600 modules into one environment, is only
*half* as hungry as that single module. And **"one heavy run at a time" means one
MODULE**: 17.8 GB of a 48 GB machine, with the compressor going 4 → 24 GB in
ninety seconds and 22 GB of swap behind it, leaves no room for a second.
Everything was released instantly on completion (free 9 → 38.6 GB); nothing
leaked.

**Steps 1 and 3 of `docs/tactic-extraction-survey-2026-09-19.md` are now gated
together: 13 additions, ZERO regressions, exit 2.**

```
NEW  LJFO.Sub.{app,appL,appR,peel,rot3,swap}  (LJF.OCore)
NEW  LJF.Sub.{app,appL,appR,peel,rot3,swap}   (LaxLogic.Focusing.LJF)
NEW  PLLND.tacticFin_sub                      (LaxLogic.PLL.UI.G4UI)
```

**598 lines of proof removed and not one declaration in the estate changed
status.** All twelve lemmas are `[propext]` only — the `tauto` in `fin_sub`
introduced no `Classical.choice`, which was the one axiom risk the survey
flagged. Record 29,590 → 29,603; `23 sorryAx / 2 native_decide` unchanged.

**`tooling` is CHERRY-PICK ONLY, and must not reflect `main`** (Matthew,
2026-10-05). On 2026-10-03 I recommended merging it — 33 commits, 16 predicted
conflicts — which was wrong, and wrong against this repository's own record:
`docs/branch-conventions.md` on `tooling` and the branch-layout note both
already said the flow is one-way and that `tooling` stays separate by Matthew's
decision. The 16-conflict figure is irrelevant because the merge is not the
operation. Take wanted commits one at a time; never merge `main` into `tooling`
either.

**Where the campaign's lines actually went**, since this was misremembered in
conversation. Net Lean change `a32bda1..HEAD` is **−5,333**; `LaxLogic/PLL/UI/`
is **−1,335 of it, a quarter.** The rest is the FRJ soundness and saturation
files, the LJF focusing line, and `tools/`. And `LaxLogic/PLL/UI/` is **not** in
`wip/` — it is inside the `LaxLogic` library, a default target, so CI compiles it
on every push.

**One thing for Matthew that this turned up.** Five sorried declarations from the
*halted* UI route sit in the shipped library, not in `wip/`:

```
LaxLogic.PLL.SemUI.SemUILayered :: PLLND.SemUI.amalgamation
LaxLogic.PLL.SemUI.SemUIHenkin  :: PLLND.SemUI.amalgamation_assembled
                                :: PLLND.SemUI.wit_force
                                :: PLLND.SemUI.wit_pbisim
LaxLogic.PLL.SemUI.SemUIChar    :: PLLND.SemUI.layered_of_frag_agree_W
```

Moving `SemUI/` to `wip/` would be a small clean change and is his call. The
other two library sorries (`Obligation.Examples.{sorried,downstream}`) are
deliberate demonstrations with pins and should stay.

## 2026-10-05 (later) — the branch landscape closed down: 35 remotes → 29, two left

Full detail in `docs/branch-map-2026-09-16.md` §"2026-10-05 — the map after the
retirements", appended rather than rewritten so the original prediction record
survives.

**Only two branches in the repository are now ahead of `main`**: `tooling` (5
genuinely absent commits, both sets optional) and `publication/core` (13 commits,
424 conflicts, needs adjudication not merging). Everything else is finished.

**Merged:** `ljfo-dev`, one commit, `docs/ljfo-cost-review.md` (241 lines, no
Lean, no conflict) — a reviewer's note on the LJF◯ edit-compile loop, topical
again because this campaign measured that loop from the other end.

**Retired from `origin`:** `syntax-reorg`, `FRJX`, `ljfo-dev` (all true ancestors
of `main`), `blueprint-recipe` (ancestor of `tooling`, which stays),
`paper/closed-fragment-ladder` and `toolchain-main` (not ancestors of anything
surviving, so both **tagged** `retired/<name>` and pushed before deletion, per
SOUL.md's rule to archive rather than delete).

**`blueprint-dev-chapter` deliberately kept**, though safe to delete: Matthew's
main clone is checked out on it at `067457c`. Switch that clone to `main` first,
then it can go.

**Cherry-picked from `tooling`** (never merged, in either direction — his
instruction): `c829aa8`, `bfeab28`, `144469c`, `0092df4`. The method lesson is
worth more than the picks: **`git cherry` is patch-id based and is not
sufficient to choose them.** Of the 13 it marked absent, testing by CONTENT
showed `7687079` was a no-op and `e888a3c` would have *regressed* `main` by
deleting its `wipa`–`wipd` skips. Test each candidate against `main`'s content
before picking.

**Rescued:** `wip/cutinv_screen.lean` + `cutinv_screen_cert.lean`, untracked in
an agent worktree since 2026-09-05 and holding a kernel-checked **REFUTED**
verdict on `PolInv`, the route by which `CutInv` — the single typed obligation
`wip/ui_routeB_n3.lean` proves N3 backward and N6 relative to — reaches the
bridge. Plus two vacuity results for `CutInv` at lax implication and conjunction
goals. Nothing in the repository recorded that these existed.

**"Aligning the other agents" was measured and rejected**: 31 of 35 worktrees are
ephemeral `agent-*`, and exactly one had been touched in fourteen days. Nothing
can depend on an uncommitted file, and of ~270 of them only 6 `.lean` files held
content absent from `main`. The one branch worth aligning is `tphols`, which is
Matthew's.

## 2026-10-09 — a manager session; worktrees measured; the site, the papers and Lean certify

A LaxLogic manager session (Matthew, 2026-10-09) took stock of the sessions
and worktrees, and merged and published the day's work.  The record of each
step is in the PRs and commits named here.

**Worktrees and disk.**  `du` overstates APFS clones: removing four clean
prover-toolkit subagent worktrees (≈62 GB by `du`) freed 2.6 GB, and ten FRJW
subagent worktrees (≈113 GB by `du`) freed 8 GB, each with Matthew's explicit
exception to the 2026-07-20 veto.  Never justify a removal by `du`; measure
`df`.  Unused elan toolchains v4.32.0/.1/.2 and v4.33.1 freed 11.4 GB.  The
remaining large disk users are outside Lean.  The FRJW session banked its
worktrees' useful files first (`frjw-dev` 1b9c2af, merged).  Removing the
remaining agent worktrees was blocked by the auto-mode safety check and is
left to Matthew.

**Certified computation.**  `docs/certified-computation-findings-2026-10-09.md`:
the oracle pattern, the two costs of fuel (materialising `decideFuel`'s domain;
the fuelled engine searching failing branches, `PROGRESS.md` §10), and the
harness parameters.  Shared harness: `github.com/fairflow/lean-certify`
(v0.1.1), a Lake dependency.  `CertifyAdoption.lean` packages
`FinCM.checkB`/`not_provable_of_check` unchanged (branch certify-adoption, merged
as f6bcb43).  Stage 2, `LJF/OCheckDeriv.lean`: fuel-free derivation-tree
certificates for LJF◯, `provable_of_checkDeriv` [propext],
`laxND_of_checkDeriv` [propext, Quot.sound]; exemplars under 40 ms against
17.7–30.5 s for the f=44 fuelled search; corrupted trees pinned false (PR #28,
4de06e9).  Rule 8 (fragment first) waived for it by Matthew.

**The site.**  https://fairflow.github.io/lax-logic-in-lean/ is deployed from
`main` by manual dispatch only.  It now carries the Blueprint (root), the two
papers (`/clp-paper/`, `/lax-paper/`, HTML only) and five explorers (`/tools/`,
`scripts/ci-papers.sh`; the lattice explorer is `rn-catalogue.html` v27).  New
Blueprint chapter *Notation*; *Tools* gained `lake exe pll`, `pll_g4c`, Lean
certify, the prover toolkit (status: hosted route not working, shim incomplete)
and the skills (PR #22).  Rendered signatures now print short names and the
library's notation: each document opens its namespaces (PRs #24–#26, from the
Blueprint documentation session); qualified names in the CLP PDF 1,345 → 3,
on the Blueprint 1,191 → 244.  A pull request's Pages run builds without
deploying, so it is the test for a Blueprint change.

**CI.**  Full-history checkout (the README-figures check had failed on every
push since 9783484); `LeanCertify` added to `scripts/check-imports.py`; an
LJF◯ build step (`LJF.OSearch LJF.OBridge LJF.OCheckDeriv`), pull requests
only, since it costs 9–35 min.  The whole LJF lib is not built: `OFuelPFam`
is 25–28 min and 17.8 GB.

**Open.**  0333c19 (`freshFor` fix) is still not on `main`.  Optional Blueprint
follow-ups: `open PLLND` in the FRJW chapter; shorter `(lean := …)` labels; a
public statement in `LaxLogic/PLL/Timing/Constraints.lean` mentions private
constants.  Merged remote branches awaiting deletion: certify-adoption,
checkderiv, blueprint-notation, clp-open-namespaces, laxpaper-open-pllnd,
blueprint-open-namespaces, ci-ljf.

## 2026-10-14 — the amalgamation lemma PROVED at level 4ν + 2; the semantic route's gap is now its second step

Branch `semui-amalg-push`, cut from `main` at 04fd908.  Full record:
`docs/semui-amalgamation-2026-10-14.md`.

**PROVED.**  `LaxLogic/PLL/SemUI/SemUILayeredAmalg.lean`, 73 declarations, none
sorried, pins in-file, `[propext, Classical.choice, Quot.sound]`:

    amalgamationE : SubClosed X → (∀ a, a ≠ p → prop a ∈ X → A a) →
      (B : LayeredBisimE A K M) → B.Z (4 * nu X + 2) k₀ m₀ →
      ∃ N (C : PBisim p M N) n₀, C.Z m₀ n₀ ∧ ∀ φ ∈ X, (N.force n₀ φ ↔ K.force k₀ φ)

and `amalgamation_strong` for `LayeredBisim (· ≠ p)`.  This is the lemma
`SemUILayered.amalgamation` leaves open, from the weaker escape form of the
link and protecting only the atoms of `X`, at twice the budget.

**OPEN.**  The level `2·ν + 1`.  `SemUILayered.amalgamation` is untouched and
still a `sorry`; no proof term uses it.  Uniform interpolation for PLL.

**How.**  (i) Every world has an `Rₘ`-successor that is `X`-rigid (its
`Rₘ`-successors force the same `X`-formulas), and a rigid world refutes in
place every `◯ξ` it lacks, so the same-theory forward `◯`-case that stopped the
witnessing-triple construction never needs a second move.  (ii) The amalgam
has two kinds of world, normal (reservoir `4d+2`, current `4d+1`) and rigid
(reservoir `4d+2`, rigid pair `4d`, current `4d−1`); an `Rₘ`-move of `M` out of
a rigid world is answered from the rigid pair by transitivity, with no decay.

**Method.**  Statement first, refutation stage second (`METHOD.md`).  The
refutation tool, `scripts/semui_fibres.py`, decides the lemma exactly on finite
poset models through a greatest-fixpoint characterisation of the realisable
closure-types.  On three designed families the level at which types can still
differ never exceeds 3 against budgets of 7 to 15.  That margin, and a check
that two kinds of type suffice (8,602 cells, 0 differences), fixed the design
before a line of Lean; the proof then elaborated at the first attempt.

**What it does to the route.**  Steps 1 (fragment finiteness) and 3
(amalgamation) are PROVED.  Step 2, agreement ⟹ link, is REFUTED in the escape
form step 3 consumes (`pair_escape_not_from_agreement`, 2026-07).  The gap is a
mismatch of notions: the bisimulations of this development see `Rₘ`-structure
no formula sees.  §6 of the record proposes running the route in the subframe
semantics, `x ⊩ ◯φ ⟺ ∀ y ≥ x, y ∈ S → y ⊩ φ`, where step 2 is standard and
step 3 is this proof with less in it.  NOT BUILT and not started: the UI search
was halted on 2026-09-06 and this needs Matthew's word.

**Iemhoff.**  arXiv:2209.08976v2 (21 Aug 2026) withdraws the uniform
interpolation theorem: the G3iLL/G4iLL equivalence needs closure under
contraction, which she does not have.  `G4Gap.lean` (2026-07-08) answers her
open question negatively.  Contraction is used once, to make G4iLL balanced,
and the gap is not local (record, §7).  `docs/second-order-pll-survey.md` §0
items 2 and 10 still cite her result as established and are now wrong.

**Ledger.**  73 rows added by running `scripts/ledger.lean` on the one module
and merging; 29,710 → 29,783 rows, 606 → 607 modules, `23 sorryAx / 2
native_decide` unchanged.  The estate was NOT rebuilt for this; CI's
`--built-only` check is the confirmation.

Then, at the manager's request and in the same PR, the seven rows owed since
PR #42 for `LaxLogic.PLL.Semantics.CtxCompletenessIPL`, by the same route:
29,790 rows, 608 modules, taints unchanged.  Checked the other way round: a
fresh run of `scripts/ledger.lean` over all 144 listed modules the root imports
reproduces the record's 6,190 rows for them exactly, and reports 7 additions
against the record one commit earlier.  The one-module route is sound for a
LEAF module or a module nothing has changed under; it is not a substitute for
`--update` after a change to shared definitions.

## 2026-10-14 (later) — the second-order survey corrected for Iemhoff's v2

Branch `survey-iemhoff-v2`, cut from `main` at 5f4b5a7.  Docs only, no build.

`docs/second-order-pll-survey.md` no longer says that Iemhoff 2024 proved
uniform interpolation for PLL.  §0 items 2 and 10, §2.5(i) and (vii), §3.5,
§3.7(c), §4 item 5, §5.4 and §6 now say it is OPEN, citing the erratum of
arXiv:2209.08976v2 (21 Aug 2026) and `LaxLogic/PLL/G4/G4Gap.lean`
(`PLLG4Gap.sc_but_not_G4`, `contraction_not_admissible`, `cut_not_admissible`).
Verified at source: the v2 abstract and §§2, 4, 6.8 of the v2 PDF; her 2020
note, arXiv:2011.11847v2, whose Theorem 3.4 carries the contraction hypothesis
and says its first arXiv version omitted it.  §2.5(i) also corrects the memo's
description of G4iLL: G4ip plus FOUR rules (R◯, L◯, R◯→, L◯→), not two.
`docs/pll2-plan.md`'s correction note now says the survey has been corrected.

**Not fixed, for Matthew.**  §0 item 10 and §3.7(c) still count "L◯ consumes
rather than duplicates" as evidence for UI.  The repaired complete calculus
`G4c` keeps the box in L◯ and keeps the implication in L◯→ (calculus map,
"`G4h` / `G4c`"), so the evidence is weaker than the memo says.  Rewording it
changes the memo's heuristic conclusion, which is a decision for Matthew.

**Found.**  `docs/semui-amalgamation-2026-10-14.md` is an EMPTY file on `main`
(blob e69de29, committed so in 56eeceb, PR #53); the copy in the `merge-main`
worktree is empty too.  The §2026-10-14 entry above and `docs/next-session.md`
cite it as the record, including its §§6–7.

## 2026-10-14 (later) — PLL is complete for subframe models; the literature on the `Rᵢ`/`Rₘ` models

Branch `subframe-semantics`.  Matthew's two corrections first, recorded so they
are not repeated: (1) the amalgamation lemma was NOT "the only thing standing in
the way of UI", whatever an earlier session told him: the record already showed
step 2 of the route refuted in every form step 3 can consume, and the July
status report listed `amalgamation` as dead and step 2's `Rₘ`-clauses as open.
I should have said so before proving it.  (2) The `2·ν + 1` constant: he holds
that it was what was needed; my reading is that only the fragment's size
depends on it.  Unresolved; he may have a use for the constant in mind.

**PROVED.**  `LaxLogic/PLL/Semantics/Subframe.lean` (31 declarations, none
sorried): `SubframeModel.derivable_iff_valid`, PLL is sound and complete for
subframe models (`x ⊩ ◯φ ⟺ ∀ y ≥ x, y ∈ S → y ⊩ φ`, no fallible worlds), by
two translations through the existing theorems (Matthew's suggestion): a
subframe model is a constraint model with one added fallible top; a finite
constraint model is a subframe model on its non-fallible worlds with `S` the
`Rₘ`-final ones.  Record: `docs/semui-amalgamation-2026-10-14.md` §9.

**Literature, checked against the papers** (record §9): subframe models are
Goldblatt's J-spaces with point-generated covers, and on finite models F&M 1997
Thm 3.5's translation lands exactly there.  Benton–Bierman–de Paiva 1998 §7 use
two-relation `∀∃` models without fallible worlds, crediting F&M 1995.  NOT
verified: whether Goldblatt's 1981 J-frames are the `Rᵢ`/`Rₘ` models (Matthew's
recollection; his text was not available).  If they are, Matthew wants
Goldblatt's name for them kept.

**Next, on Matthew's word:** step 2 for subframe models (bounded bisimulation
from agreement, by characters), refutation-first with an extended
`scripts/semui_fibres.py`.

**Ledger.**  31 rows by the one-module route; 29,821 rows in 609 modules;
`23 sorryAx / 2 native_decide` unchanged.

## 2026-10-14 (later still) — step 2 of the route PROVED in the subframe semantics

Branch `subframe-layered`.  Goal set by Matthew: "complete step 2 as a fresh
route to UI for PLL".  Record: `docs/subframe-step2-2026-10-14.md`.

**PROVED.**  `LaxLogic/PLL/SemUI/SubframeLayered.lean` (93 declarations, none
sorried).  With `≡ᵣ` agreement on the formulas of crank ≤ r over a finite `V`
and `⇄ₙ` linkage at level n by a layered bisimulation over `V` (atoms,
`≤`-forth/back, `S`-forth/back along `≤ ∩ S`):

    w ≡_{3n+1} w'   ⟹   w ⇄ₙ w'   ⟹   w ≡ₙ w'

(`layered_of_agree` `[propext, Classical.choice, Quot.sound]`,
`agree_of_layered` `[propext, Quot.sound]`).  The ◯-free (IPC) instance first,
rule 8: `w ≡°_{n+1} w' ⟹ w ⇄°ₙ w' ⟹ w ≡°ₙ w'` (`layeredI_of_agree`,
`agreeI_of_layeredI`), using representatives with every `◯ψ` erased to `⊤`.
Designed cell `S_clause_needed` (no axioms): two one-point models differing in
`S` are `≤`-bisimilar at every level and separated by `◯⊥`.

The proof is the Hennessy–Milner character argument: `θ⁺ ⊃ θ⁻` for a
`≤`-move, `θ⁺ ⊃ ◯θ⁻` for an `S`-move (three ranks, not the four the record's
§6 guessed).  The constraint refutations of step 2 do not transfer: each is a
move into a fallible world, and subframe models have none.

**OPEN**, in the subframe semantics: step 3 (amalgamation; the constraint
proof consumes the escape-form link and does not port), the `∀`-side gluing,
the invariance of p-free formulas under full subframe bisimulation (easy), and
the assembly.  Completeness, which the assembly needs, is PROVED.

**Ledger.**  93 rows by the one-module route; 29,914 rows in 610 modules;
`23 sorryAx / 2 native_decide` unchanged.

**Restated later the same day** (Matthew: the chain `≡_{3n+1} ⟹ ⇄ₙ ⟹ ≡ₙ`
reads as trivial, since its two ends imply each other).  The content is that
agreement satisfies the back-and-forth clauses, for `r ≥ 1`:

    w ≡_{r+1} w',  w ≤ v           ⟹   some v' ≥ w' has v ≡ᵣ v'
    w ≡_{r+3} w',  w ≤ v,  v ∈ S   ⟹   some v' ≥ w' in S' has v ≡ᵣ v'

(`Agree.forth`, `Agree.sforth`, and mirror images), so `≡_{3n+1}` is a layered
bisimulation at level `n` (`layered_of_agree`); the invariance lemma
`agree_of_layered` is what step 3 uses to carry truth along links.  As a
bracketing bound on relations, `≡_{3n+1} ⊆ ⇄ₙ ⊆ ≡ₙ` (Matthew likes the
notation; keep it); the factor 3 is the cost of an `S`-move's character
`θ⁺ ⊃ ◯θ⁻`.  Two sharpenings
NOT checked in Lean are in the record §1.  The formulas `∀p φ`, `∃p φ` do not
change with the semantics; their semantic characterisation does (record §4).

## 2026-10-14 (afternoon) — step 3 PROVED in the subframe semantics

Branch `subframe-amalg`.  Matthew: "go ahead with step 3" (and he is
sceptical of bound calculations, which repeatedly blocked the route; every
level inequality below is an `omega` obligation the kernel checked).  Record:
`docs/subframe-step3-2026-10-14.md`.

**PROVED.**  `LaxLogic/PLL/SemUI/SubframeAmalg.lean` (110 declarations, none
sorried):

    k₀ ⇄_{3ν+2} m₀   ⟹   some p-variant N of M has a copy n₀ of m₀
                          agreeing with k₀ on every formula of X

(`amalgamation`, `[propext, Classical.choice, Quot.sound]`); the ◯-free
instance at `2ν + 1`, first (`amalgamationI`); invariance of `p`-free formulas
under `p`-variants (`PBisim.force_iff`, `[propext, Quot.sound]`).

The construction is Litak–Visser's reservoir/current pairs (`3d + 2`,
`3d + 1`) plus one kind of world, the `S`-world (current pair at `3d`, both
ends `S`-points), which refutes same-theory `◯`-formulas in place.  That
replaces the `X`-rigid worlds of the constraint proof (`4ν + 2`) and saves a
level.  Tight inequality: a theory-enlarging move from a current pair at `3d`
lands on a reservoir at `3d′ + 2 ≤ 3d − 1`.

**Next, on Matthew's word:** the `∃`-side of uniform interpolation, by
assembly (record §4 has the statement and the proof; every ingredient is
PROVED).  Then the `∀`-side gluing.  OPEN: the level `2ν + 1` for PLL.

**Also in this branch:** the notation restore for the step-2 record
(`≡_{3n+1} ⊆ ⇄ₙ ⊆ ≡ₙ`), which missed PR #58.

**Ledger.**  110 rows by the one-module route; 30,024 rows in 611 modules;
`23 sorryAx / 2 native_decide` unchanged.

## 2026-10-22 — a manager session: the subframe tableau public, tools through lean-certify, the F0 rebuild, and a review

This section covers 2026-10-14 to 2026-10-22.  Matthew directed
throughout; the record of each step is in the PRs and commits named here.

**Merged since the last section.**
* #62: CI skips the Lean build for prose-only pull requests.
* #63, #67: lean-certify v0.2.1, then v0.3.0, which adds deciders:
  prover/disprover pairs, fallback pairs, a settings file and a CLI.
* #64: the Iemhoff note correction.
* #65, #66: the master bibliography `docs/references.bib`, with
  `scripts/bib-sync.py`.
* #68: `#slime` judges an index by its weak head normal form; regression
  tests added.
* #69: CLP paper 0.9.1, with references, the SWI-Prolog comparison, and
  per-paper Pages runs.
* #70: **the G4c searcher's failure memo fixed.**  It was incomplete; the
  memo is now dependency-aware.  Every negative verdict of `pll_g4c` or
  `G4cTm.find` before 2026-10-19 is not a refutation.  None after is a
  refutation either, because the searcher is `partial` and unverified: a
  refutation is a kernel-checked countermodel.
* #71: the ledger rows for #70.
* #72: CLAUDE.md now wants compiled search: `lake exe` is allowed after
  `lake build`, under a deadline.
* #73: the RNDB audit (spike S1, `docs/rndb-audit-2026-10-21.md`), and a
  documentation tidy-up.
* #74: **the subframe tableau joins the library**, in `LaxLogic/PLL/SubTab/`
  with tools in `tools/SubTab/`.
  * Closed tableaux `TCert` and finite subframe countermodels `SubCM`,
    each checked by a certifier proved sound.
  * Completeness, and `derive_of_check`.
  * All pinned at `[propext, Quot.sound]`.
  * The executables `pllfast`, `subtabdecide` and `refbench`.
* #75, open as this is written:
  * `deriveOf` / `termOf`: a closed tableau as an `LaxND` derivation, as
    data.
  * `pllfast` now proves through the tableau: the 7 benchmark proofs take
    56–63 ms per process, against up to 1555 ms by the FRJW engine.
  * The tableau's engine and producer are in the library, with an import
    closure free of `tools/` and `wip/`.  Sweep: 795 declarations, 0
    exceptions.

**Method.**  `METHOD-F0.md` (branch `method-f0`) sets out how
infrastructure that answers questions about F0 is built and steered.
Matthew's §1 (A–E) is the vision.  Decided on 2026-10-22:
* every tool is adopted as a lean-certify `Engine` and invoked only through
  the decider settings, ordered by a pre-registered comparison (gate G4);
* Lean computes, and scripts only read, report and render;
* accepted forms follow a rule: the representative is the minimal known
  member under (◯-depth, size, ◯-scope), and stable names denote classes;
* the ρ-labels are historical labels, not numbers.

**The F0 rebuild.**
* Matthew judged the current F0 build (RNDB, the ground rewrite set and a
  dozen tools) "a mess and basically unworkable".
* The plan is `docs/f0-reimplementation-plan.md` (branch `method-f0`): a
  new library on certified base facts, beside RNDB, replacing it only at
  gate G5.
* Spike S2: `docs/f0-accepted-forms-proposal.md` (branch `f0-forms-s2`).
* The first rows exist, on branch `explorer-data`, not merged:
  * the 462 cells of the ρ-order;
  * the four operation tables: 1474 cells, 0 unknown, 6248 facts.

  All are certified by the subframe tableau and checked by the kernel.

**Explorer.**  Due 2026-10-25, because Matthew takes it with him.  It is a
new page, `docs/f0-explorer.html`, built from the certified data.  The old
`docs/rn-explorer.html` is a content reference only.

**A review (2026-10-22).**  Four read-only reviewers found merging and the
mathematics consistent: no wrong PROVED claim was found.  The records were
not consistent.  In progress:
* a status sweep: FRJ◯ completeness marked REFUTED where records said
  OPEN, FRJW completeness marked PROVED, and a routing paragraph in
  TOOLS.md;
* these handover sections;
* the QLL `freshFor` fix (0333c19);
* a build of every target, including the targets outside the default
  build.

**Done items from earlier sections.**
* The seven merged branches that §2026-10-09 listed as awaiting deletion
  are gone from origin.
* `docs/semui-amalgamation-2026-10-14.md` is no longer empty; #55
  restored it.
* The survey correction of §2026-10-14 (later) merged as #54.

**Open.**
* The ledger refresh.  #69, #73, #74, `LJF.OCheckDeriv` and
  `CertifyAdoption` are not yet recorded, and the refresh needs a full
  estate build.
* Promoting the finished `wip/` results, the `checkClosed` family first.
* The repository has no LICENSE.  The Apache 2.0 decision exists only on
  `publication/core`; this is Matthew's decision.
* The repository ruleset "No delete" covers all branches and blocks
  branch deletion.

## 2026-11-19 — the subframe tableau as an instance of the proof explorer; the Lean certify dependency becomes proof-tools

Branch `lax-proof-tools` (durable, by agreement with Matthew the same day).

**What.**  The subframe tableau is now also usable a move at a time, as an
instance of the proof explorer of
[proof-tools](https://github.com/fairflow/proof-tools) (`ProofTools.Explore`).
* `LaxLogic/PLL/SubTab/Explore.lean`: `Move` (the twelve rules, each named
  by its formulas), `Move.rule` and `step` (the conditions and premises of
  `check`), the proof system `STab`, and the passage both ways between a
  derivation of the explorer and a closed tableau (`cert`, `ofCert`).
  PROVED, `[propext, Quot.sound]`: `check_cert_of`, `sound`, `check_cert`,
  `cert_ofCert`, `holds_of_der`, `complete_script`; `yesScript` is the
  certifier whose certificate is a script.
* `ExploreEngine.lean`: the engine with scripts on the yes side.
  `ExploreTactic.lean`: the tactic `subtab`.  `ExploreTest.lean`: tests,
  every message pinned.  Library `SubTabExplore`, outside defaultTargets.
* `Play/SubTab.lean`: exercises for Matthew to type (his file).
* `LaxLogic/PLL/SubTab/campaign/`: the campaign's record, written after the
  fact, and the report of this stage.

**The dependency.**  `lakefile.toml` requires `proof-tools` in place of
`lean-certify`.  proof-tools carries the library `LeanCertify` over with
the same module names, so a project requires one of the two.  Its
`LeanCertify` is lean-certify's `main` (later than the tag `v0.3.0` that
was pinned here: `Certify.Fixpoint`, and lint rules R3 and R4 as revised).
`TOOLS.md` §8 has the row.

**Open.**
* The pin is a commit of proof-tools' branch `proof-tools-home` (its pull
  request 3); move it to `main` there once that is merged.
* The full exploration (stage 4 of the campaign): the alternatives kept in
  view where `impR` and `boxR` drop formulas; a countermodel of the current
  goal from `solve`, from the tactic; the tutorial.  Not started.
* `ofCert (cert d) s _ = d`, the other round trip: OPEN, not attempted.

## 2026-12-17 — constant circuits and Medvedev's logic of singleton problems (F&M 1997, §7.2)

Branch `medvedev-circuits` (durable, by agreement with Matthew the same day).

**What.**  `LaxLogic/PLL/Semantics/Circuits.lean`, in the library.  The last
paragraph of §7.2 says, without proof, that in a constant circuit `◯M` is
equivalent to `M`, and that validity in all constant circuits, and in the
lattices `(℘(𝔹ⁿ), ⊇)` under regular valuations, is Medvedev's logic of
singleton problems.

PROVED, within `[propext, Classical.choice, Quot.sound]`, pins in the file:
* `constant_somehow_iff`: `◯M` and `M` hold at the same worlds of a constant
  circuit.
* `lattices_iff_singleton`: the claim for the lattices, as printed.
* `constantCircuits_iff_singleton`: the claim for circuits, with `a = 0` read
  as `¬(a = 1)`.
* `constantCircuits_of_singleton`: one inclusion, for every reading.
* `finiteProblem_iff_schematic`: a formula is in `ML` (finite problems) iff all
  its substitution instances are in the singleton logic.
* `finiteProblem_iff_kripke`: `ML` is the logic of the frames of nonempty
  subsets of a finite set, ordered by `⊇`, under all persistent valuations
  (Medvedev 1966, as reported by Ciardelli 2009).
* `finiteProblem_of_derivable`: `ML` contains every theorem of PLL with `◯` read
  as the identity, so every theorem of IPC.

`LaxLogic/PLL/Semantics/CircuitsLax.lean` does the rest of §7.2, with time:
the refinement semantics and Propositions 7.4 and 7.5 (`circuitValid_iff`,
`prop_7_4`, `prop_7_5`); `◯A` is `∃ t ∀ V` and `¬¬A` is `∀ V ∃ t`; `◯` is
eliminable when there are finitely many executions (`somehow_eliminable`) and
not definable once a step can come arbitrarily late (`somehow_not_definable`);
of the three schemas of Figure 3, circuits validate two and refute the third
(`unitDelay_refutes`).

REFUTED: the claim for circuits with `a = 1` and `a = 0` as independent
constants `p`, `q`.  `¬(p ∧ q)` is valid in all constant circuits and is not in
the singleton logic (`literal_reading_refuted`).

**Sources.**  The Bamberg preprint of the 1997 paper.  The definition of a
finite problem is from secondary sources: Medvedev 1966 and Miglioli et al.
1989 were not consulted, and nothing here concerns the axiomatisation `F_cl`.

## 2026-12-17 (afternoon) — the logic of all circuits

Same branch.  Request: define the semantics with unbounded delays, find an
axiomatisation or show there is none, settle completeness and decidability.

**Definition.**  `UnboundedValid φ` (`CircuitLogic.lean`): one solution of `φ`,
delays included, works for every execution.  Equivalently `φ` is valid in all
circuits (`unboundedValid_iff`).  `SchemValid φ` (`CircuitSchematic.lean`): all
substitution instances of `φ` are `UnboundedValid`.  The two differ
(`not_substitution_closed`), and they behave in opposite ways.

PROVED, within `[propext, Classical.choice, Quot.sound]`, pins in the files:
* `cirD_iff`: PLL with the seven axiom schemas `CAx` (side conditions: no `∨`,
  or no `∨` and no `◯`) is sound and complete for `UnboundedValid`.
* `unboundedValid_iff_frames`, `decUnboundedValid`: finite frames, and a decision
  procedure that runs.
* `unboundedValid_iff_universal`: one circuit, all executions, is enough.
* `disjunction_property`.
* `unboundedValid_subst`: `UnboundedValid` is closed under substitution of formulas
  without `∨` and `◯`.  With `∨` or `◯` it is not (`not_substitution_closed`,
  `not_somehow_substitution`).
* `schemValid_iff_finiteProblem`: on `◯`-free formulas `SchemValid` is `ML`.
* `schemValid_iff_frames` (`CircuitSchematicFrames.lean`): `SchemValid`, with
  `◯`, is the logic of the finite models `upModel 𝒱`.
* `erase_axiomatises`: erasing `◯` turns axiom schemas for `SchemValid` over PLL
  into axiom schemas for `ML` over IPC.
* `not_schemValid_iff`: `φ` fails iff some instance fails, and validity of an
  instance is decidable.

CONDITIONAL on cited theorems that are not in Lean:
* `SchemValid` has no finite list of axiom schemas over PLL
  (`schemValid_not_finitely_axiomatised`; hypothesis `mss` is Maksimova,
  Skvortsov and Shehtman, Dokl. Akad. Nauk 245.5 (1979)).
* `SchemValid` is undecidable and has no r.e. axiomatisation, if `ML` is
  undecidable (arXiv 2609.11576, Pawlowski; arXiv 2609.13359, Almeida and
  Knudstorp; both preprints of September 2026, not checked here).  The reduction
  is the identity on `◯`-free formulas; this step is on paper only.

OPEN: whether the seven schemas are independent; the complexity of
`UnboundedValid` (the procedure runs through all pairs of sets of subsets of the
atoms); an explicit infinite axiomatisation of `SchemValid`, if `ML` has one.

## 2026-12-18 — the PST campaign: St axiomatised, independent, decided with certificates; the paper

Branch `medvedev-circuits` (pull request 132).  The command
`/calculus-campaign` on the logic of all circuits with unbounded delays, and
a paper in the style of Fairtlough and Mendler 1997.  The record is
`LaxLogic/PLL/PST/campaign/`; read `report.md` (the closing page) first.

**The logic.**  `UnboundedValid` is M. Mendler's Propositional Stabilisation
Theory (Logic J. IGPL 8(6), 2000) without his exclusion axiom.  The
calculus of the paper, St, is `LaxND` with six axiom schemas (`StD`,
`PST/StatementsSix.lean`): the seventh schema of 2026-12-17, *wait*, is
derivable from *bounded*.

PROVED (statements in `PST/Statements*.lean` committed before their proofs,
theorems joined in `PST/Results.lean`, every one in
`campaign/statements.md` with its axioms): completeness of St
(`stComplete`); PST with exclusion axiomatised (`pstComplete`,
`pstCompleteInjective`; Mendler asks for this in his §5); the ◯-free
fragment axiomatised over IPC and Mendler's conjecture (`fragmentComplete`,
`mendlerConjecture`); Mendler's Theorem 4.10 (`mendlerStandard`); the finite
model property; his Propositions 4.1 and 4.2; each of the six schemas
independent of the others, and *wait* not (`independenceClassified`,
`waitNotIndependent`, REFUTED form of the first statement).

**The explorer.**  St as an instance of proof-tools' explorer: the tactic
`pst` (library `PSTExplore`), `Play/PST.lean`, and a tutorial page held to
100 pins by `scripts/pst-tutorial-pins.py` (`campaign/tutorial.md`, 20
exercises in `Play/PSTExercises.lean`, solutions in
`PST/TutorialTest.lean`), with a user's guide.

**What runs** (library `PSTRun`, `PST/Run/`): a certifier of countermodels
`Run.no` within `[propext, Quot.sound]`, a decision `Run.validB` that the
kernel runs, and the theorem that one of the two always answers
(`oneSideAnswers`).  The producer is `pstrun` (`tools/PSTRun.lean`, core
Lean).  Frontier: `campaign/measurements.md`.

**The paper**: `PSTPaper/`, "An Axiomatisation of Propositional
Stabilisation Theory", by Matthew Fairtlough and Michael Mendler (authors at
Matthew's word), version 0.2, built with `scripts/pst-paper.sh`.  Contact
with Mendler is Matthew's.

**Axioms.**  `collectAxioms` can under-report from Lean v4.30 (lean4 issue
15226).  An independent walk without a cache agreed with it on every
constant of `LaxLogic.PLL.PST.*` (1704), `LaxLogic.PLL.Semantics.*` (772)
and `LaxLogic.PLL.Syntax.FinsetKit` (55).

**Open**: a cut-free calculus and proof search for St; the complexity of
validity; a proof system that computes bounds.  Not goals of the campaign.

The session paused at 17:56 when Fable credits ran out and resumed on Opus
5.5; `campaign/PAUSED.md` is the note of that pause, now historical.

## 2026-12-19, 17:36 GMT — PST: effective versions, the tiling reduction as a program, paper 0.8

Branch `medvedev-circuits`.  Records: `LaxLogic/PLL/PST/campaign/`
(`decisions.md`, `statements.md`, stage 5, tasks 10 to 12).

- **Task 10**: the canonical-formula criterion of Almeida and Knudstorp
  (their Theorem 2.16) PROVED for our ML, `Undec.canon_criterion`.
- **Task 11** (`PST/Effective/`): ML is `Π⁰₁` with a decidable matrix
  (`Eff.ml_pi1`); a refutation is checked by a program whose soundness is
  within `[propext, Quot.sound]` (`Eff.check_sound`); a producer of
  certificates (`Effective/Search.lean`).
- **Task 12**: their reduction from periodic tiling as our own program
  `Φ(W)` (`Effective/Tiling*.lean`, `Effective/Results.lean`); PER is
  `Σ⁰₁` (`Tiling.per_sigma1`); Theorem 10.1 PROVED given their
  Propositions 8.5 and 9.4 as hypotheses (`Tiling.tiling_reduction`).
  Those two propositions are derived for our objects LOCALLY ONLY
  (`_out/akbridge/TilingBridge.lean`, copy in
  `~/Downloads/papers/pst-campaign/ak-bridge/`): it imports their Lean,
  which has no licence; tracking it is Matthew's decision.
- **`atomName`** (`Semantics/Circuits.lean`) rebuilt by `++`: within
  [propext] (was choice-tainted through core's `String.toList`).
- **Paper 0.8** (`PSTPaper/`, `scripts/pst-paper.sh`): Section 8,
  "Axiomatisation and decision", now Theorems 8.12 to 8.16; notation for
  `Φ`, `ρ_W`, `P_W` in `PaperKit/Math.lean` (`pstCase?`).
- **Not sent**: the draft to Paweł Pawłowski,
  `~/Lean/built/pawlowski-ghent/pawlowski-ghent.eml` (dates to fill;
  Matthew sends).
- **Still OPEN**: the undecidability of ML as a Lean statement (needs
  Gurevich–Koryakov); a constructive core of U1.
