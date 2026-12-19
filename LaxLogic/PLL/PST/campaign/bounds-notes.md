# PST, stage 5, task 6: a calculus whose proofs compute bounds (notes)

Brief: `brief-5-6.md`.  Statements: `LaxLogic/PLL/PST/Bounds/Statements.lean`
(namespace `PLLND.PST.Bounds`), committed before any proof.  Proofs in
`LaxLogic/PLL/PST/Bounds/`.

## 2026-12-19 04:37 GMT. The statements, and why they have the form they have

**Reading of Mendler's elementary formulas.**  The grammar in the preprint
(line 348) lost its Greek letters and the `◯`.  What survives:
`true | false | a = 1 | a = 0 | _ | _ ∧ _ | _ | φ ⊃ _`, then "where [χ] is
non-informative and φ arbitrary", and "every non-informative formula is
elementary".  Non-informative is defined in the prose: `|χ|` is
order-isomorphic to `1`.  In the library `|χ|` is a type, and the formulas
whose type has one element up to the values of functions are
`χ ::= p | ⊥ | χ ∧ χ | φ ↠ χ` (`NonInf`).  Proposition 2.2 (the valid bounds
form a complete lower semilattice) fails for `◯◯a` (his own example) and for
`∨` (his remark), and holds for `◯χ` with `χ` non-informative (the delays
are a set of naturals closed upwards).  So the reading is

    ψ ::= p | ⊥ | ψ ∧ ψ | φ ↠ ψ | ◯χ          (`Elementary`)

with `φ` arbitrary and `χ` non-informative.  `⊤` is `⊥ ↠ ⊥`.

**Hypotheses are positions.**  Mendler writes `c₁ : φ₁, …, cₙ : φₙ ⊢ c : ψ`;
the bounds belong to positions.  `LaxND`'s rule `iden` names a formula, not
a position, so `extract` reads a hypothesis at its first position (`look`,
by the decidable equality of formulas).  Two hypotheses with the same
formula and different bounds cannot both be used; the fragment of B4 asks
for pairwise distinct hypotheses for this reason.

**Uniform validity.**  `UValid φ c`: `V ⊨ c : φ` for every reading and every
execution.  `UnboundedValid` lets the bound depend on the reading; a bound
computed by a calculus does not, so `UValid` is the notion here.

**What the brief's B2 says, and what is stated.**  "Below every valid bound,
for an injective reading" is too weak a hypothesis: an injective reading
may read `p`, `q` as `a = 1`, `a = 0` (one signal, two values); then `◯p ∧
◯q` never holds and every bound of the cell is valid, the constant `0`
included.  So `CellMaxLeastFor` asks for two signals, `CellMaxLeast` for
`p ≠ q` and uniform validity, and `CellMaxLeastInjective`, the brief's form,
is stated to be refuted.

**The designed cells.**
1. `cell p q = ◯p ∧ ◯q ↠ ◯(p ∧ q)`: least bound `max`; `LaxND` extracts
   `s + t` (evaluated: `(3, 5) ↦ 8`; with `join`, `5`).
2. Mendler's `◯◯a`: for the execution where `a` switches on at 10, the
   bounds `(0, 10)` and `(10, 0)` are valid, `(0, 0)` is not.
3. `predCell = ◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)`, found while fixing the fragment
   of B4.  It is elementary.  Its least uniformly valid bound is
   `s ↦ s - 1` (hand proof: at the step before `a` is stable, if `b` fails
   there then `b ↠ a` holds there, since at every later step `a` holds, so
   the premise gives `b`; and the execution with `a` from `s` and `b` from
   `s - 1` refutes `s - 2`).  Every bound extracted from `LaxND`, or from
   `LaxND` with `join` (max) and `race` (min), is positively homogeneous in
   the input delays (doubling every input delay doubles every output delay),
   and `s ↦ s - 1` is not.  So no calculus of this kind is intensionally
   complete for the elementary formulas: Mendler's conjecture, read with
   discrete time, needs a calculus whose extraction has a unit step.  To be
   proved: `ElementaryComplete` REFUTED, through a homogeneity lemma for
   `BND` (a logical relation that multiplies delays by 2).

**The fragment of B4**, fixed before any proof: `horn Ps Q`,
`◯P₁ ↠ … ↠ ◯Pₙ ↠ ◯Q` with lists of atoms read as conjunctions, the `Pᵢ`
pairwise distinct.  The least bound, on paper: `max` over `q ∈ Q` of `min`
over the `i` with `q ∈ Pᵢ` of the delay `sᵢ`.  `join` computes the `max`,
`race` the `min`; `LaxND` alone cannot (cell 1).

**B3, on paper.**  Explicit realisers for *noFail*, *orDist*, *linear*
(`join` of both cases at the default bound, by linearity on one orbit),
*wait* (`delayBy` the delay of `◯A`; the flat parts of `D` hold by the
second case, with a bound of `std C` that exists on each orbit), *bounded*
(the conclusion is flat), and *split* when `A` is non-informative (the side
taken at the default bound of `A`).  *split* with `A = ◯a` has no continuous
realiser: for `F_N(n) = left if n < N else right`, every valid realiser
must answer right (the execution with `a` from `N`, `p` from 1, `q` always),
and for the pointwise limit `F_∞ = left` it must answer left.  A definition
without choice is computable, hence continuous, so this instance has no
realiser given by such a definition (a statement about definitions, outside
Lean; what Lean checks is `¬ SplitContinuousRealiser`).  *delay*: the
realiser of *linear*'s form (fixed arguments for the two cases) fails on
paper, and a sequence argument suggests no continuous realiser; not stated
as a goal.

## 2026-12-19 04:54 GMT. Results: B0 to B4 checked, files and verdicts

All files in `LaxLogic/PLL/PST/Bounds/`; each ends with `#axioms_within_file`
and passed it.  Checked with `lake env lean -M 8000` and built by target
(`Basic`, `Cells`, `Realisers`, `Conjecture`, `Horn`); every check printed
nothing (no error, no warning, no sorry).  Pins below are `#print axioms`.

| goal | statement (in `Statements.lean`) | verdict | theorem | axioms |
|---|---|---|---|---|
| B0 | `LePreorder` | PROVED | `lePreorder` (Basic) | none |
| B0 | `BoundMono` (Prop 2.1) | PROVED | `boundMono` (Basic) | propext, Quot.sound |
| B1 | `ExtractSound` | PROVED | `extractSound` (Basic) | propext, Quot.sound |
| B2 | `CellMaxValid` | PROVED | `cellMaxValid` (Cells) | propext, Quot.sound |
| B2 | `CellMaxLeast` | PROVED | `cellMaxLeast` (Cells) | propext, choice, Quot.sound |
| B2 | `CellMaxLeastFor` | PROVED | `cellMaxLeastFor` (Cells) | propext, choice, Quot.sound |
| B2 | `CellMaxLeastInjective` | REFUTED | `not_cellMaxLeastInjective` (Cells) | propext, choice, Quot.sound |
| B2 | `CellExtractSum` | PROVED | `cellExtractSum` (Cells) | propext |
| B2 | `CellLaxNDAboveMax` | PROVED | `cellLaxNDAboveMax` (Cells) | propext, choice, Quot.sound |
| B2 | `MendlerNoMeet` | PROVED | `mendlerNoMeet` (Cells) | propext, choice, Quot.sound |
| B3 | `RealiserSound` | PROVED | `realiserSound` (Realisers) | propext, choice, Quot.sound |
| B3 | `ExtractCSound` | PROVED | `extractCSound` (Realisers) | propext, choice, Quot.sound |
| B3 | `SplitContinuousRealiser` | REFUTED | `not_splitContinuousRealiser` (Realisers) | propext, choice, Quot.sound |
| B4 | `BNDSound` | PROVED | `bNDSound` (Basic) | propext, Quot.sound |
| B4 | `PredCellValid` | PROVED | `predCellValid` (Conjecture) | propext, choice, Quot.sound |
| B4 | `PredCellLeast` | PROVED | `predCellLeast` (Conjecture) | propext, choice, Quot.sound |
| B4 | `ElementaryComplete` | REFUTED | `not_elementaryComplete` (Conjecture) | propext, choice, Quot.sound |
| B4 | `HornComplete` | PROVED | `hornComplete` (Horn) | propext, choice, Quot.sound |

The definitions `extract`, `extractC`, `bext`, `rz` depend on `propext`
only (pin of `Statements.lean`: `[propext, Quot.sound]`); so do the
derivation builders `impIntros` and `getQ` of `Horn.lean`.  Choice enters
the theorems only through classical case splits in proofs (`by_cases`,
`by_contra`).

**How the proofs go.**
* B2, stretch: `extract_r3`, a ternary logical relation (`R3 φ a b c`: the
  delays of `c` are the sums of those of `a` and `b`), shows that every
  `LaxND` extraction is additive in the input delays.  For the cell, the
  inputs `(1,0)` and `(0,1)` need output delay at least 1 each (least bound
  `max`), so input `(1,1)` gets at least 2 > `max 1 1`.
* B2, the injective form: under the reading `a ↦ (a, true)`,
  `b ↦ (a, false)` (injective), `◯a ∧ ◯b` never holds, so the constant
  bound 0 is valid and `max` is not below it.  The intended statement is
  `CellMaxLeastFor` (the two atoms on distinct signals), PROVED.
* B3: `cv_self` (the shape conversion is the identity on equal shapes),
  `le_join` (join is an upper bound for `∨`-free formulas),
  `noninf_irrel`, `flat_linear` (on one execution, `α ↠ β` or `β ↠ α` for
  flat `α`, `β`), `std_exists` (each execution solves `std C` with some
  bound; classical), `delay_sound` (Lemma W).
* B4: `bext_rh2`, a binary logical relation (delays doubled) preserved by
  all `BND` rules (`join` gives `max`, `race` gives `min`, both
  homogeneous); with `predCellLeast` at `s = 2` (least bound 1) and the
  assumed derivation `⊑ predBound` at `s = 1` (bound 0), homogeneity gives
  `1 ≤ 2·0`.  `hornComplete`: implications, then for each `q ∈ Q` a `race`
  over the hypotheses containing `q`, then a `join` over `Q`; the bound is
  below any valid `c` because, if the delay `m` of `c` were below every
  `sᵢ` with `q ∈ Pᵢ`, the execution with `q` from `m + 1` and all else
  always true satisfies the hypotheses and refutes the conclusion
  (`horn_sem`).  `Nodup` is used because hypotheses are looked up by
  formula (first occurrence).

**OPEN.** *delay*: no realiser is claimed (`Realisable .delay _ = False`),
and no statement about it was made; the sequence argument of the previous
section is on paper only.  Mendler's conjecture beyond the Horn fragment:
for the elementary formulas the answer is negative for every calculus with
homogeneous extraction (REFUTED above); whether a calculus with a unit-step
rule is complete for them is not stated.
