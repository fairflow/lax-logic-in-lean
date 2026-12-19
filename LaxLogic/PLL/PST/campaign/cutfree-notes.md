# PST stage 5, task 1: a cut-free calculus for the ◯-free fragment of St

Notes of the agent of `brief-5-1.md`.  Statements:
`LaxLogic/PLL/PST/CutFree/Statements.lean`, committed `5d5d24c`.  Proofs:
`CutFree/Sound.lean` (C1), `CutFree/Complete.lean` (C2),
`CutFree/Results.lean` (C3, C4), `CutFree/Decide.lean` (a computable
decision, proved with choice; not C5).  Scratch search and cells:
`_out/cutfree/` (untracked).

## 1. The design as fixed (statements commit 5d5d24c)

Sequents `Γ ⇒ C`, `Γ : List PLLFormula`; a derivation family
`Der K Γ C : Type` with a parameter `K`, the comparison set; the calculus
of the goals is `G Γ C := Nonempty (Der (linSet Γ C) Γ C)`, `K` computed
from the end sequent.  Rules (left rules keep the principal formula):

    ax     p ∈ Γ                                    ⟹  Γ ⇒ p        (p an atom)
    ⊥L     ⊥ ∈ Γ                                    ⟹  Γ ⇒ C
    ∧L     A ∧ B ∈ Γ,   A, B, Γ ⇒ C                 ⟹  Γ ⇒ C
    ∧R     Γ ⇒ A,   Γ ⇒ B                           ⟹  Γ ⇒ A ∧ B
    ∨L     A ∨ B ∈ Γ,   A, Γ ⇒ C,   B, Γ ⇒ C        ⟹  Γ ⇒ C
    ∨R     Γ ⇒ A  (or Γ ⇒ B)                        ⟹  Γ ⇒ A ∨ B
    ↠R     A, Γ ⇒ B                                 ⟹  Γ ⇒ A ↠ B
    ↠L     A ↠ B ∈ Γ,   Γ ⇒ A,   B, Γ ⇒ C           ⟹  Γ ⇒ C
    Split  γ ∈ Γ, γ has a ∨ and no ◯,
           α, Γ ⇒ C  for every α ∈ dnf γ            ⟹  Γ ⇒ C
    Lin    α, β ∈ K, α, β, C flat,
           α ↠ β, Γ ⇒ C,   β ↠ α, Γ ⇒ C            ⟹  Γ ⇒ C

`dnf` is `nf` of `CircuitComplete.lean` without its padding: an `∨`-free
formula is its own normal form; `dnf (φ ∨ ψ) = dnf φ ++ dnf ψ`; `∧`
distributes; `dnf (φ ↠ ψ)` is the list of `(α₁ ↠ β_{g 1}) ∧ … ∧ (αₙ ↠ β_{g n})`
over the choices `g` (`choicesC`), with no `⊤` at the end.  Members of `dnf γ`
are flat when `γ` is `◯`-free.

`cl Γ C`: subformulas of the end sequent; subformulas of `dnf ψ` for each
subformula `ψ` with a `∨` (together `cl₀`); and `α ↠ β` for `α`,
`β ∈ linSet Γ C`, the flat members of `cl₀`.

### Why this and not the operator's list of local rules

The operator's design had local rules `L→∧`, `L→→`, `L∨→` and *Split* with a
flat antecedent.  Two reasons for one rule on `dnf` instead.

1. **The local list is incomplete** (found independently by the literature
   agent, `open-items-literature.md`, last section, point 4, and checked
   here by hand; NOT machine-checked, since the local list was never
   written in Lean).  The witness
   `((p ∨ q) → r) → (s ∨ t)  ⇒  (((p ∨ q) → r) → s) ∨ (((p ∨ q) → r) → t)`
   is valid (H-split; `validB` says valid, cell S6 below) and no rule of the
   list moves the `∨` of `s ∨ t` out, since the antecedent `(p ∨ q) → r` is
   not flat and `L∨→` acts only on a top-level `(A ∨ A') → B`.  A repair
   by local rules needs a rule for each depth at which `∨` can sit in an
   antecedent of an antecedent: the transformations are those of `dnf` at
   any depth.  *Split* on `dnf` does them in one step.  In this calculus
   the witness is derivable: `dnf` of the left formula is
   `[((p→r) ∧ (q→r)) → s, ((p→r) ∧ (q→r)) → t]`.
2. **A completeness proof in reach.**  With *Split* on `dnf` every left
   formula can be replaced, branch by branch, by flat members of its normal
   form, so a valid sequent reduces by invertible steps and `∨R` (chosen by
   the disjunction property of flat contexts) to flat sequents; for those
   *Lin* and G3ip are complete (section 3).

The published analogue is Fjellstad's `g3InqB` (g3ip + `HSplitL` + `Raa-at`
for InqB, Bull. Sect. Logic 2026, reported by the literature agent).
`HSplitL` with a Harrop `H` that has a `∨` is derivable here from *Split*
and cut-free rules (each member of the normal form of `H → A ∨ B` implies
`H → A` or `H → B`); this is a remark, not a checked claim.  The literature
agent's suggestion to take `HSplitL` instead was not followed, for reason
2: a syntactic cut elimination for `g3ip + HSplitL + Lin` would be new work,
while the semantic route below reuses the frame semantics and
`cutElimination` of the library.

### The comparison set `K`

*Lin* draws `α`, `β` from a set fixed by the end sequent: with `α`, `β`
ranging over the subformulas of the *current* sequent, each application adds
`α ↠ β`, a new subformula, and derivations contain formulas of unbounded
size (C4 fails).  So `K` is a parameter of the family, and `G` fixes it to
`linSet Γ C`.  The literature agent's Lemma (its Q2(b)) says that the atoms
and implication subformulas of the flat sequent suffice; `linSet` takes
all flat members of `cl₀` (also `∧`, `⊥`, and the subformulas of normal
forms), a superset, because the proof of C2 below uses every flat
subformula of the flat sequent as a level of the canonical chain.  The
search of section 5 used only atoms and implication subformulas, and found
every valid cell derivable that way, which agrees with the Lemma; the Lemma
itself is not machine-checked here.

## 2. The goals and their status (2026-12-19 00:40 GMT)

    C1  sound      G Γ C → IpcD IAx {x | x ∈ Γ} C
    C2  complete   Γ, C ◯-free → IpcD IAx {x | x ∈ Γ} C → G Γ C
    C3  cut        Γ, A, C ◯-free → G Γ A → G (A :: Γ) C → G Γ C
    C4  analytic   ∀ d : Der (linSet Γ C) Γ C, d.Within (· ∈ cl Γ C)
    C5  decision   ∃ dec, ∀ ◯-free Γ C, dec Γ C = true ↔ G Γ C  (pin: choice-free)

| goal | verdict | theorem | `#print axioms` |
|---|---|---|---|
| C1 | PROVED | `PLLND.PST.CutFree.c1` (Sound.lean) | `[propext, Quot.sound]` |
| C2 | PROVED | `PLLND.PST.CutFree.c2` (Complete.lean) | `[propext, Classical.choice, Quot.sound]` |
| C3 | PROVED | `PLLND.PST.CutFree.c3` (Results.lean) | `[propext, Classical.choice, Quot.sound]` |
| C4 | PROVED | `PLLND.PST.CutFree.c4` (Results.lean) | `[propext, Quot.sound]` |
| C5 | OPEN | (none) | |

File pins (`#axioms_within_file`): Statements and Sound
`[propext, Quot.sound]`; Complete, Results, Decide
`[propext, Classical.choice, Quot.sound]`.  Each file checked with
`lake env lean -M 8000` under `gtimeout`: no output (no errors, no
warnings, the pin passes).  The pin was watched to fail once: with a
broken proof in Complete.lean it reported six declarations depending on
`sorryAx`.

Also PROVED, not a goal: `decides` (Decide.lean): for `◯`-free `Γ`, `C`,

    Run.validB (impChain Γ C) = true ↔ G Γ C

with `[propext, Classical.choice, Quot.sound]`.  So a computable function
decides `G`; the proof uses choice, so C5 (whose claim is the pin) stays
OPEN.  With choice the bare statement `C5` would be trivial, which is why
no `c5` was stated with this proof.

C3 has `◯`-freeness hypotheses (the brief's line has none): the calculus has
no rule for `◯`.

## 3. What the proofs rest on

* **C1** (`sound`, any `K`): the `ID` API of `Results/Fragment.lean`; for
  *Split*, `dnf_equiv` (a `◯`-free `γ` and `⋁ dnf γ` derive each other in
  IPC + `IAx`), the analogue of `nf_equivI` with `choicesC`; for *Lin*, the
  scheme `IAx.linear`.  Choice-free.
* **C2**, in three stages (Complete.lean):
  - left stage (`left_stage`): *Split* on each context formula with `∨`;
    the flat members collected in `F`; invariant `IpcD IAx F ⊢ C`;
  - right stage (`right_stage`), induction on `C`: `∧R`; `∨R` with the
    disjunct chosen by `dp_flat` (the disjunction property of flat
    contexts: `⋀F ↠ C₁ ∨ C₂`, the scheme *split*, `disjunction_property`
    and `cirD_iff` of `CircuitComplete.lean`, `conservative_iff` of
    `Results/Fragment.lean`); `↠R`, then *Split* on the antecedent if it
    has a `∨`;
  - flat stage (`flat_stage`): *Lin* on every pair of subformulas of the
    flat sequent (`lin_all`); at a leaf with comparisons `Θ`, the
    canonical chain (`chain_complete`): `Le a b :⇔ IPC ⊢ Θ, F ⇒ a ↠ b`;
    levels `⊤` and the subformulas not implying `⊥`; the state of a level
    is the set of atoms it implies; truth lemma
    `Tr φ (lev ψ) ↔ Le ψ φ` (`truth`).  The sequent holds in that chain
    frame by `trueIn_of_force` and `cirD_force` (`frames_of_ID`), so it
    holds at the level `⊤`, so `IPC ⊢ Θ, F ⇒ C`.  Then `ipl_to_lax`,
    `cutElimination` (G3iLL) and `sc_to_der` (a cut-free G3iLL derivation
    of a `◯`-free sequent is a `Der` using neither *Split* nor *Lin*).
  - Choice enters through `Nonempty.some` (the premises of *Split* are a
    function into `Type`), the classical decidability of `Le` in the
    chain, and the frame semantics (`cirD_iff`, `disjunction_property`,
    `cirD_force`, `trueIn_of_force` all carry `Classical.choice`).
* **C3**: `sound`, `ID.cut`, `c2`.
* **C4** (`within_cl`): `cl` is closed under subformulas, contains the
  normal forms of its members with `∨` (those are all in `subs`, since
  members of normal forms are `∨`-free), and contains the comparisons.
  Choice-free.

### Why C5 is OPEN

A choice-free C5 needs a choice-free completeness proof.  Of the three
sources of choice above, `Nonempty.some` is removable (finite lists,
decidable equality); the other two are not without new work: a
choice-free decision procedure for IPC with its correctness proof (to
decide `Le`; the subframe tableau of `SubTab/` proves
`(∃ yes-certificate) ∨ (∃ no-certificate)` choice-free, but its producer is
`partial` and there is no Boolean decision function with a correctness
theorem), and a choice-free soundness of `IpcD IAx` for chain frames
together with a choice-free disjunction property for flat contexts.  Not
attempted.

## 4. Refuted variants and witnesses

* The operator's local list (flat-antecedent *Split*, `L→∧`, `L→→`,
  `L∨→`): incomplete by the hand argument above (witness S6).  Not
  machine-checked: the list was never written in Lean, so this is not a
  REFUTED verdict in the register's sense.
* No variant of the fixed design was refuted: every valid designed cell
  was derived (section 5), and C2 is now PROVED.

## 5. Refutation stage (designed cells), before the proofs

Untrusted search `_out/cutfree/Search.lean`, run with
`lake env lean -M 8000 --run` under `gtimeout`.  Strategy of the C2 proof:
*Split* every left formula with `∨`; right decomposition with both `∨R`
choices; at flat leaves G4ip (Dyckhoff 1992, written in the scratch file),
then *Lin* over pairs from P(F, C) = atoms and implication subformulas,
smallest first, each pair checked to lie in `K = linSet`; an invalid flat
leaf is pruned by `Run.validB` (sound by C1).  Validity by `Run.validB`
(interpreted).

| cell | sequent | valid | derived | Lin used |
|---|---|---|---|---|
| L1 | `(p→q)→r, (q→p)→r ⇒ r` | yes | yes | yes |
| L2 | `(p→q)→r, ((p→q)→p)→r ⇒ r` (p vs p→q) | yes | yes | yes |
| L3 | `(p→q)→s, (q→r)→s, (r→p)→s ⇒ s` | yes | yes | yes |
| L4 | `⇒ ((p→q)→r)→((q→p)→r)→r` | yes | yes | yes |
| S1 | `p→q∨r ⇒ (p→q)∨(p→r)` | yes | yes | no |
| S2 | `¬p→q∨r ⇒ (¬p→q)∨(¬p→r)` | yes | yes | no |
| S3 | `(p→q)→s, (p→r)→s ⇒ (p→q∨r)→s` | yes | yes | no |
| S4 | `((p∨q)→r)→(p∨r) ⇒ (((p∨q)→r)→p)∨(((p∨q)→r)→r)` | yes | yes | no |
| S5 | `(p→q∨r)→(p∨q), p→q ⇒ p∨q` | yes | yes | no |
| S6 | `((p∨q)→r)→(s∨t) ⇒ (((p∨q)→r)→s)∨(((p∨q)→r)→t)` (literature witness) | yes | yes | no |
| S7 | `(p→s∨t)→(q∨r) ⇒ ((p→s∨t)→q)∨((p→s∨t)→r)` | no | no | |
| axSplit, axLinear, orChoice1, orChoice2 (Run/FactsValid.lean) | | yes | yes | axLinear only |
| N1 | `(p→q)→r, (q→p)→s ⇒ r∨s` | no | no | |
| N2 | `⇒ (p→q)∨(q→p)` | no | no | |
| N3 | `⇒ ((p→q)→p)→p` | no | no | |
| N4 | `⇒ p∨¬p` | no | no | |

All Lin pairs used lay in P(F, C) and in `K`.  S7 (the literature agent's
second check, a non-Harrop antecedent) is not valid, so no rule should
split it in that way.  The largest closure met: orChoice2, |K| = 392,
|cl| = 154061: `cl` is quadratic in `K`, and `K` grows with the normal
forms (exponential in the nesting of `∨` inside antecedents).

Kernel checks (scratch `_out/cutfree/Kernel.lean`): validity of L2, S2,
S4 and invalidity of N2 by `decide +kernel` on `Run.validB`; with
`decides`, `G` for L2 and S4.  Result: see section 6.

## 6. Where it stands

2026-12-19 00:41 GMT: C1–C4 PROVED, C5 OPEN.  Kernel checks of designed
cells passed: `L2_valid`, `S2_valid`, `S4_valid` (`= true`) and
`N2_invalid` (`= false`) by `decide +kernel`; `L2_G`, `S4_G` (derivability
in `G`, through `decides`) with `[propext, Classical.choice, Quot.sound]`.
Last check: `lake build LaxLogic.PLL.PST.CutFree.Decide` (which covers
Statements, Sound, Complete, Results), "Build completed successfully".
The proof files and these notes are not committed (the brief allows one
commit, the statements file).

Possible refinements, not done: restrict `linSet` to atoms and implication
subformulas (the literature agent's Lemma; would shrink `K` and `cl`, and
needs a truth lemma that treats `∧` by meets rather than as levels); a
choice-free completeness proof (for C5).
