# Stage 5, task 2: a cut-free calculus for St, notes

Brief: `brief-5-2.md`.  Namespace `PLLND.PST.CutFreeO`, files
`LaxLogic/PLL/PST/CutFreeO/`.  Task 1 (the `◯`-free fragment) is
`cutfree-notes.md`.

## 2026-12-19 01:07 GMT: start

## 2026-12-19 01:19 GMT: the design as first fixed (commit 680f695)

The rules (left rules keep their principal formula; `K` the comparison set,
`K'` the bound set, both computed from the end sequent):

    ax       p ∈ Γ                                    ⟹  Γ ⇒ p      (p an atom)
    ⊥L       ⊥ ∈ Γ                                    ⟹  Γ ⇒ C
    ∧L, ∧R, ∨L, ∨R, ↠R, ↠L                            as G3ip
    ◯R       Γ ⇒ A                                    ⟹  Γ ⇒ ◯A
    ◯L       ◯A ∈ Γ,   A, Γ ⇒ ◯B                      ⟹  Γ ⇒ ◯B
    ◯∨R      D has a ∨,  α ∈ dnf D,  Γ ⇒ ◯α           ⟹  Γ ⇒ ◯D
    Split    γ ∈ Γ, γ has a ∨,
             α, Γ ⇒ C  for every α ∈ dnf γ            ⟹  Γ ⇒ C
    Lin      α, β ∈ K flat,  C OrFree,
             α ↠ β, Γ ⇒ C,   β ↠ α, Γ ⇒ C            ⟹  Γ ⇒ C
    Delay    α, β ∈ K flat,  C OrFree,
             ◯α ↠ ◯β, Γ ⇒ C,
             (◯α ↠ ◯β) ↠ ◯α, Γ ⇒ C                    ⟹  Γ ⇒ C
    Bounded  C' ∈ K' OrFree,  α flat,
             std C', Γ ⇒ α                            ⟹  Γ ⇒ α
    NoFail   Γ ⇒ ◯⊥                                   ⟹  Γ ⇒ C

Sets: `compSet Γ C` = the subformulas of `nn φ` (`◯` written `¬¬`) for the
`∨`-free `φ ∈ cl₀ Γ C`; `boundSet Γ C` = the bodies of the `∨`-free
`◯`-formulas of `cl₀ Γ C`, and `compSet Γ C`.

Departures from the operator's suggestion in the brief, with the reasons:

1. *NoFail* is `Γ ⇒ ◯⊥ ⟹ Γ ⇒ C`, not `◯⊥ ∈ Γ ⟹ Γ ⇒ C`.  The witness
   `◯p, ¬p ⇒ ⊥` (valid: it is `◯p ↠ ¬¬p`, `Examples.validSomehowNotNot`)
   has no derivation with the second form: `◯L` needs a `◯` goal, the goal
   `⊥` is not one, and nothing puts `◯⊥` into the context.  With the first
   form: *NoFail*, then `◯L` on `◯p` (the goal is now `◯⊥`), then `↠L` on
   `¬p`.  The first form is `↠L` on the axiom `¬◯⊥` with its trivial right
   premise, so a G3iLL derivation from `¬◯⊥, Γ` becomes one of `H` from `Γ`.
   (To be confirmed by the search, below.)
2. The rule `◯∨R` is new.  Lin and Delay need an `∨`-free conclusion (the
   schemas have `D` `∨`-free; with `D` arbitrary they are not sound), so a
   goal `◯D` with `D` not `∨`-free cannot use them.  `◯D` is equivalent in St
   to `⋁ {◯α | α ∈ dnf D}` (*orDist*, *split*), and from `∨`-free hypotheses
   one of the `◯α` is derivable (disjunction property); `◯∨R` passes to it.
   Designed witness: formula (4) of F&M 2003 with goal `◯(r ∨ s)` for `◯r`
   (it needs *Delay*, which needs the goal `◯r`).
3. `compSet` holds the subformulas of `nn φ`, not only the flat members of
   `cl₀`: the plan for flat goals (below) compares the formulas `nn φ`.

## 2026-12-19 01:46 GMT: refutation stage, and the first proofs

### The refutation stage

Untrusted bounded search for `H` in `_out/cutfreeo/Search.lean` (scratch,
git-ignored): iterative deepening, the invertible rules free, the others cost
depth; validity of each cell by `Run.validB`.  Output `_out/cutfreeo/run2.txt`
(the second run; the first had a mis-built cell, below).  Every valid cell is
derived; every invalid control is not:

    NF1  ◯p, ¬p ⇒ ⊥                     derived, depth 3
    NF2  ◯(p ∧ ¬p) ⇒ q                  derived, depth 3
    NF3  ⇒ ¬◯⊥                          derived, depth 1
    BD1  ⇒ ¬¬std p                      derived, depth 2
    BD2  axBounded (corpus)             derived, depth 2
    BD3  axBoundedC (corpus)            derived, depth 3
    BD3' std(p ↠ ◯q) ↠ ¬p ⇒ ¬p          derived, depth 3
    BD4  ⇒ ¬¬◯p ↠ ◯¬¬p                  derived, depth 5
    BD5  ⇒ ◯p ↠ ¬¬p                     derived, depth 3
    DL1  fm4 (F&M 2003, formula (4))    derived, depth 5
    DL2  fm4 premisses ⇒ ◯(r ∨ p)       derived, depth 6 (uses ◯∨R)
    DL3  axDelay, DL4 axDelayC          derived, depth 2
    DL5  ◯-linearity                    derived, depth 3
    WT1  axWait, WT2 axWaitC, WT3       derived, depth 2
    LN1  axLinear, LN2 axLinearC        derived, depth 2
    LN3  Lin on ¬¬p, q                  derived, depth 6
    SP1  axOrDist, SP2 axOrDistC        derived, depth 1
    SP3  axSplitC, SP4 split on ◯p      derived, depth 1
    corpus: vSomehowIdem, vSomehowMap, laxAnd2, laxAnd3, nest3, nest5: derived
    controls (invalid): X1 ¬¬p ⇒ ◯p, X2 ⇒ ◯(◯p ↠ p), X3 linModal: not derived

Variants, run on the same cells:

* the operator's NoFail (`◯⊥ ∈ Γ ⟹ Γ ⇒ C`): NF1, NF2, BD5 NOT derived up
  to depth 8 (NF1 also with the full comparison set).  Confirms departure 1.
* no `◯∨R`: DL2 NOT derived (budget of 4.6 million nodes at depth 9).
  Confirms departure 2.

These are search results, not kernel-checked refutations of the variants.
The mis-built cell of run 1: BD3' was written with context
`((std(p ↠ ◯q)) ↠ ¬p) ↠ ¬p` and goal `⊥`, which is not valid; the search
reported `valid=false`, correctly.  Rebuilt as above.

### A change of design (commit 43704c1)

`compSet` now also holds `¬p`, `p`, `⊥` for every atom `p` of `cl₀`.
Reason: the plan for the leaves with goal `◯D` (below) compares atoms with
their negations, as the lemma `cap` of `CircuitFrames.lean` does.  The
designed cells do not depend on it.

### Proved so far (last checks: no output, each file ends with `#axioms_within_file`)

* D1 PROVED: `d1` (`CutFreeO/Sound.lean`), within
  `[propext, Classical.choice, Quot.sound]` (choice enters through
  `CirD.split_bigOr`; the bound `[propext]` was tried first and failed).
* D2 in part (`CutFreeO/Complete.lean`):
  - `d2_noPosO`: PROVED for every goal `C` with no strictly positive `◯`
    (`PosO C` false: among them every `◯`-free goal and the goal `⊥`, with any
    context).
  - `d2_of_oleaf : OLeaf → D2`: PROVED.  `OLeaf` is the completeness of the
    leaves `F ⇒ ◯D` with `F`, `D` `∨`-free; it is OPEN.
* D3 in part (`CutFreeO/Results.lean`): `d3_noPosO` (conclusion with no
  strictly positive `◯`) PROVED; `d3_of_oleaf : OLeaf → D3` PROVED.
* D4 PROVED: `d4`, within `[propext, Classical.choice, Quot.sound]`.

### The completeness proof as built

The stages of task 1, with `◯`:

* left stage: *Split* on context formulas with `∨` (the `dnf` of
  `CutFree/Statements.lean`, which is `◯`-aware: `dnf (◯φ) = ◯ (dnf φ)`);
  invariant `CirD F ⊢ C` (St), `F` `∨`-free.
* right stage: `∧R`; `∨R` by the disjunction property of `∨`-free contexts
  (`dp_orFree`: *split* and the disjunction property of St); `↠R`, then
  *Split* on the antecedent; `◯D` with `D` not `∨`-free: `◯∨R` to the `◯α`
  derivable by `dp_bigOr` (after *orDist* and *noFail*, `lax_bigOr`).
* leaves `F ⇒ p`, `F ⇒ ⊥` (`flat_leaf`): *Bounded* on the bodies `c` of
  the `◯`-subformulas of `F` (so `std c` is in the context), then *Lin* on
  every pair of `S`, the subformulas of `C` and of the `nn f`, `f ∈ F`.  At
  each leaf with comparisons `Θ`:
  - the canonical chain of task 1 (`chain_complete`, levels = members of
    `S` ordered by derivable implication from `Θ, nn F`) gives
    `IPC ⊢ Θ, nn F ⇒ C`, because `F ⇒ C` holds on every frame and on a frame
    with no waiting worlds `φ` and `nn φ` are true at the same worlds
    (`tr_nn`; `◯` at a running world is truth at the top of the chain, and so
    is `¬¬`);
  - in PLL, `¬◯⊥` and the `std c` derive `f ↠ nn f` (`nn_equivL`), so
    `PLL ⊢ ¬◯⊥, Θ, std's, Δ ⇒ C`;
  - cut elimination for G3iLL (`cutElimination`) and the embedding
    `sc_embed`: every `↠L` on `¬◯⊥` becomes *NoFail* (its left premiss has
    goal `◯⊥`); everything else is a rule of `H`.
* leaves `F ⇒ ◯D`: the obligation `OLeafFor`, OPEN.

### Why the leaves `F ⇒ ◯D` are not done by the same argument

*Bounded* needs a flat goal, so under a goal `◯D` the `std c` are not
available, and the PLL derivation of the flat leaves cannot be reused.  The
semantic picture for `∨`-free `F`, `D`:

    F ⊨ ◯D   iff   (a) e(F) ⊨ e(D) classically (`e` erases `◯`): the top
                       running world, where `◯` is the identity;
               and (b) no waiting world makes `F` true and `D` false.

`◯L` is invertible, `◯R` is not: formula (4) of F&M 2003 (DL1) has
`F ⊨ ◯r` but `F ⊭ r` (a running world below the top), and its derivation
uses *Delay* and `↠L` with right premisses of goal `◯r`.  A proof needs a
canonical frame with waiting worlds built from the sequent: running levels as
in the flat leaves; waiting levels from the `◯`-theories
`{φ : Θ, Θ', F ⊢ ◯ψ ↠ ◯φ}` ordered by the *Delay* comparisons `Θ'`, each
waiting level's atoms equal to those of some running level (as
`exists_waiting` of `CircuitFrames.lean` does with `ρ` the conjunction of the
atoms and `β` from `cap`; here `ρ` would be the level formula itself, which
is why `compSet` holds the level formulas and `¬p`).  The truth lemma at
waiting levels is the open step; it has not been built.

## 2026-12-19 02:20 GMT: the leaves `F ⇒ ◯D`: a refuted route, probes, a plan

### Facts about frames used below (by hand, not kernel-checked)

Frames `(𝒞, ℰ)`, `ℰ ⊆ 𝒞`, `𝒞` a chain; a point is `(X, run)` with `X ∈ 𝒞`
or `(X, wait)` with `X ∈ ℰ`.

    (F1) running truth Tr φ true X does not depend on ℰ;
    (F2) φ ◯-free, X ∈ ℰ:  Tr φ false X ↔ Tr φ true X;
    (F3) c ∨-free: ¬¬c is true at a point iff c is true at the top running point;
    (F4) std c is true at every running point; at (X, wait) it is true iff
         (c true at the top → c true at (X, wait));
    (F5) α flat: the two premisses of Delay(α, ⊥) say "α false at the top" and
         "α true at the top";
    (F6) in H:   Γ ⇒ ⊥  gives  Γ ⇒ C  for every C   (◯R, then NoFail).

So for `∨`-free `F`, `D`: `F ⊨ ◯D` iff (a) `F ⊨ ¬¬ nn D` (a flat goal: the
running points) and (b) at every waiting point where `F` is true, `D` is
true.  The flat leaves already give (a); (b) is the open part.

### The flat route is REFUTED (kernel-checked, `CutFreeO/Route.lean`)

The analogue of the flat leaves for `F ⇒ ◯D` would be:

    ClaimW:  F, D ∨-free;  Θ decides every Lin pair and every Delay pair of
             compSet F (◯D), and holds nothing else;  St ⊢ F ⇒ ◯D
             ⟹  PLL ⊢ ¬◯⊥, Θ, F ⇒ ◯D

`claimW_refuted : ¬ ClaimW`, axioms within `[propext, Classical.choice,
Quot.sound]` (the check printed nothing).  Witness: the leaf

    std p ↠ q  ⇒  ◯q

valid in St (*bounded*), derived in `H` by `◯R` then *Bounded* on `p`; the
constraint model with worlds `false < true`, `p`, `q` true at `true` only,
`Rₘ` the equality (so `◯` is the identity) satisfies at `false` the
formulas `¬◯⊥`, `std p ↠ q` and every *Lin* and *Delay* comparison true
there (one of each pair at least, `force_lin`, `force_delay`), and not `◯q`.
PLL soundness (`PLLND.soundness`) gives the refutation.  The model is a PLL
model whose points are all "waiting" (`◯` local) with no running point of the
same atoms above them, which no frame has; *bounded* is exactly what rules
it out, and *Bounded* is a rule for flat goals only.

### Probes (search, untrusted; `_out/cutfreeo/run3.txt`, `run4.txt`)

    O1  std q ↠ ◯r, ¬¬q ↠ r ⇒ ◯r              valid; derived, depth 4
    O2  std q ↠ ◯r, ◯q ↠ r ⇒ ◯r               valid; derived, depth 8
    O3  std q ↠ r ⇒ ◯r                        valid; derived, depth 3
    O4  c := p ↠ ◯q: std c ↠ ◯r, ¬¬c ↠ r ⇒ ◯r  valid; budget at depth 8
    O5  c := p ↠ ◯q: std c ↠ ◯r, ◯c ↠ r ⇒ ◯r   valid; budget at depth 8
    O6  Delay on c := p ↠ ◯q against r, goal ◯s  valid; budget at depth 7
    O7  Delay on c := ◯p ↠ q against r, goal ◯s  valid; budget at depth 9
    O8  Delay on r against c := p ↠ ◯q           valid; budget at depth 7
    O9  ◯p ↠ q, ¬¬p ⇒ ◯q                       valid; derived, depth 4
    O10 ◯p ↠ q, ¬¬p ⇒ q                        valid; derived, depth 3
    OX1 std q ↠ ◯r ⇒ ◯r                        not valid; not derived
    OX2 (◯p ↠ p) ↠ ◯r, std q ↠ ◯r ⇒ ◯r          not valid (control)

"Budget" means the node budget (20 million) ran out: no verdict.  By hand,
O5 and O7 are derivable: O5 by *Delay*(nn c, ⊥) (`nn c = p ↠ ¬¬q`), then
in the branch "nn c false at the top" `↠L` on `std c ↠ ◯r` whose left
premiss `¬¬c ⇒ ◯c` closes by (F6) and a flat leaf `⇒ ⊥`, and in the branch
"nn c true at the top" `◯R` and the flat leaf `⇒ r`; O7 by *Delay*(nn c, r)
and a flat leaf after `◯R`.  O6 and O8 (*Delay* for a formula that is not
flat) were also checked by hand against the obvious non-frame models (two
incomparable waiting points over one chain of atoms): every such model that
falsifies O6 violates a flat *Delay* comparison of the comparison set
(`Delay(p, q)` or `Delay(q, r)`), so they give no witness against `H`.  No
valid sequent was found that `H` cannot derive.

### A plan for the leaves `F ⇒ ◯D` (OPEN)

The refutation shows what is missing from ClaimW: the flat consequences.
With `S` the comparison set, a *decided* leaf (every *Lin* and *Delay* pair
of `S` chosen, `◯L` applied to every `◯A` in the context) and

    Φ := { α ∈ S : St ⊢ Θ, F ⇒ α }        (it holds nn γ for every γ ∈ F)

the candidate is

    ClaimW'':  St ⊢ Θ, F ⇒ ◯D  ⟹  PLL ⊢ ¬◯⊥, Θ, Φ, F ⇒ ◯D

and the proof of the leaves would then be: cut elimination for G3iLL and
`sc_embed` give an `H`-derivation of `Φ, Θ, F ⇒ ◯D`; each `α ∈ Φ` has an
`H`-derivation of `Θ, F ⇒ α` (flat goal, the flat leaves); and flat cuts
are admissible in `H` for fixed `K`, `K'`:

    FlatCut:  α flat,  Der K K' Γ α,  Der K K' (α :: Γ) C  ⟹  Der K K' Γ C

FlatCut has a syntactic proof by induction on `α` and on the second
derivation (weakening; inversion of `∧R` and `↠R` at flat goals, through
*Bounded*, *Lin*, *Delay*, *NoFail* and the left rules; a principal `α` is
used only by `ax`, `⊥L` (then (F6)), `∧L` and `↠L`; no rule needs a flat
principal formula under a `◯` goal).

Evidence for ClaimW'' (by hand): it holds on O1, O2, O5, O7, formula (4),
and the ClaimW witness (there `q ∈ Φ`).  It holds against every PLL model in
which `◯` is the identity at every world: a world `w` of such a model, read
as a waiting point with running points of the same atoms added above each
world, satisfies `F` in the frame sense, because `nn γ ∈ Φ` gives the running
parts of the positive implications and the running parts only weaken the
negative ones; validity then gives `D` at `w`, and so `◯D` in the PLL model.
The general case, PLL models whose `Rₘ` is neither the equality nor "to the
top", is the open step: such a model must be turned into a frame, which needs
the *Delay* comparisons (as `exists_waiting` of `CircuitFrames.lean` uses
*delay* with `ρ` the level and `β` its cap).

The canonical frame this would give, written down before any proof (brief):

* running levels: task 1's chain over `S` from `Λ = Θ, Φ` (levels `ψ ∈ S`
  with `Λ ⊬ ψ ↠ ⊥`, truth of flat `φ` at `ψ` iff `Λ ⊢ ψ ↠ φ`), with
  (F1) and `tr_nn` for the `∨`-free formulas;
* waiting levels: the levels `ψ` with `ψ⁺` the next level up (`⊥` at the
  top) and `L ⊬ ◯ψ ↠ ◯ψ⁺`, `L = PLL + ¬◯⊥, Θ, Φ, F`;
* truth lemma at a waiting level `ψ`: for `φ ∈ cl₀`,
  `(ψ, wait) ⊨ φ  iff  L ⊢ ◯ψ ↠ ◯φ`.  For atoms, `∧` and `◯` it is direct.
  For `A ↠ B` the direction from right to left needs, when
  `L ⊬ ◯ψ ↠ ◯(A ↠ B)`, a waiting level above `ψ` where `A` holds and `B`
  fails; the levels are indexed by flat formulas and `A` is not flat, so
  the level is not `ψ ∧ A`.  This is the step that is not designed.  The
  waiting truth of `A ↠ B` is the chain truth, over the waiting points only,
  of `τ(A ↠ B) = nn(A ↠ B) ∧ (τA ↠ τB)` (`τ(◯A) = τA`, `τ` the identity on
  flat formulas, which are read at the running point of the same atoms);
  the *Delay* comparisons are the *Lin* comparisons of that chain for the
  flat formulas only, so the missing step is the analogue, for the waiting
  chain, of comparing all subformulas.

## 2026-12-19 03:07 GMT: D5 and C5 PROVED; flat cut; D2 reduced to a statement about PLL

### New results (each check printed nothing; each file ends with `#axioms_within_file`)

* **D5 PROVED**: `Decide.d5 : D5` (`CutFreeO/Decide.lean`), within
  `[propext, Quot.sound]`.  The decision is a bounded backward search,
  `derN (n+1) = derN n || step (derN n)`, with one Boolean test per rule
  (`step` reads every rule of `Der` backwards, with the oracle `derN n` for
  the premisses); soundness `derN_sound`, completeness `derN_complete` by
  induction on `Der`, weakening `derN_wk`.  The fuel is the number of
  normalised sequents over `clO Γ C` (`seqs`): contexts are read as subsets
  of `clO` (`U.filter (· ∈ Δ)`), and the count of derivable normalised
  sequents grows strictly until it is stable (`count_lt`, `stable`,
  `agree_all`, `derN_bound`).  No choice: membership and equality of formulas
  are decided by `DecidableEq`, and `allNonempty` assembles the premisses of
  *Split* without choice.  The first check (`_out/cutfreeo/decide1.txt`) had
  one type error and the gate reported four declarations on `sorryAx`, so the
  gate was watched failing; the second check printed nothing.  The search is
  a decision procedure in the sense of D5, not a practical one (no memo; the
  fuel is exponential in `|clO Γ C|`).
* **C5 of task 1 PROVED**: `DecideG.c5 : CutFree.C5`
  (`CutFreeO/DecideG.lean`), within `[propext, Quot.sound]`, by the same
  template for task 1's `CutFree.Der` (`decG_iff : decG Γ C = true ↔
  CutFree.G Γ C`).  Task 1's files are not changed; the theorem lives in this
  task's folder.
* **Flat cut PROVED**: `FlatCut.flatCut`, `FlatCut.flat_cut`
  (`CutFreeO/FlatCut.lean`), within `[propext, Quot.sound]`:

      α flat,  Der K K' Γ α,  Der K K' (α :: Γ) C   ⟹   Der K K' Γ C

  for every `K`, `K'` (the same in the three sequents).  Syntactic proof:
  induction on `α`, inside it on the second derivation; weakening `wkN`
  from the search of `Decide.lean`; inversions `inv_and`, `inv_imp` at flat
  goals (they pass *Lin*, *Delay*, *Bounded* since the parts of a flat goal
  are flat and `∨`-free).  A principal `α` meets only `ax`, `⊥L` (then `◯R`
  and *NoFail*), `∧L`, `↠L`.  This is not D3 (D3 has three different end
  sequents, so three pairs of sets).  The first check failed on termination
  of the inversions (the gate reported five declarations on `sorryAx`);
  generalising the goal index fixed it.
* **D2 and D3 from ClaimW2 PROVED**: `oleaf_of_claimW2 : ClaimW2 → OLeaf`,
  `d2_of_claimW2 : ClaimW2 → D2`, `d3_of_claimW2 : ClaimW2 → D3`
  (`CutFreeO/Reduce.lean`), within `[propext, Classical.choice,
  Quot.sound]` (choice: `Φ` is cut out of `compSet` by a classical filter,
  and the imported `d2_of_oleaf`, `d3_of_oleaf`).  The first check had a
  shadowed hypothesis (gate reported three declarations on `sorryAx`); the
  second printed nothing.

### ClaimW2 (OPEN)

With `K = compSet Γ C` (all members flat, `compSet_flat`):

    ClaimW2:  D, F ∨-free,  ◯D ∈ cl₀ Γ C,  F ⊆ cl₀ Γ C,  St ⊢ F ⇒ ◯D,
              Θ decides every pair α, β ∈ K:
                  (α ↠ β ∈ Θ  or  β ↠ α ∈ Θ)   and
                  (◯α ↠ ◯β ∈ Θ  or  (◯α ↠ ◯β) ↠ ◯α ∈ Θ),
              Φ ⊇ { α ∈ K : St ⊢ F ⇒ α }
              ⟹  PLL ⊢ ¬◯⊥, Θ, Φ, F ⇒ ◯D

This is the ClaimW'' of the 02:20 section with `Φ` the flat consequences of
`F` alone (not of `Θ, F`): the flat leaves (`flat_leaf`) derive a member of
`Φ` from `F` with the comparison set of the end sequent, while the
`nn`-images of the *Delay* formulas, `¬¬α ↠ ¬¬β`, are not in `K`, so
`flat_leaf` cannot take `Θ` as part of its `F`.  The reduction is then:
*Lin* and *Delay* on every pair of `K` (`lin_all`, `delay_all`); at each
leaf, cut elimination for G3iLL and `sc_embed` give `Φ, Θ, Δ ⇒ ◯D` in `H`;
`flat_leaf` gives `Θ, Δ ⇒ α` for each `α ∈ Φ`; `cut_list` (flat cut, one
formula at a time) removes `Φ`.  Since more hypotheses only help, ClaimW2 is
equivalent to its instance with `Φ` exactly the flat consequences.

Evidence for ClaimW2 is the hand argument of the 02:20 section (PLL models
whose `◯` is the identity at every world; the ClaimW witness has `q ∈ Φ`).
No witness against it is known, and none was searched for: a test needs a
PLL decision for every decision `Θ` of a cell (exponentially many in
`|K|²`), which is a sweep, not a designed cell.  The candidate cell is O6
(*Delay* on `c = p ↠ ◯q`, not flat, against `r`): in the branch
`(◯ nn c ↠ ◯r) ↠ ◯ nn c` of `Delay(nn c, r)` the PLL derivation needs
`◯ nn c ⊢ ◯c`, which PLL does not give (`¬◯⊥` gives only `◯c ⊢ ◯ nn c`);
whether the other members of `Θ` and `Φ` close that branch has not been
worked out.

### Why D2 is not in sight

ClaimW2 needs: from a PLL countermodel (constraint model) of
`¬◯⊥, Θ, Φ, F ⇒ ◯D`, an St frame falsifying `F ⇒ ◯D`.  The *Lin* formulas
of `Θ` make the `K`-types of the worlds above the root a chain, which gives
the running levels (as in task 1).  For the waiting points, from the
definition of `Tr`: with one waiting point `X` (`ℰ = {X}`)

    w_X(p) = p ∈ X,   w_X(◯A) = w_X(A),   w_X(A ∧ B) = w_X(A) ∧ w_X(B),
    w_X(A ↠ B) = run_X(A ↠ B) ∧ (w_X(A) → w_X(B)),

so waiting truth is a Boolean function of running truths at `X`; with more
waiting points the second conjunct ranges over the waiting points above `X`.
A PLL countermodel can have several worlds where `◯` behaves locally
(waiting-like) with different `◯`-theories over the same running level, and
its worlds need not form a chain; the St frame needs one chain of waiting
points.  The *Delay* comparisons order the flat formulas at those worlds only
(`Delay` is a rule for flat `α`, `β`), not the non-flat subformulas of `F`.
Gluing the countermodels into one chain, or proving that one waiting chain
suffices, is the step with no design; the truth lemma at waiting levels
(02:20 section, last paragraph) is the same step seen from the canonical
frame.  So `OLeaf` (equivalently, through `Reduce.lean`, the stronger
ClaimW2) stays OPEN, and with it D2 and D3 in general.

### Files (uncommitted except `Statements.lean`)

    CutFreeO/Statements.lean  committed (680f695, 43704c1)
    CutFreeO/Sound.lean       d1                                   [pext, C, Q]
    CutFreeO/Complete.lean    d2_noPosO, d2_of_oleaf, flat_leaf     [pext, C, Q]
    CutFreeO/Results.lean     d3_noPosO, d3_of_oleaf, d4            [pext, C, Q]
    CutFreeO/Route.lean       claimW_refuted                        [pext, C, Q]
    CutFreeO/Decide.lean      d5                                    [pext, Q]
    CutFreeO/DecideG.lean     c5, decG_iff                          [pext, Q]
    CutFreeO/FlatCut.lean     flatCut, flat_cut, inv_and, inv_imp   [pext, Q]
    CutFreeO/Reduce.lean      oleaf_of_claimW2, d2_/d3_of_claimW2   [pext, C, Q]

(`pext` = `propext`, `C` = `Classical.choice`, `Q` = `Quot.sound`; the bound
written is the file's `#axioms_within_file` bound.)  Built oleans: Results,
Decide, FlatCut (needed as imports); the others checked with
`lake env lean -M 8000` under `gtimeout 900`.

# Stage 5, task 3: completeness of the cut-free calculus, second attempt

Brief: `brief-5-3.md`.  Same namespace and folder; new files only.

## 2026-12-19 03:32 GMT: start

## 2026-12-19 03:41 GMT: the design as fixed (commit f2a74fb): `H` unchanged

Statements: `CutFreeO/Statements2.lean`.  The calculus is task 2's `H`, with
no rule added or changed (`H₂ := H`); the goals D1₂ to D5₂ are D1 to D5 for
it; the leaf statements are `LeafCounter` (an underivable `∨`-free leaf
`F ⇒ ◯D` has a frame countermodel at a waiting point) and `LeafO`
(completeness at those leaves, which is `OLeaf` of `Complete.lean`).

The operator's change (*Delay* on pairs of `∨`-free formulas that need not
be flat) is not adopted.  Reason: the planned completeness argument for the
leaves does not go through PLL (task 2's `ClaimW2`), where the *Delay*
comparisons had to order the non-flat formulas; it builds the frame directly
from the sequents `H` does not derive:

* *saturated sequent* (`node`): `N ⊆ U` (the `∨`-free part of `clO`), a goal
  `δ` flat or `◯B`, `N ⇒ δ` not derivable, and `N, φ ⇒ δ` derivable for
  every `φ ∈ U` not in `N`.  Then: `∧L`-closed; `A ↠ B ∈ N` and `N ⊢ A` give
  `B ∈ N`; every *Lin* and *Delay* pair of `K` decided in `N`; for a flat
  goal every `std c` (`c ∈ K'`) in `N` (*running*); for a goal `◯B`,
  `◯A ∈ N → A ∈ N` (*waiting*); and, by flat cut, a flat member of `U` is in
  `N` iff `N` derives it.
* the frame: `𝒞` the atom sets of the nodes above a root (the saturation of
  `F` for the goal `◯D`), `ℰ` those of the waiting nodes.  *Lin* in the root
  makes the flat theories of the nodes above it a chain, and makes the flat
  theory a monotone function of the atoms (as `flat_total`, `flat_mono` of
  `CircuitFrames.lean`, with saturation and flat cut in place of maximal
  theories).
* truth lemma, for `φ ∈ cl₀`, by induction on `φ`, at every node `N` above
  the root, at its point (atoms, running or waiting):
  (a) `φ ∈ N` gives `φ` true; (b) `N ⇒ φ` not derivable gives `φ` false;
  (c) `Γ ⇒ φ` not derivable gives a node above `Γ` where `φ` is false.
  Running nodes: through `nn φ` (in `H`, `φ` and `nn φ` derive each other
  from the `std c` and *NoFail*) and the flat chain.  Waiting nodes, `A ↠ B`:
  the running half from `nn (A ↠ B) ∈ N` (a flat goal, so *Bounded* is
  available) and flat monotonicity; the waiting half from
  `exists_waiting`: a waiting node `N` and a waiting level `Y ⊇ atoms N`
  give a waiting node `M' ⊇ N` with atoms `Y`.  Its proof uses *Delay* on
  `ρ`, `β` only: `ρ` an atom that starts the level `Y`, `β` an atom that
  starts the next level (or `⊥` at the top).
* conclusion: the root is a waiting point where `F` is true and `◯D` false,
  against `valid_of_cirD`.

So only flat *Delay*, and on atoms and `⊥` at that, is used.  The design
change would cost D1, D4, D5 again (new rule, new closure) for nothing the
argument needs.  If the argument fails in Lean, the design is revisited.

## 2026-12-19 03:56 GMT: D2₂ and D3₂ PROVED (completeness and cut admissibility of `H`)

The argument of the 03:41 section went through in Lean as planned, with no
change to the calculus.  Each check below printed nothing except where
quoted; each file ends with `#axioms_within_file`.

| file | content | pin |
| --- | --- | --- |
| `CutFreeO/Saturate.lean` | `iden` (identity), `nn_conv`, `nn_of_mem`, `Saturated`, `exists_sat`, the properties of a saturated sequent | `[propext, Classical.choice, Quot.sound]` |
| `CutFreeO/Canonical.lean` | `Hyp`, nodes, the frame `cC`/`cE`, `isFrame`, `flat_chain`, `flat_mono`, `cap`, `exists_running`, `exists_waiting`, `truth_run`, `run_a`, `run_b`, `truth_wait`, `leaf_counter_abs` | `[propext, Classical.choice, Quot.sound]` |
| `CutFreeO/Results2.lean` | `leafCounter`, `leaf_of_cirD`, `leafO`, `oleaf`, `d1₂`–`d5₂` | per theorem, below |

Results (`#print axioms`, from a scratch file importing `Results2`):

    d1₂ : D1₂   [propext, Classical.choice, Quot.sound]   (= task 2's d1)
    d2₂ : D2₂   [propext, Classical.choice, Quot.sound]   := d2_of_oleaf oleaf
    d3₂ : D3₂   [propext, Classical.choice, Quot.sound]   := d3_of_oleaf oleaf
    d4₂ : D4₂   [propext, Quot.sound]                     (= task 2's d4)
    d5₂ : D5₂   [propext, Quot.sound]                     (= task 2's Decide.d5)
    leafCounter : LeafCounter   [propext, Classical.choice, Quot.sound]
    leafO : LeafO               [propext, Classical.choice, Quot.sound]

`Results2.lean` pins each of `d1₂`–`d4₂` within
`[propext, Classical.choice, Quot.sound]` and `d5₂` within
`[propext, Quot.sound]` with `#axioms_within`; the pins of `d2₂` and `d3₂`
were watched to fail (on `sorryAx`) while `leaf_of_cirD` still had an error.

So `H` (task 2's calculus, unchanged) is sound and complete for St, has cut
admissible, is analytic (subformula property for `clO`) and is decidable.

### What the proof uses of the rules

* *Lin* on pairs of `compSet` (in the root only: the flat theories of the
  nodes form a chain);
* *Delay* on pairs `(ρ, β)` with `ρ` an atom of `compSet` and `β` an atom of
  `compSet` or `⊥` (in the root only, in `exists_waiting`);
* *Bounded* at flat goals, for every `c ∈ boundSet` (`exists_running`), and
  for the bodies of the `◯`-subformulas of an `∨`-free member of `cl₀`
  (`nn_of_mem`);
* *NoFail* in `nn_conv` (`◯A ⇒ ¬¬ nn A`).

So *Delay* is needed only for atoms and `⊥`; a restriction of `H` to those
pairs would be complete by the same proof (not checked in Lean).

### Design points of the formal proof

* Nodes are lists `N` with `Saturated K K' U N δ`; the points are their atom
  sets, `pts K N` (atoms of `K` in `N`), chosen with classical `Finset.filter`.
  A point may come from several nodes; every statement is about "some node
  with these atoms", and `flat_mono` makes the flat theory depend on the atoms
  only.
* `cap N`: the member of `K` whose absence keeps a node at or below the
  level of `N`: the atom of least-card level strictly above (or `⊥`).
* `exists_waiting` is the one place where *Delay* is used: with `ρ` an atom
  in the level `Y` but not in the largest level below `Y`, and `β = cap Y`,
  the root decides `◯ρ ↠ ◯β` or `(◯ρ ↠ ◯β) ↠ ◯ρ`.  The first is false at the
  waiting node of level `Y` (it would put `β` in it); the second puts `ρ`
  into `N` (so `N` is already at level `Y`) unless `N ⇒ ◯ρ ↠ ◯β` is not
  derivable, and then saturating `◯ρ, N ⇒ ◯β` gives the node.
* The truth lemma at running nodes goes through `nn` (`tr_nn` of
  `CircuitFrames.lean` for the running part of the frame, which does not see
  `ℰ`), so it needs only the flat truth lemma `truth_run` for `compSet`.

## 2026-12-19 04:06 GMT: the refutation stage, and where things stand

### Refutation stage (untrusted search, `_out/cutfreeo3/Search3.lean`)

Designed cells: O6 and O8 (`Delay` on `c := p ↠ ◯q` against `r`, goal `◯s`,
both orders), cell 2 of the brief (`A = ◯p`, `B = q ↠ ◯r`:
`◯(A ↠ B) ↠ ◯s, ◯A ↠ ◯B, ◯nn(A ↠ B) ⇒ ◯s`), the `claimW_refuted` witness
`std p ↠ q ⇒ ◯q`, `fm4`, and three controls.  Validity by `Run.validB`;
the search derives in `H` with the sets of the end sequent (hints checked
to lie in `compSet`/`boundSet`), eager saturation by `∧L`, `◯L`, *Bounded*,
and branching on *Lin* and *Delay* pairs.

* First run: no result; the interpreter hit deep recursion in the memo
  table.  Cause: `Hashable Nat` keeps 64 bits, and the contexts are bit sets
  over `|U| = 132` formulas, so contexts that differ above bit 64 collided
  into one chain.  Fixed with a hash over all 64-bit words.
* Second run: O6 and O8 valid (`valid=true`), hints inside the sets; the
  budget of 5,000,000 nodes was spent at depth 3 (O6, 323 s) and depth 2
  (O8, 358 s).  The eager branching on 72 *Lin* pairs is exponential, so the
  search could not discriminate; the other cells were not reached.  Stopped
  at 04:06.

The cells are answered by the theorem instead: `d2₂` (kernel-checked) says
every sequent valid in St is derivable in `H`, so O6, O8 and the other
valid cells are derivable with flat *Delay*.  No variant of the calculus was
refuted, and none was needed: the generalised *Delay* was not adopted.

Order: the proofs were written while the search ran, since the planned
argument did not depend on its outcome; the search never produced a verdict.

### Status

| goal | statement | verdict | theorem | axioms |
| --- | --- | --- | --- | --- |
| D1₂ | `H₂ Γ C → StD {x \| x ∈ Γ} C` | PROVED | `d1₂` | `[propext, Classical.choice, Quot.sound]` |
| D2₂ | `StD {x \| x ∈ Γ} C → H₂ Γ C` | PROVED | `d2₂` | `[propext, Classical.choice, Quot.sound]` |
| D3₂ | `H₂ Γ A → H₂ (A :: Γ) C → H₂ Γ C` | PROVED | `d3₂` | `[propext, Classical.choice, Quot.sound]` |
| D4₂ | every derivation within `clO Γ C` | PROVED | `d4₂` | `[propext, Quot.sound]` |
| D5₂ | `H₂` decidable by a Boolean function | PROVED | `d5₂` | `[propext, Quot.sound]` |
| LeafCounter | frame countermodel of an underivable leaf | PROVED | `leafCounter` | `[propext, Classical.choice, Quot.sound]` |
| LeafO | leaves complete | PROVED | `leafO` | `[propext, Classical.choice, Quot.sound]` |

Task 2's `ClaimW2` (`Reduce.lean`) stays OPEN; it is no longer needed.

### Files

Committed: `CutFreeO/Statements2.lean` (f2a74fb).  Uncommitted, for the
operator: `CutFreeO/Saturate.lean`, `CutFreeO/Canonical.lean`,
`CutFreeO/Results2.lean`, and this notes file.  None is in the lakefile;
their `.olean`s were built by target.  Last checks
(`gtimeout 900 lake env lean -M 8000 <file>`) of the three files printed
nothing.
