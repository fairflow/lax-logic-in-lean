# Brief: PST, stage 2 (Prove)

Written 2026-12-18 15:01 GMT.

The target, the place of the files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md`, the first entry.

All paths below are from the root of the checkout you were started in,
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
You work in that checkout, beside the operator and other agents.  Do not
change directory.

## The task

The stage: prove the campaign's goals.  The goals are the named propositions
of `LaxLogic/PLL/PST/Statements.lean` (namespace `PLLND.PST`).  This one
brief serves six tasks, A to F below; the message that started you says
which one is yours.  "Done" is: your file elaborates with no error, with no
`sorry` and no `native_decide`, each goal of your task is a theorem whose
type is the name in `Statements.lean`, and the file ends with its axiom
pins.

| task | goals (names in `Statements.lean`) | your file | your namespace |
|---|---|---|---|
| A | `InstOfIff`, `CirNDIff`, `SomehowNotNot`, `ClassicalCollapse`, `SomehowAdmissible`, `MendlerLinSound` | `LaxLogic/PLL/PST/Results/Basic.lean` | `PLLND.PST.Basic` |
| B | `PSTComplete`, `PSTCompleteInjective` | `LaxLogic/PLL/PST/Results/Exclusion.lean` | `PLLND.PST.Exclusion` |
| C | `FragmentComplete`; `PSTComplete → FragmentCompleteFor`; `PSTCompleteInjective → MendlerLinSound → MendlerConjecture` | `LaxLogic/PLL/PST/Results/Fragment.lean` (and further files `Results/Fragment*.lean` if one grows too long) | `PLLND.PST.Fragment` |
| D | `CanonicalModel`, `FiniteModelProperty` | `LaxLogic/PLL/PST/Results/FiniteModel.lean` | `PLLND.PST.FiniteModel` |
| E | `Independent .noFail`, `Independent .orDist`, `Independent .bounded` | `LaxLogic/PLL/PST/Results/IndepInterp.lean` | `PLLND.PST.IndepInterp` |
| F | `Independent .split`, `Independent .linear` | `LaxLogic/PLL/PST/Results/IndepModels.lean` | `PLLND.PST.IndepModels` |

The form of a result: in your namespace,

    theorem pstComplete : PSTComplete := …

with the name of the goal in lower camel case.  Where the table gives a
goal with hypotheses (task C), the theorem takes them as arguments, in the
order given.  The operator joins the results in a file of its own.

**Rules for every task.**

* Write only the file or files named for your task.  Change no other file:
  not `Statements.lean`, not the lakefile, not the modules of
  `LaxLogic/PLL/Semantics/`, not the campaign's documents.  If a statement
  looks wrong or false to you, do not change it: prove what is true, say
  what you found, and stop there for that goal.  A refutation is a result.
* Do not commit, and do not run any `git` command that changes anything.
* Every definition and lemma of yours is inside your namespace.  The names
  taken in `PLLND.PST` are those of `Statements.lean`; `PLLND.Circuits` is
  the namespace of the modules you build on.
* No `sorry` in what you report as proved, no `native_decide`, no new
  `axiom`.  The file's axioms are within `[propext, Classical.choice,
  Quot.sound]`.  End the file with one line for each goal:

      #axioms_within PLLND.PST.<Your>.<name> [propext, Classical.choice, Quot.sound]

  (the command is in scope through the imports; the files of
  `LaxLogic/PLL/Semantics/` end the same way).  A goal you could not prove
  is not left as a theorem with `sorry`: leave it out, keep the lemmas you
  did prove, and report where it stopped.
* Check your file with

      gtimeout 900 lake env lean -M 8000 LaxLogic/PLL/PST/Results/<File>.lean

  which writes nothing.  Use `lake build LaxLogic.PLL.PST.Results.<File>`
  only if you have a second file that imports the first; never `lake build`
  with no target, and never the targets `PST` or `LaxLogic`.
* One command in each shell call: no `&&`, `;`, `||`, and no `cd`.  No `cp`.
  Scratch files go under `_out/` in the checkout (it is ignored by git), not
  in `/tmp`.
* Write your file to disk early and grow it: a session can end under a
  running command, and what is only in the conversation is then lost.  Run
  a long check in the background, with its output in a file.  Before any
  check or build, look at what is running and at the free memory:

      echo "lean $(pgrep -x lean | wc -l)  lake $(pgrep -x lake | wc -l)"; memory_pressure | tail -1; sysctl -n vm.swapusage

  Go ahead while the machine has room.  Hold back, and look again in a few
  minutes, when free memory is under 30%, or more `lean` processes are
  running than the machine has cores (14), or three or more `lake build`
  runs are going, or swap in use is beyond a gigabyte or two while free
  memory is under half.  Other agents of this campaign are checking files
  at the same time as you.  An evaluation of unknown size runs under
  `lake env lean -M 8000`, and not beside a large build.
* The designs below are the operator's, worked out on paper and screened on
  designed cells with the decision procedure.  **Another design is
  welcome**: what counts is the theorem.
* Your report, at the end: which goals are proved, with the name of each
  theorem; what the last check printed; which were not proved and where
  each stopped; anything in the statements or in the modules you read that
  looked wrong.  State PROVED only for what the last check shows.

## Read, in this order

1. `LaxLogic/PLL/PST/Statements.lean`: the goals.
2. `LaxLogic/PLL/PST/campaign/record.md`, §2 and §3: the rules, and the
   reading of a judgment.
3. The modules you build on, in `LaxLogic/PLL/Semantics/`.  Each has a
   header that lists its main results.  Which ones a task needs:
   * every task: `CircuitLogic.lean` (the semantics `UnboundedValid`, the
     schemas `CAx`, the calculus `CirD`, soundness `cax_sound`,
     `cirD_sound`), and `CircuitsLax.lean` to line 60 (`LSol`, `LSolves`,
     `shift`);
   * A: `CircuitFrames.lean` lines 90 to 160 (the derived rules of `CirD`:
     `mono`, `hyp`, `ax`, `mp`, `ded`, `cut`, `nd₁`, `nd₂`, `lax`, `bind`,
     …); `CircuitComplete.lean` around `CirD.or_elim`; `CircuitLogic.lean`
     for `flat_of_orbits`, `orb_linear`, `orb`, `unboundedValid_iff`;
   * B: `CircuitComplete.lean` from line 695 (`cirD_force`, `cirD_iff`,
     `unboundedValid_iff_universal`), `CircuitLogic.lean` for `wd`,
     `wd_force`, `Circuits.lean` for `atoms`;
   * C: `CircuitComplete.lean` §2 and §3 (`choices`, `nf`, `bigOr`,
     `nf_equiv` and the lemmas before it), `CircuitFrames.lean` lines 90 to
     160, `LaxLogic/PLL/ND/NDCore.lean` (`LaxND`, `IPLND`, `isIPL`,
     `conservativity_IPL`), `CircuitSchematic.lean` for `ipl_to_lax`;
   * D: `CircuitSchematicFrames.lean` whole (it proves the same kind of
     theorem for another notion of validity; `schemValid_iff_frames` at its
     end is the model to follow), `CircuitComplete.lean` from line 695;
   * E: `LaxLogic/PLL/ND/NDCore.lean` (`erase`, `conservativity_prop`),
     `CircuitComplete.lean` from line 695;
   * F: `CircuitFrames.lean` to line 90 (`Tr`, `IsFrame`, `TrueIn`,
     `Tr.mono`), `CircuitComplete.lean` for `trueIn_of_force`,
     `LaxLogic/PLL/Semantics/Kripke.lean` (`ConstraintModel`, `force`,
     `soundness`), `CircuitSchematicFrames.lean` for `upModel` as an example
     of a model whose worlds are sets of points.

## What is decided

The statements (`decisions.md`, the entries of 2026-12-18 14:51).  Each was
screened with the decision procedure on designed cells; the cells are in
`statements.md`.

## The operator's designs

Notation: `¬A` is `A ↠ ⊥` (`notPLL`); `std C` is `¬¬C ↠ ◯C`; `[X | Y] D` is
`(X ↠ D) ↠ ((Y ↠ D) ↠ D)` (`byCases'`).

### Task A

* `InstOfIff`: constructor against constructor, both ways.
* `CirNDIff`, left to right: induction on the derivation, with the derived
  rules of `CirD`; `{χ | χ ∈ A :: Γ} = insert A {χ | χ ∈ Γ}`.  Right to
  left: weakening for `CirND` (induction, for any inclusion of lists); then,
  by induction on `LaxND Δ φ`, generalised over `Γ`: if every member of `Δ`
  has a `CirND` derivation from `Γ`, so has `φ`.  A member of `Δ` is in `Γ`
  (rule `iden`) or an axiom (rule `ax`, by `InstOfIff`).
* `SomehowNotNot`: from `◯φ` and `¬φ`: `φ ⊢ ◯⊥` (by `¬φ`, then `laxIntro`),
  so `◯⊥` by `laxElim`, so `⊥` by the axiom `¬◯⊥`.  One `LaxND` term from
  the list `[¬◯⊥]`.
* `ClassicalCollapse`: `◯φ ⊢ ¬¬φ ⊢ φ`.
* `SomehowAdmissible`: unfold.  A solution of `◯φ` is `(n, e)` with
  `LSolves lit φ e (shift V n)` for every `V`.  Every `V` is `shift V' n`
  for `V' a t := V a (t - n)`.
* `MendlerLinSound`: by `unboundedValid_iff`, forcing at a world `w` of a
  circuit model.  At `v ≥ w` that forces both premises, show `γ` by
  `flat_of_orbits`: it is enough to force `γ` at each `orb lit V t` above
  `v`.  There `orb_linear V t φ ψ` gives `φ ↠ ψ` or `ψ ↠ φ` (for any `φ`,
  `ψ`), the premises hold by `force_hered`, and `γ` follows.  (The lemmas
  are stated for the model `UM lit`, the circuit of all executions; reduce
  to it as `cirD_sound` does, or state the lemma for `UM lit` first and
  pass through `cirD_iff`.)

### Task B

Soundness.  `cirD_force` in `UM lit` at the world `wd lit Set.univ
univ_invariant 0`, with `wd_force` (at `t = 0`, `shift V 0 = V`).  Each
member of `Excl lit ∪ Same lit` is forced there, by `wd_force` from right
to left: for `¬(p ∧ q)` in `Excl lit`, one signal cannot be stable at two
values; `p ↠ q` in `Same lit` is immediate.

Completeness.  Let `φ` be valid for `lit` with solution `d₀`.  Let `E` be
the conjunction of the members of `Excl lit ∪ Same lit` of the forms `¬(p ∧
q)` and `p ↠ q` with `p`, `q` among the atoms of `φ` (finitely many;
decide membership classically).  Claim: `UnboundedValid (E ↠ φ)`.  Then
`cirD_iff` gives `CirD ∅ (E ↠ φ)`, `E` is derivable from `Excl lit ∪ Same
lit` by `and_intro`, and `mp` ends it.

For the claim use `unboundedValid_iff_universal`: it is enough to give one
solution of `E ↠ φ` that works for every `U : Exec String` at the reading
`pos` (every atom its own signal, value `true`).  The solution is `fun _ =>
d₀`.  So let `U' = shift U t` solve `E`, and show `LSolves pos φ d₀ U'`.
Write `St W a b t` for `∀ x, W a (x + t) = b`.  Solving `E` says: for atoms
`p`, `q` of `φ` on one signal with different values, `St U' p true t` and
`St U' q true t` hold for no `t`; for atoms read alike, `St U' p true t →
St U' q true t` for every `t`.  Build `V : Exec S`, signal by signal.  If
some atom `q` of `φ` with `(lit q).1 = s` has `St U' q true n` for some
`n`, take such a `q`, its value `b = (lit q).2` and the least such `n`, and
let `V s x := if n ≤ x then b else !b`; otherwise `V s x := decide (x % 2 =
0)`.  Then for every atom `q` of `φ` and every `t`:

    St U' q true t  ↔  St V (lit q).1 (lit q).2 t

(stability is monotone in `t`, so two atoms that are each stable at some
time are both stable at the later one).  A congruence lemma, by induction
on `φ` with `d` and `t` general (`shift_shift`):

    (∀ atoms q of φ, ∀ t, St U' q true t ↔ St V (lit q).1 (lit q).2 t) →
      ∀ d t, LSolves pos φ d (shift U' t) ↔ LSolves lit φ d (shift V t)

and at `t = 0` the right side holds by the choice of `d₀`.

`PSTCompleteInjective`: for an injective reading every member of `Same
lit` is `p ↠ p`, which is derivable; `CirD.cut` removes them.

### Task C

Soundness of the three: an `IPLND` derivation is a `LaxND` derivation
(`ipl_to_lax`); an instance of `IAx` is an instance of `CAx` (`split`,
`linear`), since a flat formula is ∨-free; `MAx.kp` is `IAx.split`; an
instance of `MAx.lin` is derivable in `CirD ∅` by `MendlerLinSound` and
`cirD_iff`.  So `IpcD IAx Γ φ → CirD Γ φ`, and likewise for `MAx`; end with
`cirD_iff`, or with the hypothesis `PSTComplete`.

Completeness is conservativity: **for ◯-free `Γ` and `φ`, `CirD Γ φ →
IpcD IAx Γ φ`**.  (Then `IAx` from `MAx`: `IAx.split` is `MAx.kp`, and
`[α ↠ β | β ↠ α] D` follows from `MAx.lin` at `γ := D`, `φ := α`, `ψ := β`
in IPC.)  The design is an interpretation `T` of the whole language in its
◯-free part:

    T p = p     T ⊥ = ⊥     T commutes with ∧, ∨, ↠
    T (◯φ) = orList ((nf (T φ)).map fun α => ¬¬α)

where `nf` is the normal form of `CircuitComplete.lean` and `orList [] = ⊥`,
`orList [x] = x`, `orList (x :: y :: l) = x ∨ orList (y :: l)` (the
singleton without `∨` matters: `T` must take ∨-free formulas to flat ones).
Write `⊢ᵢ` for derivability in IPC from instances of `IAx`.  What is needed:

1. The derived rules of `⊢ᵢ` (weakening, `mp`, deduction, cut, the rules for
   `∧` and `∨`).  Either prove them for `IpcD Ax` directly (weakening for
   `IPLND` is an induction), or work with `LaxND` from lists of instances
   and convert at the end by `conservativity_IPL`: the instances of `IAx`
   are ◯-free.
2. The normal form in the fragment: for ◯-free `χ`, every member of `nf χ`
   is flat, `χ ⊢ᵢ bigOr (nf χ)`, and `α ⊢ᵢ χ` for each `α ∈ nf χ`.  This is
   `nf_equiv` with its lemmas (`split_bigOr`, `choices_elim`,
   `choices_apply`), for `⊢ᵢ`; the only axiom used is *split*, with a flat
   antecedent.
3. Facts about `T`: `T φ` is ◯-free; `T φ = φ` for ◯-free `φ`; for ∨-free
   `φ`, `nf φ` has one member, and `T φ` is flat.
4. The lax rules.  `laxIntro`: `T φ ⊢ᵢ bigOr (nf (T φ))` by 2, and `α ⊢ ¬¬α`.
   `laxElim`: given `orList (¬¬α)` over `α ∈ nf (T φ)`, and `T φ ⊢ᵢ T (◯ψ)`;
   for each `α`, `α ⊢ᵢ T φ` by 2, so `⊢ᵢ α ↠ orList (¬¬β)` over `β ∈ nf (T
   ψ)`; `α` is flat, so *split*, used once for each disjunct, gives a `β`
   with `α ↠ ¬¬β`; and `¬¬α, α ↠ ¬¬β ⊢ ¬¬β` in IPC.
5. The image of each schema is `⊢ᵢ`-derivable.  *noFail*: `¬¬¬⊥`.
   *orDist*: `nf (φ ∨ ψ) = nf φ ++ nf ψ`, and `orList (l₁ ++ l₂) ⊢ orList l₁
   ∨ orList l₂`.  *split*: an instance of `IAx.split`, by 3.  *linear*: an
   instance of `IAx.linear`, by 3.  *delay*: with `nf α = [a]`, `nf β =
   [b]`, the image is `[¬¬a ↠ ¬¬b | (¬¬a ↠ ¬¬b) ↠ ¬¬a] D'`; it follows in
   IPC from the one instance `[a ↠ ¬a | ¬a ↠ a] D'` of `IAx.linear` (if
   `¬a`, the first case holds; if `¬¬a`, the second).  *wait*, *bounded*:
   the image of `std C` is `¬¬(T C) ↠ ¬¬c` with `nf (T C) = [c]`, derivable
   by 2; so the second case of *wait* is available, and the premise of
   *bounded* is discharged.
6. Induction on `LaxND Δ φ`: `Δ.map T ⊢ᵢ T φ`; then cut the images of the
   axioms.

The screen: the images of the schemas with `◯`, of four theorems of PLL
and of two other valid formulas were evaluated valid by `decide
(UnboundedValid …)`.

### Task D

The model is `canonModel 𝒱`: `upModel 𝒱` of `CircuitSchematicFrames.lean`,
with the valuation "the atom is true at every point of the set".

* `IsTruth.force_iff`, at the substitution `PLLFormula.prop` (`subst_id`)
  and the truth predicate `TE (fun _ X => X)` (`isTruth_TE`; it is `Pt.T`
  up to `Finset.image_id`), gives for every world `U`:
  `force U φ ↔ ∃ α ∈ nf φ, ∀ k ∈ U.1, Pt.T α k.1`.
* A valid `ψ` is forced at every world, whatever its atoms:
  `exists_derivable` gives `α ∈ nf ψ` true in all frames, and a point of
  `U` is a world of a frame.
* If `φ` is over `𝒱` and forced at the world of all points, some `α ∈ nf φ`
  is true at every point of every proper frame over `𝒱`; then
  `frameValid_of_proper` and `unboundedValid_iff_frames`.
* `FiniteModelProperty` from `CanonicalModel` at `𝒱 := (atoms φ).toFinset`;
  the instance `Finite (upModel …).W` is in the file.

### Task E

For each of the three schemas `s`, a map `τ` on formulas that commutes with
`⊥`, `∧`, `∨`, `↠` and atoms, such that (i) a `LaxND` derivation of `φ`
from `Δ` gives a `LaxND` (or `IPLND`) derivation of `τ φ` from `Δ.map τ`,
(ii) `τ χ` is valid for every instance `χ` of the other six schemas, (iii)
`τ χ₀` is not valid for one instance `χ₀` of `s`.  Then a derivation of `χ₀`
without `s` would make `τ χ₀` derivable in `CirD ∅`, hence valid
(`cirD_sound`).  For (ii), a `τ`-image is valid because it is an instance
of `CAx` again or is derivable in `CirD ∅` from one; `τ` keeps formulas
∨-free.

* *noFail*: `τ (◯φ) := ⊥ ↠ ⊥`.  The image of `¬◯⊥` is `¬(⊥ ↠ ⊥)`, not
  valid.  Images: *orDist*, *delay*, *wait*, *bounded* are derivable in IPC
  (`◯` has become true); *split* and *linear* are instances again.
* *orDist*: `τ (◯φ) := ¬¬(τ φ)`.  `χ₀ := ◯(p ∨ q) ↠ ◯p ∨ ◯q`, image `¬¬(p ∨
  q) ↠ ¬¬p ∨ ¬¬q`, not valid.  Images: *noFail* is `¬¬¬⊥`; *split*,
  *linear* are instances again; *delay* becomes `[¬¬α ↠ ¬¬β | (¬¬α ↠ ¬¬β) ↠
  ¬¬α] D'`, derivable from the instance `[α ↠ ¬α | ¬α ↠ α] D'` of *linear*;
  *wait* and *bounded*: the image of `std C` is `¬¬C' ↠ ¬¬C'`.
* *bounded*: `τ := erase` (`conservativity_prop` is (i)).  The schema is
  `(std C ↠ α) ↠ α` with `α` flat and `C` ∨-free.  Take `C := p` and `α :=
  ¬¬p ↠ p`: `χ₀ := (std p ↠ (¬¬p ↠ p)) ↠ (¬¬p ↠ p)`, its image
  `((¬¬p ↠ p) ↠ (¬¬p ↠ p)) ↠ (¬¬p ↠ p)`, not valid.  Images: *noFail*
  is `¬⊥`; *orDist* is `φ ∨ ψ ↠ φ ∨ ψ`; *split*, *linear* are instances
  again; *delay* becomes `[α ↠ β | (α ↠ β) ↠ α] D'`, from the instance
  `[(α ↠ β) ↠ α | α ↠ (α ↠ β)] D'` of *linear*; *wait* becomes `A' ↠ [A' |
  ¬¬C' ↠ C'] D'`, derivable in IPC by the first case.

Not valid, proved without evaluation: a solution of a formula `¬¬X ↠ …` is
a function on a type with one element, so it is one fixed value; test it on
a designed execution.  For `¬¬p ↠ p`: `p` true from time 1 on and false at
time 0.  For `¬¬(p ∨ q) ↠ ¬¬p ∨ ¬¬q`: the solution picks a side for every
execution at once; `q` constant true and `p` constant false refutes the
left side, and the other way round.  (`unboundedValid_iff_universal` gives
the reading `pos`.)  Screened by the decision procedure: both formulas are
evaluated not valid.

### Task F

*split*.  Truth at a world of a frame, `Tr 𝒞 ℰ φ m X`, is closed under the
rules of `LaxND`: a frame is a constraint model (worlds `(m, X)` with `X ∈
𝒞` if `m`, `X ∈ ℰ` if not; `R_i`: the state grows and a running world sees
only running worlds; `R_m`: from a running world all later running worlds,
from a waiting world itself; no fallible world), and forcing there is `Tr`;
or prove directly, by induction on the derivation, that what is derivable
from formulas true at every world of a frame is true at every world of it
(`Tr.mono`).  Every instance of the six other schemas is true at every
world of every frame: the ∨-free instances because they are valid
(`cax_sound`, then `trueIn_of_force`); *orDist* by hand.  The instance

    (std s ↠ s ∨ std t) ↠ (std s ↠ s) ∨ (std s ↠ std t)

is false at the waiting world `∅` of the frame `𝒞 = {∅, {s}, {s, t}}`,
`ℰ = {∅, {s}}` (atoms `"s"`, `"t"`).  Screened: `decide (Tr 𝒞 ℰ χ false ∅)`
is evaluated `false`, and `IsFrame 𝒞 ℰ` `true`.  For the kernel, `decide`
may or may not reduce on `Finset String`; if it does not, unfold `Tr` by
`simp` and argue.

*linear*.  A constraint model with five worlds: the nonempty up-sets of the
order `r < m₁, m₂ < t` (so `{t}`, `{m₁,t}`, `{m₂,t}`, `{m₁,m₂,t}` and the
whole), `R_i U V := V ⊆ U`, `R_m U V := V = U ∨ V = {t}`, no fallible world,
atoms true at a set when true at each of its points, with `p` at `m₁, t`,
`q` at `m₂, t`, `s` at `m₁, m₂, t`.  The whole set does not force
`[p ↠ q | q ↠ p] s`.  Every instance of the other six is forced at every
world, for all formulas: in this model `◯χ` holds at `U` iff `χ` holds at
`{t}`, so `◯` is `¬¬`, `std C` is forced, and each `◯α` is forced
everywhere or nowhere (which gives *delay*, *wait*, *bounded*); a ∨-free
formula holds at `U` iff it holds at the up-set of each point of `U`, which
gives *split* by the usual argument with a union of two up-sets.  This
argument is on paper only: no cell was run.  If it fails, say where.

## Limits

A goal that is not reached ends OPEN, with what was tried.  If a statement
is false, the countermodel is the result.  Nothing here is a reason to stop
and ask: decide, and say what you decided in the report.

## Done looks like

Your file on disk, elaborating clean; the report described above.
