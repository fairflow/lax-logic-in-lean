# Brief: PST, stage 2 (Prove), task G

Written 2026-12-18, after 15:41 GMT (the clock, read in the call before this
file was written).

The target, the place of the files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md`, the first entry.  The rules for
every task of `brief-2-1.md` ("Rules for every task") hold for this task
word for word: read them there first.

All paths below are from the root of the checkout you were started in,
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
You work in that checkout, beside the operator and other agents.  Do not
change directory.

## The task

One goal, a named proposition of `LaxLogic/PLL/PST/StatementsStandard.lean`
(namespace `PLLND.PST`):

    MendlerStandard : Prop :=
      ∀ (S : Type) (lit : Reading S), ManySignals lit →
        ∀ φ : PLLFormula, isIPL φ → (StandardFor lit φ ↔ FiniteProblemValid φ)

It is Mendler's Theorem 4.10 (Logic J. IGPL 8(6), 2000, §4.3),
`S(PST-I) = MV`, in his form: a reading `lit` of the atoms is fixed, and the
instances are by `◯`-free formulas.

| task | goal | your file | your namespace |
|---|---|---|---|
| G | `MendlerStandard` | `LaxLogic/PLL/PST/Results/Standard.lean` | `PLLND.PST.Standard` |

"Done" is: your file elaborates with no error, with no `sorry` and no
`native_decide`; in your namespace

    theorem mendlerStandard : MendlerStandard := …

and the file ends with

    #axioms_within PLLND.PST.Standard.mendlerStandard [propext, Classical.choice, Quot.sound]

Check your file with the lakefile's options, which `lake env lean` does not
pass by itself:

    gtimeout 900 lake env lean -M 8000 -DautoImplicit=false LaxLogic/PLL/PST/Results/Standard.lean

Your file imports `LaxLogic.PLL.PST.StatementsStandard` and what it needs of
`LaxLogic.PLL.PST.Results.Exclusion` (built) and of
`LaxLogic/PLL/Semantics/`.

## Read, in this order

1. `LaxLogic/PLL/PST/StatementsStandard.lean`: the goal and its two
   definitions.
2. `LaxLogic/PLL/PST/Statements.lean` for `ValidFor`.
3. `LaxLogic/PLL/Semantics/CircuitSchematic.lean`, §3
   (`finiteProblem_of_schemValid`, `schemValid_of_finiteProblem`,
   `schemValid_iff_finiteProblem`): the same theorem with all readings taken
   at once and instances that may contain `◯`.
4. `LaxLogic/PLL/Semantics/Circuits.lean`, §9: `disj`, `disj_maps`,
   `atomName`, `atomName_inj`, `finiteProblem_iff_schematic` (read its
   proof: the second half is the part to do again), `fwd`, `bwd`,
   `transfer`, `singleton_erase`, `constantCircuits_iff_singleton_pos`.
5. `LaxLogic/PLL/PST/Results/Exclusion.lean`, §2: `St`, `lsolves_congr`
   (two executions, each under a reading of its own, in which the atoms of a
   formula are stable from the same times on, have the same solutions of
   it).
6. `LaxLogic/PLL/Semantics/CircuitLogic.lean` to line 40
   (`UnboundedValid`, `unboundedValid_iff`), `CircuitComplete.lean` for
   `pos` and `unboundedValid_iff_universal`.

## The operator's design

Another design is welcome: what counts is the theorem.

**Right to left.**  `FiniteProblemValid φ` gives `SchemValid φ`
(`schemValid_of_finiteProblem`, which needs `isIPL φ`), so
`UnboundedValid (subst σ φ)` for every `σ`, and `UnboundedValid ψ` gives
`ValidFor lit ψ` by its definition (take the `S` and the `lit`).

**Left to right.**  The proof of `finiteProblem_iff_schematic`, right to
left, uses the hypothesis `∀ σ, SingletonValid (subst σ φ)` only at the
substitutions

    σ_k a := disj (atomName a) (k a)        (k : String → Nat),

which are `◯`-free.  So first prove, by that proof with the hypothesis
narrowed,

    ∀ φ, (∀ k : String → Nat, SingletonValid (subst (fun a => disj (atomName a) (k a)) φ)) →
      FiniteProblemValid φ.

Then, for each `k`, `SingletonValid (subst σ_k φ)` is to come from
`StandardFor lit φ`.  Let `ρ` be the map of `ManySignals lit`: the constants
`ρ q` are read by `lit` as statements `a_q = 1` about pairwise different
signals `a_q := (lit (ρ q)).1`.  Take the instance

    σ'_k a := disj (fun i => ρ (atomName a i)) (k a),

which is `◯`-free, so `ValidFor lit (subst σ'_k φ)`.  With
`ren ρ ψ := subst (fun q => .prop (ρ q)) ψ` one has
`subst σ'_k φ = ren ρ (subst σ_k φ)` (induction on `φ`, and on `k a` for
`disj`).  The step that needs work is the transfer

    ValidFor lit (ren ρ ψ) → ValidFor pos ψ        (pos q = (q, true)),

for every `ψ`: given an execution `W : Exec String`, the execution
`V : Exec S` with `V a t := true` iff `a = a_q` and `W q t = true` for some
`q` (classically; `q` is unique because `q ↦ a_q` is injective) has
`V a_q t = W q t`, so the atom `ρ q` under `lit` at `V` is the atom `q`
under `pos` at `W`, at every shift.  `LSol (ren ρ ψ)` and `LSol ψ` are the
same type up to the renaming: either prove the equality of types and
transport, or give the two maps between them by recursion on `ψ`, as `fwd`
and `bwd` do for `Sol`, or state the transfer for the reading `lit ∘ ρ` and
the formula `ψ` itself, with a lemma that `LSolves lit (ren ρ ψ)` is
`LSolves (fun q => lit (ρ q)) ψ` up to that map.  With the two readings on
one formula, `lsolves_congr` of `Exclusion.lean` is the induction already
done.

From `ValidFor pos ψ` (which is `∃ d, ∀ V : Exec String, LSolves pos ψ d V`)
get validity in every constant circuit under `pos` (as in
`unboundedValid_iff`, first half, with `circuit_force_iff`), then
`SingletonValid (erase ψ)` by `constantCircuits_iff_singleton_pos`, then
`SingletonValid ψ` by `singleton_erase`: this is the chain of
`finiteProblem_of_schemValid`.

## Your report

Which goal is proved, with the name of the theorem; what the last check
printed; if it is not proved, where it stopped, and the lemmas that are
proved; anything in the statement or in the modules you read that looked
wrong (a refutation is a result: do not change the statement).  State
PROVED only for what the last check shows.
