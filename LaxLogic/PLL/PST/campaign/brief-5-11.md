# Brief: PST, stage 5, task 11: effective versions (E1 to E5)

Header time from `date`: 2026-12-19 13:10 GMT.  The target, the place of the
files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last).
The "Rules for every task" of `brief-2-1.md` hold word for word, with the
changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  Two agents work from this brief at the same time,
each on its own files; the operator edits other files: touch only yours.

## The statements

`LaxLogic/PLL/PST/Effective/Statements.lean` (committed `34386b22`; read it
first, header included; it is built, so `import` it).  Every definition there
is a program within [propext].  The goals:

* E1 `CanonECriterion`: for a Boolean table `Q` that is a partial order with
  least element `r`, and `D` relating up-masks only,
  `¬ KripkeValid (canonE Q r D) ↔ @Cover Q.Pt (Q.po h) (Q.decodeD D)`.
* E2 `CheckSound`: `checkCounter φ c = true → ¬ MaskValid φ`.
* E3 `MaskBridge`: `KripkeValid φ ↔ MaskValid φ`.
* E4 `CheckComplete`: `¬ KripkeValid φ → ∃ c, checkCounter φ c = true`.
* E5 `MLPi1`: `KripkeValid φ ↔ ∀ n, mlCheckN n φ = true`.

`KripkeValid` is in `LaxLogic/PLL/Semantics/Circuits.lean` (§10, with
`medvedevModel`); `force` is `ConstraintModel.force`
(`LaxLogic/PLL/Semantics/Kripke.lean`).  The screen of the statements is in
`decisions.md`, entry of 13:10.

## Agent A: E2 to E5, and a search

Files: `LaxLogic/PLL/PST/Effective/Check.lean` (the theorems), namespace
`PLLND.PST.Eff.Mask`; `LaxLogic/PLL/PST/Effective/Search.lean` (a producer
and its tests), namespace `PLLND.PST.Eff.Search`.  Goals:
`theorem checkSound : CheckSound`, `maskBridge : MaskBridge`,
`checkComplete : CheckComplete`, `mlPi1 : MLPi1`.  End `Check.lean` with

    #axioms_within PLLND.PST.Eff.Mask.checkSound [propext, Quot.sound]
    #axioms_within PLLND.PST.Eff.Mask.maskBridge [propext, Classical.choice, Quot.sound]
    #axioms_within PLLND.PST.Eff.Mask.checkComplete [propext, Classical.choice, Quot.sound]
    #axioms_within PLLND.PST.Eff.Mask.mlPi1 [propext, Classical.choice, Quot.sound]

E2 is to be within [propext, Quot.sound], the standing set for certifiers:
no `Classical.*`, no `by_contra` on an undecidable proposition, and check
each Mathlib lemma you use (`#axioms_within` will tell you).  The other three
may be classical: that is where the classical steps are meant to be.

The operator's design (another is welcome):

1. **E2.**  From `checkCounter φ c = true`: the world is in `worlds c.n`;
   every atom named in `c.val` is hereditary under `c.v` (note `c.v` reads
   the first entry for an atom, and the check reads `c.v` too, so they
   agree); an atom not named is false everywhere, so hereditary.  So
   `Hered c.n c.v`, and `MaskValid φ` would force `φ` at the world.
2. **One lemma for E3** (`force_iff_mforce`).  Write `maskSet m : Set (Fin n)`
   for `{i | m.testBit i}`, and classically `maskOf S := ∑ i ∈ S, 2 ^ i` for
   `S : Set (Fin n)`, with `maskSet (maskOf S) = S`, `maskOf S ∈ worlds n`
   when `S` is nonempty, and `subMask (maskOf E) (maskOf D) ↔ E ⊆ D`.  For a
   persistent set valuation `V` on `Fin n`, put
   `vb a m := decide (maskSet m ∈ V a)` (classical).  Then for every world
   `D`, `(medvedevModel (Fin n) V hV).force D φ ↔ mforce n vb (maskOf D) φ = true`,
   by induction on `φ`; the `↠` case ranges over the worlds below `D` on
   one side and the masks below `maskOf D` on the other, matched by
   `maskOf`/`maskSet`.  E3, right to left: apply it with `vb` (hereditary
   since `V` is persistent).  Left to right: from a hereditary Boolean `v`,
   put `V a := {S | ∃ m ∈ worlds n, v a m = true ∧ S ⊆ maskSet m}`
   (persistent by construction; note the empty set is allowed); then
   `vb a m = v a m` on worlds, by heredity of `v`; and `mforce` depends only
   on the values at worlds (`mforce_congr`).
3. **E4.**  E3 and a classical push of the negation give `n`, a hereditary
   `v` and a world `d` with `mforce n v d φ = false`.  The certificate:
   `⟨n, (atomsOf φ).eraseDups.map fun a => (a, (worlds n).filter (v a)), d⟩`;
   `mforce_congr` on the atoms of `φ` (atoms not in `φ` do not matter).
4. **E5.**  By E3 it is `MaskValid φ ↔ ∀ n, mlCheckN n φ = true`.  Left to
   right: each valuation of `valsFor n as` is false outside `as`, so
   `heredB` on `as` gives `Hered`.  Right to left: a hereditary `v` agrees on
   `as` and on the worlds with the member of `valsFor n as` whose numbers are
   `s_a := ∑ m < 2 ^ n with v a m, 2 ^ m`; `mforce_congr`.
5. **The search** (`Search.lean`, code, no bound): `searchCounter (φ) (maxN) :
   Option Counter`, which tries `n = 1, …, maxN`, the valuations of
   `valsFor n` of the atoms of `φ` (each once) that are hereditary, and the
   worlds, and returns the first certificate.  Tests, each with its output
   pinned in a comment and the found certificate checked by `decide` in an
   `example`: `p ∨ ¬p` (found at `n = 2`); `canonE` of the one-point table
   and of the two-element chain (`decisions.md` has them; found at `n = 1`
   and `n = 2`); `p ↠ p` (none up to `n = 2`).  Cap every `#eval`:
   `lake env lean -M 8000`; the number of valuations is `2 ^ (2 ^ n)` per
   atom, so keep `maxN` at 2 or 3 in the tests.

## Agent B: E1

File: `LaxLogic/PLL/PST/Effective/Canon.lean`, namespace
`PLLND.PST.Eff.Canon`.  Goal: `theorem canonECriterion : CanonECriterion`.
End the file with

    #axioms_within PLLND.PST.Eff.Canon.canonECriterion [propext, Classical.choice, Quot.sound]

U1 is proved (`LaxLogic/PLL/PST/Undecidability/Criterion.lean`,
`canonCriterion`, and its restatement `canon_criterion` in `Results.lean`);
read `Criterion.lean`, in particular `force_Delta`, `force_conjAll`,
`force_iff'`, `pa_inj`, `mem_upsets`.  The operator's design is a transfer to
U1 (another is welcome; reproving U1 for `canonE` from scratch is the
fallback):

1. With `h : Q.IsPO`, put `P := Q.Pt` with `Q.po h` and a `Finite` instance
   (from `Fin Q.n`), `r' := ⟨r, hr⟩`, `D' := Q.decodeD D`.  U1 gives
   `¬ KripkeValid (canon P r' D') ↔ Cover P D'`; its hypothesis on `D'` comes
   from yours (`maskSet` of an up-mask is an upper set).
2. **The dictionary.**  Classically `maskOf a := ∑ i ∈ a, 2 ^ i` for
   `a : Set P`.  `maskSet`/`maskOf` are inverse between sets of points and
   masks below `2 ^ Q.n`; up-masks (`Q.isUp`, `Q.ups`) correspond to upper
   sets; `&&&`, `|||`, `Q.himp`, `0`, `Q.full`, `Q.full ^^^ (1 <<< r)`
   correspond to `∩`, `∪`, `Undec.himp`, `∅`, `univ`, `{q | q ≠ r'}`.
3. **`force_DeltaE`**, the analogue of `force_Delta`: `DeltaE Q D` is forced
   at a world iff `¬ pe 0`, `pe Q.full`, and for all `a b ∈ Q.ups` the `&&&`
   and `himp` clauses, and the `|||` clause when `D a b`.  You need
   `pe` injective on masks: `pe m = .prop ("u" ++ Nat.repr m)`; injectivity
   of `Nat.repr` may be in Mathlib (`Nat.toDigits`, `Nat.digits`); find it
   or prove it.
4. **The transfer.**  In a fixed frame, a valuation `v` for the `pe` atoms
   gives one for the `pa` atoms, `v' (pa-name of a) := v (pe-name of maskOf a)`
   (classical; `pa_inj`), and conversely.  By 3, `force_Delta` and the
   dictionary, `Δ` and `ΔE` are forced at the same worlds, and so are the two
   conclusions.  So `KripkeValid (canonE Q r D) ↔ KripkeValid (canon P r' D')`,
   and E1 follows from 1.

If a statement looks false to you, do not change it: report the countercase.
