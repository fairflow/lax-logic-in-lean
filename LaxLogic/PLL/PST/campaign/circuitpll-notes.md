# Circuit-PLL, the `◯`-free fragment: notes of task 5.5

Brief: `brief-5-5.md`.  Files: `LaxLogic/PLL/CircuitPLL/` (`Statements.lean`,
`Basic.lean`, `Cells.lean`, and the proof files named below).

## 2026-12-19 03:53 GMT. Statements

`Statements.lean` committed alone (`cdd3049`).  The semantics `Holds`,
`CValid` transcribes the word semantics of F&M's proof of Proposition 7.3:
states are lists of atoms (only membership is used), the order is
`List.IsInfix` on non-empty factors.  The clause for `◯` is a placeholder
(false at every word); every statement that quantifies over formulas is
restricted to `isIPL` formulas.  The reduction from timing diagrams to words
is F&M's argument, not mechanised; the docstring says so.

Choices made in the statements:

* E1 is stated twice: `IPCSound` for `IPLND`, `LaxIPLSound` for `LaxND` on
  `isIPL` formulas.
* E3 and E4 each have a cell statement (`SplitFails`, `NNOrFails`, truth
  at the given word) and a validity statement (`SplitNotValid`,
  `NotSubstClosed`).
* E5 reads "in St" as `PST.StD ∅`, the calculus St.
* E6 is stated with the bound and the decision as parameters
  (`ShortRefutation B`, `Decides f`), as `RunStatements.lean` does for
  `validB`.  Either statement is trivial with a function chosen by
  `Classical.choice`; what makes a proof of it a decidability result is
  that the `B` or `f` given is a definition whose axioms are pinned without
  `Classical.choice`.

## 2026-12-19 03:55 GMT. The designed cells

`Cells.lean`, 18 cells, all `decide +kernel` on `holdsB`, axioms within
`[propext, Quot.sound]`.  Every cell of E2 evaluates to `true`: Gabbay and
de Jongh on `p, q, r` at three-, four- and five-state words with the atoms
on different states; on `¬p, ¬q, ¬r` at words whose states each lack one
atom; on `p ↠ q, q ↠ r, r ↠ p`.  Scott's axiom for `M` an atom, `¬p`,
`p ↠ q`, `p ∨ q` at words alternating `M` and not `M`.  `¬¬p ↠ p` at three
words.  The controls (linearity at `[{p}, {q}]`, `p ∨ ¬p` at `[{p}, {}]`)
evaluate to `false`.  E3 and E4: *split* at `[{q}, {p}, {r}]` and
`¬¬(p ∨ q) ↠ p ∨ q` at `[{p}, {q}]` evaluate to `false`, as the brief says.

Why E2 should hold (the plan of the proofs), on paper:

* *Gabbay and de Jongh*: a shortest word `x` where the antecedent holds and
  `L ∨ M ∨ N` fails has factors `y₁ ⊨ L, ⊭ M ∨ N`, `y₂ ⊨ M, ⊭ L ∨ N`,
  `y₃ ⊨ N, ⊭ L ∨ M`, all proper; each is a factor of `x.tail` or of
  `x.dropLast` (the only two immediate successors), where `L ∨ M ∨ N`
  holds by minimality.  If `L` holds at `x.tail`, then `y₂`, `y₃` are
  factors of `x.dropLast`, and each disjunct at `x.dropLast` contradicts
  `y₂` or `y₃` by persistence.  The other cases are the same.
* *Scott's axiom*: if `¬M ∨ ¬¬M` fails at `x`, some state `a` of `x` has
  `[a] ⊨ M` and some state `b` has `[b] ⊭ M`; so some two adjacent states
  `[c, d]` of `x` differ in this way.  At `[c, d]`, `¬¬M ↠ M` holds (its
  factors are `[c]`, `[d]`, `[c, d]`, and `¬¬M` fails at `[c, d]`), and
  `M ∨ ¬M` fails.  So the antecedent fails at a factor of `x`.
* `¬¬p ↠ p`: `¬¬p` holds at `w` iff `p` is in every state of `w`.

## 2026-12-19 04:03 GMT. E1 to E5 PROVED

`Basic.lean` (factors, `holdsB` and `holdsB_iff`, persistence `holds_mono`,
`holds_not_iff`, `holds_notnot_iff`, `factor_proper`, `cvalid_ifThen_iff`)
and `Results.lean`, both checked with `lake env lean -M 8000`, no output
(the pins `#axioms_within` pass silently; one pin was watched to fail on
purpose, in a scratch file: `holds_notnot_iff` against `[propext]`).

* E1 `ipcSound`, `laxIPLSound` (the latter through `conservativity_IPL`).
* E2 `gdjValid`, `scottValid`, `nnAtomValid`, by the arguments above.
* E3 `splitFails`, `splitNotValid`; E4 `nnOrFails`, `notSubstClosed`
  (`decide +kernel` on `holdsB`): axioms `[propext, Quot.sound]` for the
  cells and `splitNotValid`.
* E5 `incomparable`: `Run.validB (¬¬p ↠ p) = false` and
  `Run.validB splitPQR = true` by `decide +kernel`, through
  `Run.validB_iff` and `PST.stComplete`.

No scheme of F&M's list (the `◯`-free three) was refuted.

## E6: the plan

The profile of a word `u` is the set of subformulas of `φ` true at `u`.
Two facts of the semantics (`|w| ≥ 2`):

* the profile of `w` is a function of the profiles of `w.tail` and
  `w.dropLast` (each factor of `w` is `w` or a factor of one of them);
* if the profile of `w.tail` is contained in that of `w.dropLast`, the
  profile of `w` is that of `w.tail` (absorption).

The state of a word `u` is the set `S(u)` of the profiles of its non-empty
suffixes; by persistence it is a chain.  Then `S(u) = S(u')` implies
`S(u a) = S(u' a)` for every state `a` (by induction on the suffixes, with
absorption where two consecutive suffixes have the same profile), and the
profile of `u` is the least member of `S(u)`.  So two prefixes of a
refuting word with the same state can be cut out: a shortest refuting word
has length at most the number of sets of profiles, `2 ^ 2 ^ n`, `n` the
number of subformulas.

## 2026-12-19 04:09 GMT. E6 PROVED; the register

`Decide.lean`, the plan above, mechanised.  `bound φ = 2 ^ 2 ^ |subs φ|`
(`subs φ` the list of subformulas, repetitions counted), and `cvalidB φ`
checks `holdsB φ` at every non-empty word of length at most `bound φ` over
the sublists of `atoms φ`.  `#certify_structural` (lean-certify, R3) passes
on `cvalidB`; `bound` and `cvalidB` print `[propext]`.  The bound is a tower
and `cvalidB` cannot be run on any formula of interest: E6 is decidability,
not an algorithm.

The right congruence `S φ u = S φ u' → S φ (u ++ z) = S φ (u' ++ z)`
(`S_append`), with `S φ u` determining the profile (`prof_eq_of_S`) and
finitely many values of `S φ`, is the finite-index right congruence that
makes the set of words where `φ` holds a regular language (Myhill and
Nerode): F&M's claim in the proof of Proposition 7.3, in this form.
"Regular" in Mathlib's sense (`Language.IsRegular`) is not stated.

Two facts used on the way, each PROVED for every formula (no `isIPL`
needed, `◯` being false everywhere): the profile of `w` is a function of
those of `w.tail` and `w.dropLast` (`holds_congr2`), and absorption
(`holds_absorb`).

| goal | statement | theorem | verdict | axioms |
|---|---|---|---|---|
| E1 | `IPCSound` | `Results.ipcSound` | PROVED | `[propext, Quot.sound]` |
| E1 | `LaxIPLSound` | `Results.laxIPLSound` | PROVED | `[propext, Quot.sound]` |
| E2 | `GdJValid` | `Results.gdjValid` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| E2 | `ScottValid` | `Results.scottValid` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| E2 | `NNAtomValid` | `Results.nnAtomValid` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| E3 | `SplitFails` | `Results.splitFails` | PROVED (a kernel-checked counterexample to *split*) | `[propext, Quot.sound]` |
| E3 | `SplitNotValid` | `Results.splitNotValid` | PROVED | `[propext, Quot.sound]` |
| E4 | `NNOrFails` | `Results.nnOrFails` | PROVED (counterexample) | `[propext, Quot.sound]` |
| E4 | `NotSubstClosed` | `Results.notSubstClosed` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| E5 | `Incomparable` | `Results.incomparable` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| E6 | `ShortRefutation bound` | `Decide.shortRefutation` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| E6 | `Decides cvalidB` | `Decide.decides` | PROVED | `[propext, Classical.choice, Quot.sound]` |

Axioms as printed by `#print axioms` in a scratch file importing the three
modules (`_out/cpll/probe.lean`, which also checks each theorem against its
named statement with `example`); the files pin them with `#axioms_within`.

What is not mechanised: the reduction from timing diagrams to words (F&M's
argument), so every verdict above is about the word semantics, and about
Circuit-PLL only through that reduction.
