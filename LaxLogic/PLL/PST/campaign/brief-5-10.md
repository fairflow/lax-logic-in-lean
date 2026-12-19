# Brief: PST, stage 5, task 10: the canonical-formula criterion for ML

Header time from `date`: 2026-12-19 11:58 GMT.  The target, the place of the
files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last).
The "Rules for every task" of `brief-2-1.md` hold word for word, with the
changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  The operator edits other files at the same time:
touch only yours.

## The question

`LaxLogic/PLL/PST/Undecidability/Statements.lean` (committed, read it first,
header included) states U1, `CanonCriterion`: for a finite partial order `P`
with least element `r`, and `D` relating upsets only,

    ¬ KripkeValid (canon P r D)  ↔  Cover P D

`KripkeValid` (`LaxLogic/PLL/Semantics/Circuits.lean`, §10, with
`medvedevModel`) is validity in the Medvedev frames on `Fin n`; by
`finiteProblem_iff_kripke` it is Medvedev's logic ML.  `canon P r D` is
Almeida and Knudstorp's canonical formula `Δ(P, D) ↠ p_{P∖{r}}`; `Cover` is
their `E(P, D)`.  The theorem is their Theorem 2.16 (arXiv 2609.13359,
which derives it from Bezhanishvili and Bezhanishvili's criterion); it has
not been mechanised anywhere.  Their Lean is NOT available to you: do not
look for it, do not download anything.

## Your file

`LaxLogic/PLL/PST/Undecidability/Criterion.lean`, namespace
`PLLND.PST.Undec`.  The goal: `theorem canonCriterion : CanonCriterion`.
Imports: the statements file, and any module of `LaxLogic/PLL/` and Mathlib.
Check with

    gtimeout 900 lake env lean -M 8000 LaxLogic/PLL/PST/Undecidability/Criterion.lean

End the file with

    #axioms_within PLLND.PST.Undec.canonCriterion [propext, Classical.choice, Quot.sound]

Name the main lemmas as below (the operator will cite them).

## The operator's design (another is welcome)

Notation: in `medvedevModel V v hv` the worlds are `World V`, `D ≤ E` means
`E.1 ⊆ D.1`, `Rm` is equality, no world is fallible; `force` is
`ConstraintModel.force` (`LaxLogic/PLL/Semantics/Kripke.lean`), with
`force_hered`.  Write `A(D)` for a set of points of `P` attached to a world.

1. **Formula facts.**  `force_conjAll : force D (conjAll l) ↔ ∀ φ ∈ l, force D φ`;
   `force_iff' : force D (iff' A B) ↔ ∀ E, E.1 ⊆ D.1 → (force E A ↔ force E B)`;
   `mem_upsets : a ∈ upsets P ↔ IsUpperSet a`; `pa_inj : pa a = pa b → a = b`
   (`atomName_inj` and the injectivity of `Finite.equivFin`).

2. **Transfer along an injective map** (`force_image`).  For `g : V → U`
   injective and `v` a persistent valuation on `U`, put
   `v' s := {S | g '' S ∈ v s}` (persistent).  Then for every formula and
   every `S : World V`,
   `(medvedevModel V v' _).force S φ ↔ (medvedevModel U v _).force ⟨g '' S, _⟩ φ`.
   The `↠` case: every `E ⊆ g '' S` is `g '' (g ⁻¹' E)`, with
   `g ⁻¹' E ⊆ S`.  The `◯` case is trivial (`Rm` is equality).

3. **Validity at the root** (`kripkeValid_iff_root`):
   `KripkeValid φ ↔ ∀ (V : Type) [Finite V] [Nonempty V] v hv,
   (medvedevModel V v hv).force ⟨Set.univ, _⟩ φ`.  Right to left: a world
   `D` of the frame on `Fin n` is the image of the root of the frame on the
   subtype `{x // x ∈ D.1}` under `Subtype.val`; use 2.  Left to right: an
   equivalence `V ≃ Fin n` (`Finite.equivFin`), 2 with `g := e.symm`, whose
   image of `univ` is `univ`.

4. **From a cover to a countermodel** (`canon_refuted_of_cover`).  Given
   `f`, `IsPEM f`, `POnto f`, `Cofinal f`, `ZCDC f D` on `World V`, `V`
   finite and nonempty, take the valuation
   `v s := {S | ∀ a, atomName "u" (setIdx a) = s → ∀ E : World V, E.1 ⊆ S →
   ∀ q, f E = some q → q ∈ a}` (persistent).  With `A(D) := coneImg f D`:
   `force D (pa a) ↔ A(D) ⊆ a`.  Facts: `A(E) ⊆ A(D)` for `E ⊆ D`; `A(D)` is
   an upset (`pe2`), nonempty (`Cofinal`); `f D = some p → A(D) = Ici p`
   (`pe1`, `pe2`); `A(root) = univ` (`POnto`).  Each clause of `Δ` holds at
   every world:
   * `¬p_∅`: `A(E)` is nonempty;  `p_P`: trivial;  `∩`: trivial.
   * `⇒` (`a, b` upsets): from left to right, `A(E) ⊆ A(D) ⊆ himp a b` and
     `A(E) ⊆ a` give `A(E) ⊆ b` (take `q' := q`).  From right to left, for
     `q ∈ A(D)`, `q ≤ q'`, `q' ∈ a`: `q' ∈ A(D)` (upset), so `q' = f E` for
     some `E ⊆ D`; `A(E) = Ici q' ⊆ a`; so `E` forces `p_a`, hence `p_b`,
     so `q' ∈ b`.
   * `∪` (`D a b`, so `a`, `b` upsets): from right to left, suppose
     `A(D) ⊆ a ∪ b`, `A(D) ⊄ a`, `A(D) ⊄ b`.  If `f D = some p`, then
     `A(D) = Ici p` and `p ∈ a` or `p ∈ b` gives a contradiction.  If not,
     `minSet A(D)` is an antichain inside `a ∪ b`; below a point of
     `A(D) ∖ a` there is a minimal point of `A(D)` (`P` is finite), which is
     not in `a` (upset), so it is in `b ∖ a`; likewise one in `a ∖ b`.  So
     `DUV a b (minSet A(D))`, against `ZCDC`.
   At the root `A = univ ∋ r`, so `p_{P∖{r}}` fails there while `Δ` holds.

5. **From a countermodel to a cover** (`cover_of_refuted`).  Suppose at the
   root of `medvedevModel V v hv` (`V` finite, nonempty) `Δ(P, D)` holds and
   `p_{P∖{r}}` fails.  Then `Δ` holds at every world (`force_hered`).  Put
   `A(D) := {q | ∀ a, IsUpperSet a → force D (pa a) → q ∈ a}`.
   * `force D (pa a) ↔ A(D) ⊆ a` for upsets `a`.  Right to left needs
     `force D (pa A(D))`: `A(D)` is the intersection of the upsets forced at
     `D`, a finite list (`(upsets P).filter`); fold the `∩` clause over it,
     starting from `p_P`; the result equals `A(D)` as a set, and equal sets
     give the same atom.  Then `A(D) ⊆ a` gives `A(D) ∩ a = A(D)`, and the
     `∩` clause gives `force D (pa a)`.  (So `p_a` is monotone in `a` too.)
   * `A(D)` is an upset; antitone in `D`; nonempty (`¬p_∅`).
   * **Back property**: `q ∈ A(D) → ∃ E ⊆ D, A(E) = Ici q`.  Put
     `a := Ici q`, `b := Ioi q` (upsets).  `q ∉ himp a b`, so `A(D) ⊄ himp a b`,
     so `D` does not force `p_{a⇒b}`, so (clause `⇒`) it does not force
     `p_a ↠ p_b`: some `E ⊆ D` forces `p_a` and not `p_b`, so
     `A(E) ⊆ Ici q` and `A(E) ⊄ Ioi q`, so `q ∈ A(E)`, so `A(E) = Ici q`.
   * Define `f D := if h : ∃ q, A(D) = Ici q then some (choose h) else none`.
     Then `coneImg f D = A(D)` (⊆ by antitonicity, ⊇ by the back property),
     and `IsPEM f` follows: `pe3` is the definition, `pe1` from
     `q ∈ A(E) ⊆ A(D) = Ici p`, `pe2` from the back property.  `Cofinal`
     from nonemptiness and the back property.
   * `A(root) = univ`: otherwise `r ∉ A(root)` (an upset containing the least
     element is everything), so `A(root) ⊆ P∖{r}`, which is an upset, so
     the root forces `p_{P∖{r}}`.  Then `POnto` by the back property.
   * `ZCDC` (at every world, in the domain or not): if
     `DUV a b (minSet A(D))` with `D a b`, then `A(D) ⊆ a ∪ b` (every point
     of `A(D)` is above a minimal one), so `D` forces `p_{a∪b}` (that set
     is an upset), hence `p_a ∨ p_b` (clause `∪`), so `A(D) ⊆ a` or
     `A(D) ⊆ b`; but `minSet A(D) ⊆ A(D)` meets `b ∖ a` and `a ∖ b`.

6. **U1.**  Left to right: by 3 some root of some `medvedevModel V v hv`
   does not force `canon P r D`, so some world `E` forces `Δ` and not
   `p_{P∖{r}}`; by 2 with `g := Subtype.val : {x // x ∈ E.1} → V`, the same
   holds at the root of the frame on `E`'s points; 5 gives a cover.  Right
   to left: 4 gives a root that does not force `canon P r D`; 3.

Every step is standard; the one point to watch is that `D` may relate sets
that are not upsets only through the hypothesis, which 4 and 5 use in the
`∪` clause.  If a statement looks false to you, do not change it: report
the countercase.
