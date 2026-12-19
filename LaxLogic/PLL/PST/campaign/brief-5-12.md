# Brief 5-12: the tiling reduction as a program (T1 to T5, T7; Prop85 and Prop94 locally)

Written 2026-12-19 15:31 GMT by the operator of the PST campaign, for three
agents working side by side.  Read this brief, then the statements file, then
nothing else you do not need.

## Where

- Worktree: `/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`
  (branch `claude/amazing-margulis-3a8d0e`).  Work there.  **Do not commit, do
  not push, do not edit any file but your own** (below).
- The statements: `LaxLogic/PLL/PST/Effective/Tiling.lean`, namespace
  `PLLND.PST.Eff.Tiling`, committed before any proof.  **Do not edit it.**  If a
  statement is false or cannot be used, stop and report it with the
  countermodel or the reason; do not change it.
- What it builds on: `Effective/Statements.lean` (the masks, `FinPO`, `canonE`,
  `worlds`), `Effective/Canon.lean` (`PLLND.PST.Eff.Canon.canonECriterion :
  CanonECriterion`, M1, and mask lemmas: `testBit_foldl`, `mem_maskSet`,
  `isUp_iff`, …), `Undecidability/Statements.lean` (`Cover`, `conjAll`) and
  `Undecidability/Criterion.lean` (`force_conjAll`).

## The objects, in one paragraph

A tile is four colours (west, east, south, north); a tile set is a `List Tile`.
`P_W = PW W` is a Boolean table on `19 + 4 |W|` points (`0` the root; `1–4` the
roles `H₀ H₁ V₀ V₁`; `X+4` = `d_X`, `X+8` = `g_X`; `13–15` = `R₀₀ R₀₁ R₁₀`;
`16–18` = `S₀₀ S₀₁ S₁₀`; `19 + 4t + 2i + j` = `T_{ij,t}`), its order `leW`.
`D_W = DW W` is a Boolean relation on masks: the pairs `(maskOf n U, maskOf n V)`
for the cuts `(U, V)` of `cuts W`, each cut a pair of Boolean predicates on
points.  `rhoW W = canonE (PW W) 0 (DW W)`; `Phi W` is the conjunction of
`rhoW (subTiles W s)` over the nonempty masks `s` below `2 ^ |W|`.  `Tiles W`
(a torus tiling, periodic on ℕ × ℕ), `SurjTiles W` (one that uses every tile),
`checkGrid` (an `m × l` rectangle, checked).  The source of record is Almeida and
Knudstorp's notes (8 September 2026), §6 and §7; you do not need to read them.

## The three tasks

### Agent A: the formula side, `LaxLogic/PLL/PST/Effective/TilingFormula.lean`

Namespace `PLLND.PST.Eff.Tiling`.  Prove:

| | theorem | statement | axioms within |
|---|---|---|---|
| T1 | `pwRooted : PWRooted` | `P_W` is a partial order with least element `0` | [propext, Quot.sound] |
| T2 | `dwUpsets : DWUpsets` | `D_W` relates upsets only (their Lemma 7.1) | [propext, Quot.sound] |
| T3 | `rhoCriterion : RhoCriterion` | `¬ KripkeValid (rhoW W) ↔ CoverW W h` | [propext, Classical.choice, Quot.sound] |
| T4 | `phiCriterion : PhiCriterion` | `Φ(W) ∉ ML ↔ ∃ s ∈ worlds |W|, ρ_{W_s} ∉ ML` | [propext, Classical.choice, Quot.sound] |

Hints.  T1: unfold `leW`, split on the ranges, `omega`; for every `W` at once (no
`decide` over a fixed `W`).  T2: a lemma `mem (maskOf n f) i = (decide (i < n) &&
f i)` (from `testBit_foldl`), `maskOf n f < 2 ^ n`, and `isUp (maskOf n f) = true`
from `∀ i j < n, f i → leW i j → f j`; then one case per kind of cut (the six
pair-filling cuts, the four serial cuts, `compatH`, `compatV`).  The notes'
argument: every removed point is the root, a point covering the root, or (in
a compatibility cut) `d_X` with `g_X`, and no kept point lies below a removed
one; the points added back (`g_Y`, `N`, `R_i`, `S_j`, `T_{ij,t}`) have every
point above them kept.  T3: `canonECriterion`
with `r = 0`, T1 and T2.  T4: `force_conjAll`, and the membership of `worlds`.

### Agent B: the tiling side, `LaxLogic/PLL/PST/Effective/TilingGrid.lean`

Namespace `PLLND.PST.Eff.Tiling`.  Prove:

| | theorem | statement | axioms within |
|---|---|---|---|
| T5 | `surjRange : SurjRange` | their Lemma 6.1: `Tiles W ↔ ∃ s ∈ worlds |W|, SurjTiles (subTiles W s)` | [propext, Quot.sound] |
| T7 | `perSigma1 : PERSigma1` | `Tiles W ↔ ∃ m l g, checkGrid W m l g = true` | [propext, Quot.sound] |

Hints.  T5, left to right: the mask of the indices `i < |W|` whose tile is used,
which by periodicity is the decidable `∃ a < m, ∃ b < l, τ a b = W[i]` (no
`Classical`); right to left: `subTiles W s ⊆ W`.  Also prove, for agent A's and
the operator's use, `subTiles_sub : t ∈ subTiles W s → t ∈ W` and
`subTiles_nodup : W.Nodup → (subTiles W s).Nodup`, and
`tiles_mono : (∀ t ∈ V, t ∈ W) → Tiles V → Tiles W`.  T7: from a tiling, the
rectangle `(List.range m).map fun a => (List.range l).map fun b => τ a b`; from a
rectangle, `τ a b = (g.getD (a % m) []).getD (b % l) Tile.dflt`.

### Agent C: their Propositions 8.5 and 9.4 for our objects, LOCAL ONLY: `_out/akbridge/TilingBridge.lean`

Almeida and Knudstorp's Lean has no licence: it is built under
`_out/akport/` (do not edit anything there), and nothing that imports it is
tracked.  Your file stays under `_out/` (git-ignored).  Read
`_out/akbridge/Bridge.lean` first: it is the earlier join (their `EPD` is our
`Cover`, condition by condition).  Prove, in namespace `PLLND.PST.AKBridge.Tiling`:

    theorem prop85 : PLLND.PST.Eff.Tiling.Prop85
    theorem prop94 : PLLND.PST.Eff.Tiling.Prop94

from their `MU.epd_to_tiling` (Proposition 8.5) and `MU.prop_9_4`
(Proposition 9.4), with their `T` the index type `{i : Nat // i < W.length}`
(not `Fin`: it leaks choice) and colours read from `W`.  The work is a
dictionary: an order isomorphism between their `MU.Pt T` and our
`(PW W).Pt`; `Cover` transported along an order isomorphism (a general lemma);
their `MU.DW` against our `(PW W).decodeD (DW W)`, cut by cut; their
`MU.TorusTiling` against our `IsTorusTiling`.  For 9.4 the tile set has no
repetitions (`W.Nodup`), so an index tiling is the value tiling.  Report
`#print axioms` of both (choice is expected and allowed).  Compile with:

    lake env sh -c 'LEAN_PATH="$LEAN_PATH:_out/akport/.lake/build/lib/lean" gtimeout 900 lean -M 8000 _out/akbridge/TilingBridge.lean'

## For all three

- **Statements are fixed.**  A theorem's type must be exactly the named
  statement: end your file with `example : PWRooted := pwRooted` (and so on).
- **Axioms.**  End each file with `#axioms_within <name> [...]` lines at the
  bounds above (agents A and B; the command is `#axioms_within`, from
  `ProofTools.Audit`, already imported through the statements).  No `sorry`, no
  `native_decide`, no `axiom`, no `implemented_by`.  No `Classical` where the bound
  excludes choice; check with `#print axioms` as you go.
- **The instance trap.**  `(PW W).Pt` is a subtype of ℕ: a bare `≤` or
  `IsUpperSet` on it resolves to Mathlib's order of ℕ, not to `(PW W).po h`, even
  under `letI`.  Name the instance with `@` where it matters.
- **Avoid `Fin`** (Mathlib's `Fin` drags in choice); use `{i : Nat // i < k}`.
- **Building.**  Check your file with
  `gtimeout 900 lake env lean -M 8000 <your file>` (agents A and B) or the
  command above (agent C).  Nothing imports your file yet, so no `lake build`
  is needed; do not build other targets.  Before each run look at the machine
  (`memory_pressure | tail -1`; `pgrep -x lean | wc -l`): if free memory is under
  30 % or more than ten `lean` processes run, wait a minute.  One command per
  Bash call: no `&&` chains, no `;` lists.
- **Report** in under 300 words: what is proved, the axioms of each theorem as
  `#print axioms` prints them, the lemmas a later reader would want, and anything
  in the statements that looked wrong.
