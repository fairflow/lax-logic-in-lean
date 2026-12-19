import LaxLogic.PLL.PST.Effective.Statements

/-!
# PST, stage 5, task 12: the tiling reduction as a program (statements)

Almeida and Knudstorp reduce the doubly periodic domino problem `PER` to the
complement of Medvedev's logic ML.  Their Lean (unlicensed, joined to ours only
locally) has no formulas and no programs: a tile set `W` gives a poset `P_W` and a
relation `D_W` as propositions.  Here the reduction is a program, from a list of
Wang tiles to a formula:

    W  ↦  Φ(W) = ⋀_{∅ ≠ W' ⊆ W} ρ_{W'},     ρ_{W'} = canonE (P_{W'}) 0 (D_{W'}),

with `P_W` a Boolean table on `19 + 4 |W|` points and `D_W` a list of pairs of
masks.  The source of record is their notes (`notes_on_undecidability_medvedev_logic`,
8 September 2026, in their documentation archive): §6 tilings and Lemma 6.1, §7
the poset and its cuts, Lemma 7.1, Propositions 8.5 and 9.4, Theorem 10.1.  The
construction of their arXiv preprint (v1, §3) differs: tile points only for
`t ∈ W_{ij}`.

The statements, with the axioms each is to be proved within:

* T1 `PWRooted`: `P_W` is a partial order with least element `0`.  [propext, Quot.sound]
* T2 `DWUpsets` (Lemma 7.1): `D_W` relates upsets only.  [propext, Quot.sound]
* T3 `RhoCriterion`: `ρ_W ∉ ML ↔ E(P_W, D_W)`.  [propext, Classical.choice, Quot.sound]
* T4 `PhiCriterion`: `Φ(W) ∉ ML ↔ ∃ ∅ ≠ W' ⊆ W, ρ_{W'} ∉ ML`.  [propext, Classical.choice, Quot.sound]
* T5 `SurjRange` (Lemma 6.1).  [propext, Quot.sound]
* T6 `Reduction` (Theorem 10.1, the program form): given their Propositions 8.5
  and 9.4 for our objects (`Prop85`, `Prop94`, typed obligations, not proved
  here), `W ∈ PER ↔ Φ(W) ∉ ML` for a tile set `W` (a list without repetitions).
  [propext, Classical.choice, Quot.sound]
* T7 `PERSigma1`: `PER` is `Σ⁰₁` with a decidable matrix.  [propext, Quot.sound]

`Prop85` and `Prop94` are discharged from Almeida and Knudstorp's Lean only in
the local join (not tracked: their code has no licence).  The undecidability of
`PER` (Gurevich and Koryakov 1972) is not mechanised; with it, T6 and M5 give
that ML is `Π⁰₁`-complete, on paper.

`Φ(W)` is a program, not a feasible one: for one tile `P_W` has 23 points and
86 630 upsets, and `ρ_W` has about `1.5 · 10¹⁰` conjuncts.
-/

namespace PLLND.PST.Eff.Tiling
open PLLND.Circuits PLLND.PST.Undec PLLND.PST.Eff

/-- A Wang tile, by its four colours: west, east, south, north. -/
structure Tile where
  w : Nat
  e : Nat
  s : Nat
  n : Nat
deriving DecidableEq, Repr

/-- A tile for out-of-range look-ups. -/
def Tile.dflt : Tile := ⟨0, 0, 0, 0⟩

/-! ## Tilings (notes, §6) -/

/-- `τ` is a torus tiling by the tiles of `W`, with periods `m` and `l`: a map
`ℤ_m × ℤ_l → W`, as an `m`-, `l`-periodic map on `ℕ × ℕ`, whose neighbours match. -/
def IsTorusTiling (W : List Tile) (m l : Nat) (τ : Nat → Nat → Tile) : Prop :=
  0 < m ∧ 0 < l ∧ (∀ a b, τ a b ∈ W) ∧
    (∀ a b, τ (a + m) b = τ a b) ∧ (∀ a b, τ a (b + l) = τ a b) ∧
    (∀ a b, (τ a b).e = (τ (a + 1) b).w) ∧ (∀ a b, (τ a b).n = (τ a (b + 1)).s)

/-- `W ∈ PER`: the tiles of `W` tile some torus. -/
def Tiles (W : List Tile) : Prop := ∃ m l τ, IsTorusTiling W m l τ

/-- A torus tiling that uses every tile of `W`. -/
def SurjTiles (W : List Tile) : Prop :=
  ∃ m l τ, IsTorusTiling W m l τ ∧ ∀ t ∈ W, ∃ a b, τ a b = t

/-- The rectangle `g` (`g[a][b]` the tile at `(a, b)`, `a < m`, `b < l`) is a torus
tiling by `W`, checked. -/
def checkGrid (W : List Tile) (m l : Nat) (g : List (List Tile)) : Bool :=
  0 < m && 0 < l && g.length == m && g.all (·.length == l) &&
    (List.range m).all fun a => (List.range l).all fun b =>
      let t := (g.getD a []).getD b Tile.dflt
      W.contains t &&
        t.e == ((g.getD ((a + 1) % m) []).getD b Tile.dflt).w &&
        t.n == ((g.getD a []).getD ((b + 1) % l) Tile.dflt).s

/-- The sub-list of `W` picked out by the mask `s`. -/
def subTiles (W : List Tile) (s : Nat) : List Tile :=
  (List.range W.length).filterMap fun i => if mem s i then W[i]? else none

/-! ## The poset `P_W` (notes, §7.1)

On the points `0, …, 18 + 4 |W|`: `0` is the root `r`; `1, 2, 3, 4` are the roles
`H₀, H₁, V₀, V₁`; for a role `X`, `X + 4` is `d_X` and `X + 8` is `g_X`;
`13, 14, 15` are `R₀₀, R₀₁, R₁₀`; `16, 17, 18` are `S₀₀, S₀₁, S₁₀`; and
`19 + 4t + 2i + j` is the tile point `T_{ij,t}` of the `t`-th tile of `W`. -/

/-- The role `H_i`. -/
def roleH (i : Bool) : Nat := cond i 2 1

/-- The role `V_j`. -/
def roleV (j : Bool) : Nat := cond j 4 3

/-- `R_i` of §7.4: `R₀ = R₀₁`, `R₁ = R₁₀`. -/
def relR (i : Bool) : Nat := cond i 15 14

/-- `S_j` of §7.4: `S₀ = S₀₁`, `S₁ = S₁₀`. -/
def relS (j : Bool) : Nat := cond j 18 17

/-- The tile point `T_{ij,t}`. -/
def tilePt (i j : Bool) (t : Nat) : Nat := 19 + 4 * t + cond i 2 0 + cond j 1 0

/-- The order of `P_W`: the root below every point; `g_X < d_X < X`; each relation
point and each tile point below exactly its two roles; nothing else. -/
def leW (p q : Nat) : Bool :=
  p == q || p == 0 ||
    (5 ≤ p && p ≤ 8 && q == p - 4) ||
    (9 ≤ p && p ≤ 12 && (q == p - 4 || q == p - 8)) ||
    (13 ≤ p && p ≤ 15 && (q == 1 || q == 2)) ||
    (16 ≤ p && p ≤ 18 && (q == 3 || q == 4)) ||
    (19 ≤ p && (q == 1 + (p - 19) / 2 % 2 || q == 3 + (p - 19) % 2))

/-- `P_W`. -/
def PW (W : List Tile) : FinPO := ⟨19 + 4 * W.length, leW⟩

/-! ## The cuts `D_W` (notes, §7.2 to §7.4), as Boolean predicates on points -/

/-- The mask of the points `p < n` with `f p`. -/
def maskOf (n : Nat) (f : Nat → Bool) : Nat :=
  ((List.range n).filter f).foldl (fun m i => m ||| (1 <<< i)) 0

/-- `p` is a tile point `T_{ij,t'}` of `P_W` whose tile `t'` satisfies `c`. -/
def isTileWith (W : List Tile) (i j : Bool) (c : Tile → Bool) (p : Nat) : Bool :=
  19 ≤ p && p < 19 + 4 * W.length &&
    ((p - 19) / 2 % 2 == 1) == i && ((p - 19) % 2 == 1) == j &&
    c (W.getD ((p - 19) / 4) Tile.dflt)

/-- `G^H_{ij,t} = {T_{1-i,j,t'} : e(t) = w(t')}`. -/
def gH (W : List Tile) (i j : Bool) (t : Nat) : Nat → Bool :=
  isTileWith W (!i) j fun t' => (W.getD t Tile.dflt).e == t'.w

/-- `G^V_{ij,t} = {T_{i,1-j,t'} : n(t) = s(t')}`. -/
def gV (W : List Tile) (i j : Bool) (t : Nat) : Nat → Bool :=
  isTileWith W i (!j) fun t' => (W.getD t Tile.dflt).n == t'.s

/-- A serial cut (§7.3) with target guard `gY`, output `Q` and nonoutputs `{N₁, N₂}`:
`I = P° ∖ ({g_Y, Q} ∪ N)`, `U = I ∪ {g_Y}`, `V = I ∪ N`. -/
def serialCut (gY Q N₁ N₂ : Nat) : (Nat → Bool) × (Nat → Bool) :=
  let I := fun p => p != 0 && p != gY && p != Q && p != N₁ && p != N₂
  (fun p => I p || p == gY, fun p => I p || p == N₁ || p == N₂)

/-- The horizontal compatibility cut for `(i, j, t)` (§7.4). -/
def compatH (W : List Tile) (i j : Bool) (t : Nat) : (Nat → Bool) × (Nat → Bool) :=
  let I := fun p => p != 0 && p != relR i && p != tilePt i j t && p != roleH i + 4 &&
    p != roleH i + 8 && !gH W i j t p
  (fun p => I p || p == relR i, fun p => I p || p == tilePt i j t)

/-- The vertical compatibility cut for `(i, j, t)` (§7.4). -/
def compatV (W : List Tile) (i j : Bool) (t : Nat) : (Nat → Bool) × (Nat → Bool) :=
  let I := fun p => p != 0 && p != relS j && p != tilePt i j t && p != roleV j + 4 &&
    p != roleV j + 8 && !gV W i j t p
  (fun p => I p || p == relS j, fun p => I p || p == tilePt i j t)

/-- All the cuts of `D_W`, as pairs of predicates: the six pair-filling cuts (§7.2),
the four serial cuts (§7.3) and the compatibility cuts (§7.4). -/
def cuts (W : List Tile) : List ((Nat → Bool) × (Nat → Bool)) :=
  ([(1, 2), (3, 4), (1, 3), (1, 4), (2, 3), (2, 4)].map fun (x, y) =>
      ((· == x), (· == y))) ++
    [serialCut 10 14 13 15, serialCut 9 15 13 14, serialCut 12 17 16 18, serialCut 11 18 16 17] ++
    ([false, true].flatMap fun i => [false, true].flatMap fun j =>
      (List.range W.length).flatMap fun t => [compatH W i j t, compatV W i j t])

/-- `D_W`, as pairs of masks. -/
def dPairs (W : List Tile) : List (Nat × Nat) :=
  (cuts W).map fun c => (maskOf (PW W).n c.1, maskOf (PW W).n c.2)

/-- `D_W`, as a Boolean relation on masks. -/
def DW (W : List Tile) (a b : Nat) : Bool := (dPairs W).any fun c => c.1 == a && c.2 == b

/-! ## The formulas -/

/-- `ρ_W`: the canonical formula of `(P_W, D_W)`, rooted at `0`. -/
def rhoW (W : List Tile) : PLLFormula := canonE (PW W) 0 (DW W)

/-- `Φ(W) = ⋀_{∅ ≠ W' ⊆ W} ρ_{W'}`, the sub-lists given by the nonempty masks. -/
def Phi (W : List Tile) : PLLFormula :=
  conjAll ((worlds W.length).map fun s => rhoW (subTiles W s))

/-- `E(P_W, D_W)` (a cover of `P_W` with the closed domain `D_W`), the order of `P_W`
from any proof that its table is one. -/
def CoverW (W : List Tile) (h : (PW W).IsPO) : Prop :=
  @Cover (PW W).Pt ((PW W).po h) ((PW W).decodeD (DW W))

/-! ## Almeida and Knudstorp's two propositions, for our objects

Typed obligations: stated here, not proved here.  The local join derives them from
their Lean. -/

/-- Their **Proposition 8.5** (soundness): `E(P_W, D_W)` gives a torus tiling. -/
def Prop85 : Prop := ∀ W (h : (PW W).IsPO), CoverW W h → Tiles W

/-- Their **Proposition 9.4** (completeness): a torus tiling that uses every tile of
the tile set `W` gives `E(P_W, D_W)`.  A tile set is a list without repetitions: with
a tile listed twice, `P_W` has a tile point for each copy, and a cover needs a tiling
that uses both. -/
def Prop94 : Prop := ∀ W (h : (PW W).IsPO), W.Nodup → SurjTiles W → CoverW W h

/-! ## The goals -/

/-- **T1**: `P_W` is a partial order with least element `0`. -/
def PWRooted : Prop :=
  ∀ W, (PW W).IsPO ∧ 0 < (PW W).n ∧ ∀ i < (PW W).n, (PW W).le 0 i = true

/-- **T2** (their Lemma 7.1): `D_W` relates upsets of `P_W` only. -/
def DWUpsets : Prop :=
  ∀ W a b, DW W a b = true →
    (PW W).isUp a = true ∧ (PW W).isUp b = true ∧ a < 2 ^ (PW W).n ∧ b < 2 ^ (PW W).n

/-- **T3**: `ρ_W ∉ ML ↔ E(P_W, D_W)`. -/
def RhoCriterion : Prop := ∀ W (h : (PW W).IsPO), ¬ KripkeValid (rhoW W) ↔ CoverW W h

/-- **T4**: `Φ(W) ∉ ML` iff some nonempty sub-list has `ρ_{W'} ∉ ML`. -/
def PhiCriterion : Prop :=
  ∀ W, ¬ KripkeValid (Phi W) ↔ ∃ s ∈ worlds W.length, ¬ KripkeValid (rhoW (subTiles W s))

/-- **T5** (their Lemma 6.1): `W` tiles a torus iff some nonempty sub-list tiles one
using every one of its tiles. -/
def SurjRange : Prop :=
  ∀ W, Tiles W ↔ ∃ s ∈ worlds W.length, SurjTiles (subTiles W s)

/-- **T6** (their Theorem 10.1, the program form): given their Propositions 8.5 and
9.4, for a tile set `W` (a list without repetitions), `W ∈ PER ↔ Φ(W) ∉ ML`.  For any
list, apply `Φ` to `W.eraseDups`. -/
def Reduction : Prop :=
  Prop85 → Prop94 → ∀ W : List Tile, W.Nodup → (Tiles W ↔ ¬ KripkeValid (Phi W))

/-- **T7**: `PER` is `Σ⁰₁` with a decidable matrix. -/
def PERSigma1 : Prop := ∀ W, Tiles W ↔ ∃ m l g, checkGrid W m l g = true

end PLLND.PST.Eff.Tiling

-- Definitions only, every one a program: within `propext` (from the bit
-- operations of core `Nat`).
#axioms_within_file [propext]
