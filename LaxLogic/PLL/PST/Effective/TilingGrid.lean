import LaxLogic.PLL.PST.Effective.Tiling

/-!
# PST, stage 5, task 12: the tiling side (T5, T7)

Proves, for the statements of `Effective/Tiling.lean`:

* **T5** `surjRange : SurjRange` (Almeida and Knudstorp's Lemma 6.1):

      Tiles W  ↔  ∃ s ∈ worlds |W|, SurjTiles (subTiles W s).

  Left to right: the mask of the indices `i < |W|` whose tile the tiling uses,
  which by periodicity is the decidable `∃ a < m, ∃ b < l, τ a b = W[i]`;
  right to left: `subTiles W s ⊆ W` (`subTiles_sub`) and `tiles_mono`.
* **T7** `perSigma1 : PERSigma1`: `Tiles W ↔ ∃ m l g, checkGrid W m l g = true`.
  From a tiling, its `m × l` rectangle; from a rectangle, the tiling
  `τ a b = g[a % m][b % l]`.

Helper lemmas for later use: `subTiles_sub`, `subTiles_nodup`, `tiles_mono`,
`mem_subTiles`, `testBit_maskOf`, `maskOf_lt`, `per_mod`.

Everything within `[propext, Quot.sound]`: no choice.
-/

namespace PLLND.PST.Eff.Tiling
open PLLND.Circuits PLLND.PST.Undec PLLND.PST.Eff

/-! ## Masks and sub-lists -/

/-- The bits of a mask built from a list of positions. -/
private theorem testBit_foldl' (l : List Nat) (m0 j : Nat) :
    (l.foldl (fun m i => m ||| (1 <<< i)) m0).testBit j = true ↔
      m0.testBit j = true ∨ j ∈ l := by
  induction l generalizing m0 with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_iff, List.mem_cons, @eq_comm _ i j]
    exact or_assoc

/-- The bits of `maskOf n f`: the points `i < n` with `f i`. -/
theorem testBit_maskOf (n : Nat) (f : Nat → Bool) (i : Nat) :
    (maskOf n f).testBit i = true ↔ i < n ∧ f i = true := by
  unfold maskOf
  rw [testBit_foldl', Nat.zero_testBit, List.mem_filter, List.mem_range]
  simp

/-- `maskOf n f` is a mask below `2 ^ n`. -/
theorem maskOf_lt (n : Nat) (f : Nat → Bool) : maskOf n f < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (maskOf n f).testBit i with
  | false => rfl
  | true => exact absurd ((testBit_maskOf n f i).1 h).1 (by omega)

/-- Membership in `subTiles W s`. -/
theorem mem_subTiles {W : List Tile} {s : Nat} {t : Tile} :
    t ∈ subTiles W s ↔ ∃ i, i < W.length ∧ mem s i = true ∧ W[i]? = some t := by
  unfold subTiles
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.mem_range] at hi
    cases hm : mem s i with
    | false => rw [hm] at h; simp at h
    | true => rw [hm] at h; exact ⟨i, hi, hm, h⟩
  · rintro ⟨i, hi, hm, h⟩
    exact ⟨i, List.mem_range.2 hi, by rw [hm]; exact h⟩

/-- `subTiles W s ⊆ W`. -/
theorem subTiles_sub {W : List Tile} {s : Nat} {t : Tile} (h : t ∈ subTiles W s) : t ∈ W := by
  obtain ⟨i, _, _, h⟩ := mem_subTiles.1 h
  exact List.mem_of_getElem? h

private theorem ite_some {c : Bool} {x : Option Tile} {b : Tile}
    (h : (if c = true then x else none) = some b) : x = some b := by
  cases c
  · exact absurd h (by simp)
  · exact h

/-- `List.range n` is increasing (core's `List.pairwise_lt_range` carries choice). -/
private theorem pairwise_lt_range₀ : ∀ n, List.Pairwise (· < ·) (List.range n)
  | 0 => by rw [List.range_zero]; exact List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_lt_range₀ n, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

/-- A sub-list of a list without repetitions has none. -/
theorem subTiles_nodup {W : List Tile} {s : Nat} (h : W.Nodup) : (subTiles W s).Nodup := by
  unfold subTiles List.Nodup
  refine List.Pairwise.filterMap _ ?_ (pairwise_lt_range₀ W.length)
  intro i j hij b hb b' hb' hbb
  have hi := ite_some hb
  have hj := ite_some hb'
  have hlt : i < W.length := (List.getElem?_eq_some_iff.1 hi).1
  have := (List.getElem?_inj hlt h).1 (hi.trans (hbb ▸ hj.symm))
  omega

/-! ## Tilings -/

private theorem getD_of_lt {W : List Tile} {i : Nat} (hi : i < W.length) (d : Tile) :
    W.getD i d = W[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Tilings are monotone in the tile set. -/
theorem tiles_mono {V W : List Tile} (hVW : ∀ t ∈ V, t ∈ W) (h : Tiles V) : Tiles W := by
  obtain ⟨m, l, τ, hm, hl, hV, h1, h2, h3, h4⟩ := h
  exact ⟨m, l, τ, hm, hl, fun a b => hVW _ (hV a b), h1, h2, h3, h4⟩

private theorem per_mul {α : Type} (f : Nat → α) (m : Nat) (h : ∀ a, f (a + m) = f a)
    (x k : Nat) : f (x + m * k) = f x := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

/-- A map periodic with period `m` is determined by its values below `m`. -/
theorem per_mod {α : Type} (f : Nat → α) (m : Nat) (h : ∀ a, f (a + m) = f a) (a : Nat) :
    f (a % m) = f a := by
  have := per_mul f m h (a % m) (a / m)
  rw [Nat.mod_add_div] at this
  exact this.symm

/-! ## T5: their Lemma 6.1 -/

/-- The indices of the tiles that a tiling with periods `m`, `l` uses. -/
private def usedIdx (W : List Tile) (m l : Nat) (τ : Nat → Nat → Tile) (i : Nat) : Bool :=
  (List.range m).any fun a => (List.range l).any fun b => τ a b == W.getD i Tile.dflt

private theorem tile_index {W : List Tile} {m l : Nat} {τ : Nat → Nat → Tile}
    (hτ : IsTorusTiling W m l τ) (a b : Nat) :
    ∃ i, i < W.length ∧ usedIdx W m l τ i = true ∧ W[i]? = some (τ a b) := by
  obtain ⟨hm, hl, hW, h1, h2, -, -⟩ := hτ
  have ea : τ (a % m) (b % l) = τ a b := by
    rw [per_mod (fun b => τ (a % m) b) l (fun b => h2 _ b) b]
    exact per_mod (fun a => τ a b) m (fun a => h1 a b) a
  obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.1 (hW (a % m) (b % l))
  refine ⟨i, hi, ?_, ?_⟩
  · unfold usedIdx
    rw [List.any_eq_true]
    refine ⟨a % m, List.mem_range.2 (Nat.mod_lt _ hm), ?_⟩
    rw [List.any_eq_true]
    refine ⟨b % l, List.mem_range.2 (Nat.mod_lt _ hl), ?_⟩
    rw [beq_iff_eq, getD_of_lt hi, hti]
  · rw [List.getElem?_eq_getElem hi, hti, ea]

theorem surjRange : SurjRange := by
  intro W
  constructor
  · rintro ⟨m, l, τ, hτ⟩
    refine ⟨maskOf W.length (usedIdx W m l τ), ?_, m, l, τ, ?_, ?_⟩
    · unfold worlds
      rw [List.mem_filter, List.mem_range]
      refine ⟨maskOf_lt _ _, ?_⟩
      obtain ⟨i, hi, hu, -⟩ := tile_index hτ 0 0
      have hb : (maskOf W.length (usedIdx W m l τ)).testBit i = true :=
        (testBit_maskOf _ _ _).2 ⟨hi, hu⟩
      rw [bne_iff_ne]
      intro h0
      rw [h0, Nat.zero_testBit] at hb
      exact Bool.false_ne_true hb
    · obtain ⟨hm, hl, hW, h1, h2, h3, h4⟩ := hτ
      refine ⟨hm, hl, ?_, h1, h2, h3, h4⟩
      intro a b
      obtain ⟨i, hi, hu, he⟩ := tile_index ⟨hm, hl, hW, h1, h2, h3, h4⟩ a b
      exact mem_subTiles.2 ⟨i, hi, (testBit_maskOf _ _ _).2 ⟨hi, hu⟩, he⟩
    · intro t ht
      obtain ⟨i, hi, hs, he⟩ := mem_subTiles.1 ht
      have hu := ((testBit_maskOf _ _ _).1 hs).2
      unfold usedIdx at hu
      rw [List.any_eq_true] at hu
      obtain ⟨a, -, hu⟩ := hu
      rw [List.any_eq_true] at hu
      obtain ⟨b, -, hu⟩ := hu
      rw [beq_iff_eq, getD_of_lt hi] at hu
      refine ⟨a, b, hu.trans ?_⟩
      rw [List.getElem?_eq_getElem hi] at he
      exact Option.some.inj he
  · rintro ⟨s, -, m, l, τ, hτ, -⟩
    exact tiles_mono (fun _ => subTiles_sub) ⟨m, l, τ, hτ⟩

/-! ## T7: `PER` is `Σ⁰₁` -/

/-- The `m × l` rectangle of a map. -/
private def rect (m l : Nat) (τ : Nat → Nat → Tile) : List (List Tile) :=
  (List.range m).map fun a => (List.range l).map fun b => τ a b

private theorem rect_get {m l : Nat} {τ : Nat → Nat → Tile} {a b : Nat} (ha : a < m)
    (hb : b < l) : ((rect m l τ).getD a []).getD b Tile.dflt = τ a b := by
  unfold rect
  simp [List.getD_eq_getElem?_getD, ha, hb]

private theorem grid_of_tiles {W : List Tile} {m l : Nat} {τ : Nat → Nat → Tile}
    (hτ : IsTorusTiling W m l τ) : checkGrid W m l (rect m l τ) = true := by
  obtain ⟨hm, hl, hW, h1, h2, h3, h4⟩ := hτ
  unfold checkGrid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨hm, hl⟩, (by simp [rect])⟩, ?_⟩, ?_⟩
  · intro x hx
    simp only [rect, List.mem_map, List.mem_range] at hx
    obtain ⟨a, -, rfl⟩ := hx
    simp
  · intro a ha b hb
    have ha1 : (a + 1) % m < m := Nat.mod_lt _ hm
    have hb1 : (b + 1) % l < l := Nat.mod_lt _ hl
    rw [rect_get ha hb, rect_get ha1 hb, rect_get ha hb1,
      per_mod (fun a => τ a b) m (fun a => h1 a b) (a + 1),
      per_mod (fun b => τ a b) l (fun b => h2 a b) (b + 1)]
    refine ⟨⟨?_, h3 a b⟩, h4 a b⟩
    exact List.contains_iff_mem.2 (hW a b)

/-- The tiling read off a rectangle. -/
private def ofRect (m l : Nat) (g : List (List Tile)) (a b : Nat) : Tile :=
  (g.getD (a % m) []).getD (b % l) Tile.dflt

private theorem tiles_of_grid {W : List Tile} {m l : Nat} {g : List (List Tile)}
    (hg : checkGrid W m l g = true) : IsTorusTiling W m l (ofRect m l g) := by
  unfold checkGrid at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hg
  obtain ⟨⟨⟨⟨hm, hl⟩, -⟩, -⟩, hc⟩ := hg
  have hc' := fun a b => hc (a % m) (Nat.mod_lt _ hm) (b % l) (Nat.mod_lt _ hl)
  refine ⟨hm, hl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact List.contains_iff_mem.1 (hc' a b).1.1
  · intro a b
    unfold ofRect
    rw [Nat.add_mod_right]
  · intro a b
    unfold ofRect
    rw [Nat.add_mod_right]
  · intro a b
    have := (hc' a b).1.2
    rw [Nat.mod_add_mod] at this
    exact this
  · intro a b
    have := (hc' a b).2
    rw [Nat.mod_add_mod] at this
    exact this

theorem perSigma1 : PERSigma1 := by
  intro W
  constructor
  · rintro ⟨m, l, τ, hτ⟩
    exact ⟨m, l, rect m l τ, grid_of_tiles hτ⟩
  · rintro ⟨m, l, g, hg⟩
    exact ⟨m, l, ofRect m l g, tiles_of_grid hg⟩

end PLLND.PST.Eff.Tiling

example : PLLND.PST.Eff.Tiling.SurjRange := PLLND.PST.Eff.Tiling.surjRange
example : PLLND.PST.Eff.Tiling.PERSigma1 := PLLND.PST.Eff.Tiling.perSigma1

#print axioms PLLND.PST.Eff.Tiling.surjRange
#print axioms PLLND.PST.Eff.Tiling.perSigma1
#print axioms PLLND.PST.Eff.Tiling.subTiles_sub
#print axioms PLLND.PST.Eff.Tiling.subTiles_nodup
#print axioms PLLND.PST.Eff.Tiling.tiles_mono

#axioms_within PLLND.PST.Eff.Tiling.surjRange [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.perSigma1 [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.subTiles_sub [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.subTiles_nodup [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.tiles_mono [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.mem_subTiles [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.testBit_maskOf [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.maskOf_lt [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.per_mod [propext, Quot.sound]
