import LaxLogic.PLL.PST.Effective.Tiling
import LaxLogic.PLL.PST.Effective.Canon
import LaxLogic.PLL.PST.Effective.TilingGrid

/-!
# PST, stage 5, task 12: the formula side of the tiling reduction (T1 to T4)

Proves, for the statements of `Effective/Tiling.lean`:

* T1 `pwRooted : PWRooted`: `P_W` is a partial order with least element `0`.
* T2 `dwUpsets : DWUpsets` (Almeida and Knudstorp's Lemma 7.1): `D_W` relates
  upsets only.
* T3 `rhoCriterion : RhoCriterion`: `ρ_W ∉ ML ↔ E(P_W, D_W)`, from M1
  (`Canon.canonECriterion`) with root `0`.
* T4 `phiCriterion : PhiCriterion`: `Φ(W) ∉ ML` iff some `ρ_{W_s} ∉ ML`.

1. The order: `leW_iff` (the table as a proposition), `leW_cases` (a pair
   `p ≤ q` is equal, from the root, from a point to a role, or `g_X ≤ d_X`),
   `leW_refl`, `leW_zero`, `leW_role` (the roles are maximal), `leW_d`,
   `leW_g`, `leW_trans`, `leW_antisymm`, `pwRooted`.
2. Masks: `isUp_maskOf` (the mask of an upward closed predicate is an upset);
   `testBit_maskOf` and `maskOf_lt` are in `TilingGrid`.
3. The cuts: `Upward f` (the predicate `f` is upward closed under `leW`),
   `upward_of` (enough: `f` misses the root, holds at the roles, and passes from
   `g_X` down to `d_X`), `upward_of8`, `upward_single` (the pair-filling cuts),
   `upward_serial`, `upward_compat` (with `gH_lt`, `gV_lt`), `cuts_upward`,
   `DW_cases`, `dwUpsets`.
4. `rhoCriterion`, `kripkeValid_conjAll`, `phiCriterion`.

T1 and T2 are within `[propext, Quot.sound]`.  Two traps, both observed with
`#axiom_path`: an `omega` call whose goal is a conjunction (or a disjunction of
conjunctions) drew in `Classical.propDecidable`, so such goals are split before
`omega`; and `beq_self_eq_true` at `Nat` reaches `Nat.instTransOrd`, whose proof
uses `not_not`, so `(p == p) = true` comes from `beq_iff_eq` instead.
-/

namespace PLLND.PST.Eff.Tiling
open PLLND.Circuits PLLND.PST.Undec PLLND.PST.Eff

/-! ## 1. The order of `P_W` (T1) -/

/-- The table `leW` as a proposition. -/
theorem leW_iff (p q : Nat) : leW p q = true ↔
    ((((((p = q ∨ p = 0) ∨ (5 ≤ p ∧ p ≤ 8 ∧ q = p - 4)) ∨
      (9 ≤ p ∧ p ≤ 12 ∧ (q = p - 4 ∨ q = p - 8))) ∨
      (13 ≤ p ∧ p ≤ 15 ∧ (q = 1 ∨ q = 2))) ∨ (16 ≤ p ∧ p ≤ 18 ∧ (q = 3 ∨ q = 4))) ∨
      (19 ≤ p ∧ (q = 1 + (p - 19) / 2 % 2 ∨ q = 3 + (p - 19) % 2))) := by
  simp only [leW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- A pair in the order: equal, from the root, from a point to a role above it, or
`g_X ≤ d_X`. -/
theorem leW_cases {p q : Nat} (h : leW p q = true) :
    p = q ∨ p = 0 ∨ (1 ≤ q ∧ q ≤ 4 ∧ 5 ≤ p) ∨ (5 ≤ q ∧ q ≤ 8 ∧ p = q + 4) := by
  rw [leW_iff] at h
  rcases h with (((((h | h) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3 | h3⟩) | ⟨h1, h2, h3 | h3⟩) |
    ⟨h1, h2, h3 | h3⟩) | ⟨h1, h3 | h3⟩
  all_goals first
    | exact .inl h
    | exact .inr (.inl h)
    | exact .inr (.inr (.inl ⟨by omega, by omega, by omega⟩))
    | exact .inr (.inr (.inr ⟨by omega, by omega, by omega⟩))

theorem leW_refl (p : Nat) : leW p p = true := by
  unfold leW
  rw [show (p == p) = true from beq_iff_eq.2 rfl]
  rfl

theorem leW_zero (q : Nat) : leW 0 q = true := by
  unfold leW
  rw [show (0 == 0) = true from rfl, Bool.or_true]
  rfl

/-- A role is maximal. -/
theorem leW_role {p q : Nat} (hp : 1 ≤ p ∧ p ≤ 4) (h : leW p q = true) : q = p := by
  rcases leW_cases h with h | h | h | h <;> omega

/-- Above `d_X`: itself and `X`. -/
theorem leW_d {p q : Nat} (hp : 5 ≤ p ∧ p ≤ 8) (h : leW p q = true) : q = p ∨ q + 4 = p := by
  rw [leW_iff] at h
  omega

/-- `g_X ≤ X`. -/
theorem leW_g {x : Nat} (hx : 1 ≤ x ∧ x ≤ 4) : leW (x + 4 + 4) x = true := by
  obtain rfl | rfl | rfl | rfl : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  all_goals rfl

theorem leW_trans {i j k : Nat} (h1 : leW i j = true) (h2 : leW j k = true) :
    leW i k = true := by
  rcases leW_cases h1 with rfl | rfl | ⟨hj1, hj2, -⟩ | ⟨hj1, hj2, rfl⟩
  · exact h2
  · exact leW_zero k
  · obtain rfl := leW_role ⟨hj1, hj2⟩ h2
    exact h1
  · rcases leW_d ⟨hj1, hj2⟩ h2 with rfl | hk
    · exact h1
    · obtain rfl : j = k + 4 := by omega
      exact leW_g ⟨by omega, by omega⟩

theorem leW_antisymm {i j : Nat} (h1 : leW i j = true) (h2 : leW j i = true) : i = j := by
  rcases leW_cases h1 with rfl | rfl | ⟨hj1, hj2, -⟩ | ⟨hj1, hj2, rfl⟩
  · rfl
  · rcases leW_cases h2 with h | h | h | h <;> omega
  · exact leW_role ⟨hj1, hj2⟩ h2
  · rcases leW_d ⟨hj1, hj2⟩ h2 with h | h <;> omega

/-- **T1**: `P_W` is a partial order with least element `0`. -/
theorem pwRooted : PWRooted := fun W =>
  ⟨⟨fun i _ => leW_refl i, fun _ _ _ _ _ _ h1 h2 => leW_trans h1 h2,
      fun _ _ _ _ h1 h2 => leW_antisymm h1 h2⟩,
    by show 0 < 19 + 4 * W.length; omega, fun i _ => leW_zero i⟩

/-! ## 2. Masks -/

-- `testBit_maskOf` and `maskOf_lt` are in `TilingGrid` (the operator removed this
-- file's identical copies, which clashed on import).

/-- `f` is upward closed in the order `leW`. -/
def Upward (f : Nat → Bool) : Prop := ∀ p q, f p = true → leW p q = true → f q = true

/-- The mask of an upward closed predicate is an upset of `P_W`. -/
theorem isUp_maskOf (W : List Tile) {f : Nat → Bool} (hf : Upward f) :
    (PW W).isUp (maskOf (PW W).n f) = true := by
  simp only [FinPO.isUp, List.all_eq_true, List.mem_range, Canon.bimp3, mem, testBit_maskOf]
  intro i _ j hj h1 h2
  exact ⟨hj, hf i j h1.2 h2⟩

/-! ## 3. The cuts are pairs of upsets (T2) -/

/-- Enough for upward closure: the root is out, the roles are in, and `d_X` is in
when `g_X` is. -/
theorem upward_of {f : Nat → Bool} (h0 : f 0 = false)
    (hrole : ∀ q, 1 ≤ q → q ≤ 4 → f q = true)
    (hd : ∀ q, 5 ≤ q → q ≤ 8 → f (q + 4) = true → f q = true) : Upward f := by
  intro p q hp hpq
  rcases leW_cases hpq with rfl | rfl | ⟨h1, h2, -⟩ | ⟨h1, h2, rfl⟩
  · exact hp
  · rw [h0] at hp
    exact absurd hp Bool.false_ne_true
  · exact hrole q h1 h2
  · exact hd q h1 h2 hp

/-- Enough for upward closure: the root is out, and every point below a role is in. -/
theorem upward_of8 {f : Nat → Bool} (h0 : f 0 = false)
    (h8 : ∀ q, 1 ≤ q → q ≤ 8 → f q = true) : Upward f :=
  upward_of h0 (fun q h1 h2 => h8 q h1 (by omega)) (fun q h1 h2 _ => h8 q (by omega) h2)

theorem bne_true {a b : Nat} (h : a ≠ b) : (a != b) = true := bne_iff_ne.2 h

theorem beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := beq_eq_false_iff_ne.2 h

/-- The pair-filling cuts: a role alone is an upset (the roles are maximal). -/
theorem upward_single {x : Nat} (hx : 1 ≤ x ∧ x ≤ 4) : Upward (· == x) := by
  intro p q hp hpq
  have hp' : p = x := beq_iff_eq.1 hp
  subst hp'
  rcases leW_cases hpq with h | h | h | h
  · exact beq_iff_eq.2 h.symm
  all_goals exact (by omega : False).elim

/-- The serial cuts, for removed points among `9, …, 18`. -/
theorem upward_serial {gY Q N₁ N₂ : Nat} (h : 9 ≤ gY ∧ gY ≤ 18 ∧ 9 ≤ Q ∧ Q ≤ 18 ∧
    9 ≤ N₁ ∧ N₁ ≤ 18 ∧ 9 ≤ N₂ ∧ N₂ ≤ 18) :
    Upward (serialCut gY Q N₁ N₂).1 ∧ Upward (serialCut gY Q N₁ N₂).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hI : ∀ q, 1 ≤ q → q ≤ 8 →
      (q != 0 && q != gY && q != Q && q != N₁ && q != N₂) = true := by
    intro q hq1 hq2
    rw [bne_true (show q ≠ 0 by omega), bne_true (show q ≠ gY by omega),
      bne_true (show q ≠ Q by omega), bne_true (show q ≠ N₁ by omega),
      bne_true (show q ≠ N₂ by omega)]
    rfl
  have h0 : (0 == gY) = false := beq_false (by omega)
  have h01 : (0 == N₁) = false := beq_false (by omega)
  have h02 : (0 == N₂) = false := beq_false (by omega)
  constructor
  · apply upward_of8
    · show ((0 != 0 && 0 != gY && 0 != Q && 0 != N₁ && 0 != N₂) || 0 == gY) = false
      rw [h0]
      rfl
    · intro q hq1 hq2
      show ((q != 0 && q != gY && q != Q && q != N₁ && q != N₂) || q == gY) = true
      rw [hI q hq1 hq2]
      rfl
  · apply upward_of8
    · show ((0 != 0 && 0 != gY && 0 != Q && 0 != N₁ && 0 != N₂) || 0 == N₁ || 0 == N₂) = false
      rw [h01, h02]
      rfl
    · intro q hq1 hq2
      show ((q != 0 && q != gY && q != Q && q != N₁ && q != N₂) || q == N₁ || q == N₂) = true
      rw [hI q hq1 hq2]
      rfl

/-- The compatibility cuts, in general form: `R`, `T` and the added point `Z` lie
above the guards, `X` is a role, and `g` holds at tile points only. -/
theorem upward_compat {g : Nat → Bool} (hg : ∀ p, p < 19 → g p = false) {R T X Z : Nat}
    (hR : 13 ≤ R) (hT : 13 ≤ T) (hX : 1 ≤ X ∧ X ≤ 4) (hZ : 13 ≤ Z) :
    Upward fun p =>
      (p != 0 && p != R && p != T && p != X + 4 && p != X + 8 && !g p) || p == Z := by
  obtain ⟨hX1, hX2⟩ := hX
  have hI : ∀ q, 1 ≤ q → q ≤ 8 → q ≠ X + 4 →
      (q != 0 && q != R && q != T && q != X + 4 && q != X + 8 && !g q) = true := by
    intro q hq1 hq2 hq3
    rw [bne_true (show q ≠ 0 by omega), bne_true (show q ≠ R by omega),
      bne_true (show q ≠ T by omega), bne_true hq3, bne_true (show q ≠ X + 8 by omega),
      hg q (by omega)]
    rfl
  apply upward_of
  · show ((0 != 0 && 0 != R && 0 != T && 0 != X + 4 && 0 != X + 8 && !g 0) || 0 == Z) = false
    rw [beq_false (show 0 ≠ Z by omega)]
    rfl
  · intro q hq1 hq2
    show ((q != 0 && q != R && q != T && q != X + 4 && q != X + 8 && !g q) || q == Z) = true
    rw [hI q hq1 (by omega) (by omega)]
    rfl
  · intro q hq1 hq2 hq
    have hq' : (q + 4 != 0 && q + 4 != R && q + 4 != T && q + 4 != X + 4 && q + 4 != X + 8 &&
        !g (q + 4)) = true := by
      have e : (q + 4 == Z) = false := beq_false (by omega)
      change ((q + 4 != 0 && q + 4 != R && q + 4 != T && q + 4 != X + 4 && q + 4 != X + 8 &&
        !g (q + 4)) || q + 4 == Z) = true at hq
      rw [e, Bool.or_false] at hq
      exact hq
    have hne : q + 4 ≠ X + 8 := by
      simp only [Bool.and_eq_true] at hq'
      exact bne_iff_ne.1 hq'.1.2
    show ((q != 0 && q != R && q != T && q != X + 4 && q != X + 8 && !g q) || q == Z) = true
    rw [hI q (by omega) hq2 (by omega)]
    rfl

theorem isTileWith_lt (W : List Tile) (i j : Bool) (c : Tile → Bool) {p : Nat} (hp : p < 19) :
    isTileWith W i j c p = false := by
  unfold isTileWith
  rw [decide_eq_false (show ¬ 19 ≤ p by omega)]
  rfl

theorem gH_lt (W : List Tile) (i j : Bool) (t : Nat) :
    ∀ p, p < 19 → gH W i j t p = false :=
  fun _ hp => isTileWith_lt W _ _ _ hp

theorem gV_lt (W : List Tile) (i j : Bool) (t : Nat) :
    ∀ p, p < 19 → gV W i j t p = false :=
  fun _ hp => isTileWith_lt W _ _ _ hp

theorem relR_ge (i : Bool) : 13 ≤ relR i := by cases i <;> decide
theorem relS_ge (j : Bool) : 13 ≤ relS j := by cases j <;> decide
theorem roleH_bd (i : Bool) : 1 ≤ roleH i ∧ roleH i ≤ 4 := by cases i <;> decide
theorem roleV_bd (j : Bool) : 1 ≤ roleV j ∧ roleV j ≤ 4 := by cases j <;> decide
theorem tilePt_ge (i j : Bool) (t : Nat) : 13 ≤ tilePt i j t := by
  unfold tilePt
  omega

theorem upward_compatH (W : List Tile) (i j : Bool) (t : Nat) :
    Upward (compatH W i j t).1 ∧ Upward (compatH W i j t).2 :=
  ⟨upward_compat (gH_lt W i j t) (relR_ge i) (tilePt_ge i j t) (roleH_bd i) (relR_ge i),
    upward_compat (gH_lt W i j t) (relR_ge i) (tilePt_ge i j t) (roleH_bd i) (tilePt_ge i j t)⟩

theorem upward_compatV (W : List Tile) (i j : Bool) (t : Nat) :
    Upward (compatV W i j t).1 ∧ Upward (compatV W i j t).2 :=
  ⟨upward_compat (gV_lt W i j t) (relS_ge j) (tilePt_ge i j t) (roleV_bd j) (relS_ge j),
    upward_compat (gV_lt W i j t) (relS_ge j) (tilePt_ge i j t) (roleV_bd j) (tilePt_ge i j t)⟩

/-- Every cut of `D_W` is a pair of upward closed predicates. -/
theorem cuts_upward (W : List Tile) : ∀ c ∈ cuts W, Upward c.1 ∧ Upward c.2 := by
  intro c hc
  unfold cuts at hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.1 hc
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hxy
      exact ⟨upward_single ⟨by omega, by omega⟩, upward_single ⟨by omega, by omega⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact upward_serial (by decide)
  · obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨j, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨t, -, hc⟩ := List.mem_flatMap.1 hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact upward_compatH W i j t
    · exact upward_compatV W i j t

theorem DW_cases {W : List Tile} {a b : Nat} (h : DW W a b = true) :
    ∃ c ∈ cuts W, maskOf (PW W).n c.1 = a ∧ maskOf (PW W).n c.2 = b := by
  unfold DW at h
  obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨c, hc, h.1, h.2⟩

/-- **T2** (their Lemma 7.1): `D_W` relates upsets only. -/
theorem dwUpsets : DWUpsets := by
  intro W a b h
  obtain ⟨c, hc, rfl, rfl⟩ := DW_cases h
  obtain ⟨h1, h2⟩ := cuts_upward W c hc
  exact ⟨isUp_maskOf W h1, isUp_maskOf W h2, maskOf_lt _ _, maskOf_lt _ _⟩

/-! ## 4. The criteria (T3, T4) -/

/-- **T3**: `ρ_W ∉ ML ↔ E(P_W, D_W)`. -/
theorem rhoCriterion : RhoCriterion := by
  intro W h
  have hr := pwRooted W
  exact Canon.canonECriterion (PW W) h 0 hr.2.1 hr.2.2 (DW W) (dwUpsets W)

/-- A conjunction is valid iff each conjunct is. -/
theorem kripkeValid_conjAll (l : List PLLFormula) :
    KripkeValid (conjAll l) ↔ ∀ φ ∈ l, KripkeValid φ := by
  constructor
  · intro h φ hφ n v hv D
    exact (force_conjAll (medvedevModel (Fin n) v hv) D l).1 (h n v hv D) φ hφ
  · intro h n v hv D
    exact (force_conjAll (medvedevModel (Fin n) v hv) D l).2 fun φ hφ => h φ hφ n v hv D

/-- **T4**: `Φ(W) ∉ ML` iff some nonempty sub-list has `ρ_{W'} ∉ ML`. -/
theorem phiCriterion : PhiCriterion := by
  intro W
  unfold Phi
  rw [kripkeValid_conjAll]
  constructor
  · intro h
    refine Classical.byContradiction fun h' => h fun φ hφ => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hφ
    exact Classical.byContradiction fun hn => h' ⟨s, hs, hn⟩
  · rintro ⟨s, hs, hn⟩ h
    exact hn (h _ (List.mem_map.2 ⟨s, hs, rfl⟩))

end PLLND.PST.Eff.Tiling

example : PLLND.PST.Eff.Tiling.PWRooted := PLLND.PST.Eff.Tiling.pwRooted
example : PLLND.PST.Eff.Tiling.DWUpsets := PLLND.PST.Eff.Tiling.dwUpsets
example : PLLND.PST.Eff.Tiling.RhoCriterion := PLLND.PST.Eff.Tiling.rhoCriterion
example : PLLND.PST.Eff.Tiling.PhiCriterion := PLLND.PST.Eff.Tiling.phiCriterion

#axioms_within PLLND.PST.Eff.Tiling.pwRooted [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.dwUpsets [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.rhoCriterion [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.Tiling.phiCriterion [propext, Classical.choice, Quot.sound]
