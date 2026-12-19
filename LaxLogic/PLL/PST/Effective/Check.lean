import LaxLogic.PLL.PST.Effective.Statements

/-!
# PST, stage 5, task 11: the checker and the mask frames (proofs of M2 to M5)

Proves, for the statements of `Effective/Statements.lean`:

* M2 `checkSound : CheckSound`, within [propext, Quot.sound]: a certificate
  that checks refutes `MaskValid`.  The certificate's valuation is
  hereditary (`hered_of_check`: an atom named in the certificate is checked,
  an atom not named holds nowhere), so `MaskValid` would force the formula at
  the certificate's world.
* M3 `maskBridge : MaskBridge`: `KripkeValid φ ↔ MaskValid φ`.  One lemma,
  `force_iff_mforce`: for a persistent set valuation `V` on `Fin n`, and its
  Boolean reading `vb V` (classical), forcing at the world `maskSet n m` is
  `mforce n (vb V) m`.  The dictionary between masks and sets of points is
  `maskSet` and `exists_world`, through the program `maskOfP`.
* M4 `checkComplete : CheckComplete`: from a refuting hereditary valuation,
  the certificate `certOf` lists, for each atom of `φ`, the worlds at which it
  holds.  `mforce_congr`: forcing depends only on the atoms of the formula and
  on the values at worlds.
* M5 `mlPi1 : MLPi1`: by M3, with `valsFor_false` (a valuation of `valsFor n
  as` holds nowhere outside `as`) and `valsFor_exists` (every valuation agrees
  on `as` and below `2 ^ n` with a member of `valsFor n as`).
-/

open PLLND PLLND.Circuits

namespace PLLND.PST.Eff.Mask
open PLLND.PST.Eff

/-! ## 1. M2: the checker is sound -/

/-- An entry found by `lookup` is in the list. -/
theorem lookup_mem {β : Type} (a : String) :
    ∀ (l : List (String × β)) (b : β), l.lookup a = some b → ∃ p ∈ l, p.1 = a
  | [], b, h => by simp [List.lookup] at h
  | (k, b') :: es, b, h => by
      rw [List.lookup_cons] at h
      cases hk : a == k with
      | true => exact ⟨(k, b'), List.mem_cons_self, (beq_iff_eq.1 hk).symm⟩
      | false =>
          rw [hk] at h
          obtain ⟨p, hp, hpa⟩ := lookup_mem a es b h
          exact ⟨p, List.mem_cons_of_mem _ hp, hpa⟩

/-- An atom that holds somewhere under a certificate's valuation is named in it. -/
theorem named_of_v (c : Counter) (a : String) (m : Nat) (h : c.v a m = true) :
    ∃ p ∈ c.val, p.1 = a := by
  unfold Counter.v at h
  cases hl : c.val.lookup a with
  | none => rw [hl] at h; exact absurd (h : false = true) Bool.false_ne_true
  | some ms => exact lookup_mem a c.val ms hl

/-- The valuation of a certificate that checks is hereditary. -/
theorem hered_of_check (c : Counter)
    (hh : ∀ p ∈ c.val, ∀ d ∈ worlds c.n, ∀ e ∈ worlds c.n,
      (!subMask e d || !c.v p.1 d || c.v p.1 e) = true) :
    Hered c.n c.v := by
  intro a d e hd he hs hva
  obtain ⟨p, hp, rfl⟩ := named_of_v c a d hva
  have h := hh p hp d hd e he
  rw [hs, hva] at h
  exact h

/-- **M2.** -/
theorem checkSound : CheckSound := by
  intro φ c hc hM
  simp only [checkCounter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
  obtain ⟨⟨hw, hh⟩, hf⟩ := hc
  have hd : c.world ∈ worlds c.n := List.contains_iff_mem.1 hw
  have ht := hM c.n c.v (hered_of_check c hh) c.world hd
  rw [ht] at hf
  exact absurd hf (by decide)

/-! ## 2. Masks and sets of points -/

/-- The points of `Fin n` in the mask `m`. -/
def maskSet (n m : Nat) : Set (Fin n) := {i | m.testBit i.1 = true}

/-- The mask of the numbers below `k` that satisfy `p`. -/
def maskOfP (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => maskOfP p k ||| (if p k then 2 ^ k else 0)

theorem testBit_maskOfP (p : Nat → Bool) :
    ∀ k i, (maskOfP p k).testBit i = (decide (i < k) && p i)
  | 0, i => by simp [maskOfP]
  | k + 1, i => by
      rw [maskOfP, Nat.testBit_or, testBit_maskOfP p k i]
      rcases Nat.lt_trichotomy i k with h | h | h
      · have h1 : i < k + 1 := by omega
        have h2 : k ≠ i := by omega
        cases p k <;> simp [h, h1, h2]
      · subst h
        cases p i <;> simp
      · have h0 : ¬ i < k := by omega
        have h1 : ¬ i < k + 1 := by omega
        have h2 : k ≠ i := by omega
        cases p k <;> simp [h0, h1, h2]

theorem maskOfP_lt (p : Nat → Bool) (k : Nat) : maskOfP p k < 2 ^ k :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_maskOfP]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (by omega)

theorem mem_worlds {n m : Nat} : m ∈ worlds n ↔ m < 2 ^ n ∧ m ≠ 0 := by
  simp [worlds, List.mem_filter, List.mem_range]

theorem testBit_of_lt {n m i : Nat} (hm : m < 2 ^ n) (hi : n ≤ i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))

theorem subMask_iff {e d : Nat} :
    subMask e d = true ↔ ∀ i, e.testBit i = true → d.testBit i = true := by
  unfold subMask
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    rw [← h, Nat.testBit_and] at hi
    simp only [Bool.and_eq_true] at hi
    exact hi.2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases he : e.testBit i with
    | false => rfl
    | true => rw [h i he]; rfl

theorem subMask_iff_subset {n e d : Nat} (he : e < 2 ^ n) :
    subMask e d = true ↔ maskSet n e ⊆ maskSet n d := by
  rw [subMask_iff]
  constructor
  · intro h i hi
    exact h i.1 hi
  · intro h i hi
    by_cases hin : i < n
    · exact h (a := ⟨i, hin⟩) hi
    · rw [testBit_of_lt he (by omega)] at hi
      exact absurd hi (by decide)

theorem maskSet_nonempty {n m : Nat} (hm : m ∈ worlds n) : (maskSet n m).Nonempty := by
  rw [mem_worlds] at hm
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hm.2
  by_cases hin : i < n
  · exact ⟨⟨i, hin⟩, hi⟩
  · rw [testBit_of_lt hm.1 (by omega)] at hi
    exact absurd hi (by decide)

theorem exists_mask {n : Nat} (E : Set (Fin n)) : ∃ m, m < 2 ^ n ∧ maskSet n m = E := by
  classical
  refine ⟨maskOfP (fun i => decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ E)) n, maskOfP_lt _ _, ?_⟩
  ext ⟨i, hi⟩
  simp [maskSet, testBit_maskOfP]

theorem exists_world {n : Nat} (E : Set (Fin n)) (hE : E.Nonempty) :
    ∃ m ∈ worlds n, maskSet n m = E := by
  obtain ⟨m, hm, hmE⟩ := exists_mask E
  refine ⟨m, mem_worlds.2 ⟨hm, ?_⟩, hmE⟩
  rintro rfl
  obtain ⟨x, hx⟩ := hE
  rw [← hmE] at hx
  simp [maskSet] at hx

/-! ## 3. Forcing depends on the atoms of the formula and on the worlds -/

theorem mforce_congr (n : Nat) {v w : String → Nat → Bool} : ∀ φ : PLLFormula,
    (∀ a ∈ atomsOf φ, ∀ m ∈ worlds n, v a m = w a m) →
    ∀ d ∈ worlds n, mforce n v d φ = mforce n w d φ
  | .prop a, h, d, hd => h a (List.mem_singleton_self a) d hd
  | .falsePLL, _, _, _ => rfl
  | .and φ ψ, h, d, hd => by
      simp only [mforce]
      rw [mforce_congr n φ (fun a ha => h a (List.mem_append_left _ ha)) d hd,
        mforce_congr n ψ (fun a ha => h a (List.mem_append_right _ ha)) d hd]
  | .or φ ψ, h, d, hd => by
      simp only [mforce]
      rw [mforce_congr n φ (fun a ha => h a (List.mem_append_left _ ha)) d hd,
        mforce_congr n ψ (fun a ha => h a (List.mem_append_right _ ha)) d hd]
  | .ifThen φ ψ, h, d, _ => by
      simp only [mforce]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun e => imp_congr_right fun he => ?_
      rw [mforce_congr n φ (fun a ha => h a (List.mem_append_left _ ha)) e he,
        mforce_congr n ψ (fun a ha => h a (List.mem_append_right _ ha)) e he]
  | .somehow φ, h, d, hd => by
      simp only [mforce]
      exact mforce_congr n φ h d hd

/-! ## 4. M3: the mask frames give ML -/

section Bridge
variable {n : Nat} (V : String → Set (Set (Fin n)))
  (hV : ∀ a D E, E ⊆ D → D ∈ V a → E ∈ V a)

open Classical in
/-- The Boolean reading of a set valuation. -/
noncomputable def vb (a : String) (m : Nat) : Bool := decide (maskSet n m ∈ V a)

theorem vb_eq_true {a : String} {m : Nat} : vb V a m = true ↔ maskSet n m ∈ V a := by
  simp [vb]

theorem force_iff_mforce : ∀ (φ : PLLFormula) (D : {D : Set (Fin n) // D.Nonempty}) (m : Nat),
    m ∈ worlds n → D.1 = maskSet n m →
    ((medvedevModel (Fin n) V hV).force D φ ↔ mforce n (vb V) m φ = true)
  | .prop a, D, m, _, hD => by
      show D.1 ∈ V a ↔ vb V a m = true
      rw [hD, vb_eq_true]
  | .falsePLL, D, m, _, _ => by
      show D ∈ (∅ : Set _) ↔ false = true
      simp
  | .and φ ψ, D, m, hm, hD => by
      show (_ ∧ _) ↔ (mforce n (vb V) m φ && mforce n (vb V) m ψ) = true
      rw [Bool.and_eq_true, force_iff_mforce φ D m hm hD, force_iff_mforce ψ D m hm hD]
  | .or φ ψ, D, m, hm, hD => by
      show (_ ∨ _) ↔ (mforce n (vb V) m φ || mforce n (vb V) m ψ) = true
      rw [Bool.or_eq_true, force_iff_mforce φ D m hm hD, force_iff_mforce ψ D m hm hD]
  | .ifThen φ ψ, D, m, hm, hD => by
      show (∀ E : {D : Set (Fin n) // D.Nonempty}, E.1 ⊆ D.1 →
          (medvedevModel (Fin n) V hV).force E φ → (medvedevModel (Fin n) V hV).force E ψ) ↔
        ((worlds n).all fun e => !subMask e m || !mforce n (vb V) e φ || mforce n (vb V) e ψ) = true
      rw [List.all_eq_true]
      constructor
      · intro h e he
        have hE := maskSet_nonempty he
        have he' := (mem_worlds.1 he).1
        cases hs : subMask e m with
        | false => rfl
        | true =>
          cases hφ : mforce n (vb V) e φ with
          | false => rfl
          | true =>
            have hsub : maskSet n e ⊆ D.1 := hD ▸ (subMask_iff_subset he').1 hs
            have h1 := (force_iff_mforce φ ⟨maskSet n e, hE⟩ e he rfl).2 hφ
            have h2 := (force_iff_mforce ψ ⟨maskSet n e, hE⟩ e he rfl).1 (h _ hsub h1)
            rw [h2]
            rfl
      · intro h E hED hEφ
        obtain ⟨e, he, hEe⟩ := exists_world E.1 E.2
        have he' := (mem_worlds.1 he).1
        have hs : subMask e m = true := (subMask_iff_subset he').2 (hEe ▸ hD ▸ hED)
        have h1 := h e he
        rw [hs, (force_iff_mforce φ E e he hEe.symm).1 hEφ] at h1
        exact (force_iff_mforce ψ E e he hEe.symm).2 h1
  | .somehow φ, D, m, hm, hD => by
      show (∀ E : {D : Set (Fin n) // D.Nonempty}, E.1 ⊆ D.1 →
          ∃ u, u = E ∧ (medvedevModel (Fin n) V hV).force u φ) ↔ mforce n (vb V) m φ = true
      rw [← force_iff_mforce φ D m hm hD]
      constructor
      · intro h
        obtain ⟨u, hu, hφ⟩ := h D (fun _ hx => hx)
        exact hu ▸ hφ
      · intro h E hE
        exact ⟨E, rfl, (medvedevModel (Fin n) V hV).force_hered hE h⟩

include hV in
theorem vb_hered : Hered n (vb V) := by
  intro a d e _ he hs h
  rw [vb_eq_true] at h ⊢
  exact hV a _ _ ((subMask_iff_subset (mem_worlds.1 he).1).1 hs) h

end Bridge

/-- The set valuation of a Boolean valuation: the sets of points below a world
at which the atom holds. -/
def setV (n : Nat) (v : String → Nat → Bool) (a : String) : Set (Set (Fin n)) :=
  {S | ∃ m ∈ worlds n, v a m = true ∧ S ⊆ maskSet n m}

theorem setV_pers (n : Nat) (v : String → Nat → Bool) :
    ∀ a D E, E ⊆ D → D ∈ setV n v a → E ∈ setV n v a :=
  fun _ _ _ hED ⟨m, hm, hv, hDm⟩ => ⟨m, hm, hv, hED.trans hDm⟩

theorem vb_setV {n : Nat} {v : String → Nat → Bool} (hv : Hered n v) :
    ∀ a, ∀ m ∈ worlds n, vb (setV n v) a m = v a m := by
  intro a m hm
  rw [Bool.eq_iff_iff, vb_eq_true]
  constructor
  · rintro ⟨m', hm', hv', hsub⟩
    exact hv a m' m hm' hm ((subMask_iff_subset (mem_worlds.1 hm).1).2 hsub) hv'
  · intro h
    exact ⟨m, hm, h, subset_rfl⟩

/-- **M3.** -/
theorem maskBridge : MaskBridge := by
  intro φ
  constructor
  · intro hK n v hv d hd
    have h := (force_iff_mforce (setV n v) (setV_pers n v) φ ⟨maskSet n d, maskSet_nonempty hd⟩
      d hd rfl).1 (hK n _ _ _)
    rw [mforce_congr n φ (fun a _ m hm => vb_setV hv a m hm) d hd] at h
    exact h
  · intro hM n V hV D
    obtain ⟨e, he, hDe⟩ := exists_world D.1 D.2
    exact (force_iff_mforce V hV φ D e he hDe.symm).2 (hM n (vb V) (vb_hered V hV) e he)

/-! ## 5. M4: every formula outside ML has a certificate -/

theorem lookup_map_of_mem {β : Type} (f : String → β) (a : String) :
    ∀ l : List String, a ∈ l → (l.map fun b => (b, f b)).lookup a = some (f a)
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
      rw [List.map_cons, List.lookup_cons]
      cases hab : a == b with
      | true => rw [beq_iff_eq.1 hab]
      | false =>
          have hne : a ≠ b := fun e => by rw [e, beq_self_eq_true] at hab; exact absurd hab (by decide)
          have hl : a ∈ l := (List.mem_cons.1 h).resolve_left hne
          exact lookup_map_of_mem f a l hl

/-- The certificate of a valuation: each listed atom with the worlds at which it
holds. -/
def certOf (n : Nat) (v : String → Nat → Bool) (as : List String) (d : Nat) : Counter :=
  ⟨n, as.map fun a => (a, (worlds n).filter (v a)), d⟩

theorem certOf_n (n : Nat) (v : String → Nat → Bool) (as : List String) (d : Nat) :
    (certOf n v as d).n = n := rfl

theorem certOf_val (n : Nat) (v : String → Nat → Bool) (as : List String) (d : Nat) :
    (certOf n v as d).val = as.map fun a => (a, (worlds n).filter (v a)) := rfl

theorem certOf_world (n : Nat) (v : String → Nat → Bool) (as : List String) (d : Nat) :
    (certOf n v as d).world = d := rfl

theorem certOf_v {n : Nat} {v : String → Nat → Bool} {as : List String} {d : Nat}
    {a : String} (ha : a ∈ as) {m : Nat} (hm : m ∈ worlds n) :
    (certOf n v as d).v a m = v a m := by
  unfold Counter.v certOf
  dsimp only
  rw [lookup_map_of_mem (fun a => (worlds n).filter (v a)) a as ha]
  dsimp only
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩

/-- **M4.** -/
theorem checkComplete : CheckComplete := by
  intro φ hK
  rw [maskBridge φ] at hK
  -- the classical step: from `¬ ∀` to `∃`
  have hK' : ∃ n v, Hered n v ∧ ∃ d ∈ worlds n, mforce n v d φ ≠ true :=
    Classical.byContradiction fun hne => hK fun n v hv d hd =>
      Classical.byContradiction fun hf => hne ⟨n, v, hv, d, hd, hf⟩
  obtain ⟨n, v, hv, d, hd, hf⟩ := hK'
  let as := (atomsOf φ).eraseDups
  refine ⟨certOf n v as d, ?_⟩
  have hcv : ∀ a ∈ atomsOf φ, ∀ m ∈ worlds n, (certOf n v as d).v a m = v a m :=
    fun a ha m hm => certOf_v (List.mem_eraseDups.2 ha) hm
  simp only [checkCounter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    certOf_n, certOf_world]
  refine ⟨⟨List.contains_iff_mem.2 hd, ?_⟩, ?_⟩
  · intro p hp d' hd' e he
    rw [certOf_val] at hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    dsimp only
    rw [certOf_v ha hd', certOf_v ha he]
    cases hs : subMask e d' with
    | false => rfl
    | true =>
      cases hva : v a d' with
      | false => rfl
      | true => rw [hv a d' e hd' he hs hva]; rfl
  · rw [mforce_congr n φ hcv d hd]
    cases h : mforce n v d φ with
    | false => rfl
    | true => exact absurd h hf

/-! ## 6. M5: ML is `Π⁰₁` with a decidable matrix -/

theorem valsFor_false (n : Nat) :
    ∀ (as : List String) (v : String → Nat → Bool), v ∈ valsFor n as →
      ∀ b, b ∉ as → ∀ m, v b m = false
  | [], v, hv, _, _, _ => by
      rw [valsFor, List.mem_singleton] at hv
      rw [hv]
  | a :: as, v, hv, b, hb, m => by
      rw [valsFor, List.mem_flatMap] at hv
      obtain ⟨w, hw, hv⟩ := hv
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hv
      have hba : b ≠ a := fun e => hb (e ▸ List.mem_cons_self)
      have hbs : b ∉ as := fun h => hb (List.mem_cons_of_mem _ h)
      simp only [hba, if_false]
      exact valsFor_false n as w hw b hbs m

theorem valsFor_exists (n : Nat) (v : String → Nat → Bool) :
    ∀ as : List String, ∃ w ∈ valsFor n as, ∀ a ∈ as, ∀ m, m < 2 ^ n → w a m = v a m
  | [] => ⟨_, List.mem_singleton_self _, fun _ h => absurd h List.not_mem_nil⟩
  | a :: as => by
      obtain ⟨w, hw, hwv⟩ := valsFor_exists n v as
      let s := maskOfP (v a) (2 ^ n)
      refine ⟨fun b m => if b = a then s.testBit m else w b m, ?_, ?_⟩
      · rw [valsFor, List.mem_flatMap]
        exact ⟨w, hw, List.mem_map.2 ⟨s, List.mem_range.2 (maskOfP_lt _ _), rfl⟩⟩
      · intro b hb m hm
        by_cases hba : b = a
        · subst hba
          simp only [if_true]
          rw [testBit_maskOfP]
          simp [hm]
        · simp only [hba, if_false]
          exact hwv b ((List.mem_cons.1 hb).resolve_left hba) m hm

theorem heredB_iff (n : Nat) (v : String → Nat → Bool) (as : List String) :
    heredB n v as = true ↔ ∀ a ∈ as, ∀ d ∈ worlds n, ∀ e ∈ worlds n,
      (!subMask e d || !v a d || v a e) = true := by
  simp only [heredB, List.all_eq_true]

/-- **M5.** -/
theorem mlPi1 : MLPi1 := by
  intro φ
  rw [maskBridge φ]
  constructor
  · intro hM n
    simp only [mlCheckN, List.all_eq_true]
    intro v hv
    cases hh : heredB n v (atomsOf φ).eraseDups with
    | false => rfl
    | true =>
      have hH : Hered n v := by
        intro a d e hd he hs hva
        by_cases ha : a ∈ (atomsOf φ).eraseDups
        · have h := (heredB_iff n v _).1 hh a ha d hd e he
          rw [hs, hva] at h
          exact h
        · rw [valsFor_false n _ v hv a ha d] at hva
          exact absurd hva (by decide)
      rw [Bool.not_true, Bool.false_or]
      exact List.all_eq_true.2 fun d hd => hM n v hH d hd
  · intro h n v hv d hd
    obtain ⟨w, hw, hwv⟩ := valsFor_exists n v (atomsOf φ).eraseDups
    have hlt : ∀ {m}, m ∈ worlds n → m < 2 ^ n := fun hm => (mem_worlds.1 hm).1
    have hc := List.all_eq_true.1 (h n) w hw
    have hhw : heredB n w (atomsOf φ).eraseDups = true := by
      rw [heredB_iff]
      intro a ha d' hd' e he
      rw [hwv a ha d' (hlt hd'), hwv a ha e (hlt he)]
      cases hs : subMask e d' with
      | false => rfl
      | true =>
        cases hva : v a d' with
        | false => rfl
        | true => rw [hv a d' e hd' he hs hva]; rfl
    rw [hhw] at hc
    have hm := List.all_eq_true.1 hc d hd
    rw [mforce_congr n φ (fun a ha m hm => hwv a (List.mem_eraseDups.2 ha) m (hlt hm)) d hd] at hm
    exact hm

end PLLND.PST.Eff.Mask

#axioms_within PLLND.PST.Eff.Mask.checkSound [propext, Quot.sound]
#axioms_within PLLND.PST.Eff.Mask.maskBridge [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.Mask.checkComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Eff.Mask.mlPi1 [propext, Classical.choice, Quot.sound]
