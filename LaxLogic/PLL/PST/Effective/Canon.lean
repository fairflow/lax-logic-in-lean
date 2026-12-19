import LaxLogic.PLL.PST.Effective.Statements
import LaxLogic.PLL.PST.Undecidability.Criterion

/-!
# PST, stage 5, task 11: M1, U1 for the computed canonical formula

Proves `CanonECriterion` (M1 of `Effective/Statements.lean`):

    ¬ KripkeValid (canonE Q r D)  ↔  Cover Q.Pt (Q.decodeD D)

by transfer to U1 (`canonCriterion`, `Undecidability/Criterion.lean`), following
the operator's design in `campaign/brief-5-11.md`.

1. Bits: `testBit_foldl` (the bits of a mask built by `|||` of `1 <<< i`),
   `pe_name_inj` (the atom names `"u" ++ Nat.repr m` are distinct).
2. The dictionary between masks below `2 ^ Q.n` and sets of points:
   `maskSet_and`, `maskSet_or`, `maskSet_himp`, `maskSet_zero`,
   `maskSet_full`, `maskSet_opr`, `maskSet_inj`, `exists_mask`, `isUp_iff`.
3. Transfer of forcing between two valuations on one Medvedev frame:
   `FEq` (the same worlds force the two formulas), its congruences, and
   `feq_conjAll` (two conjunctions whose clauses match each other).
4. `feq_Delta`, `feq_canon`: under a correspondence `HC` of the atoms `pe m`
   and `pa (maskSet m)`, `canonE Q r D` and `canon Q.Pt r' (Q.decodeD D)` are
   forced at the same worlds.
5. `kripke_iff`: the two formulas are valid together (one valuation built
   from the other in each direction), and M1: `canonECriterion`.
-/

open PLLFormula PLLND.Circuits PLLND.PST.Undec

namespace PLLND.PST.Eff.Canon

/-! ## 1. Bits -/

theorem bimp3 (a b c : Bool) : (!a || !b || c) = true ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> simp

/-- The bits of a mask built from a list of positions. -/
theorem testBit_foldl (l : List Nat) (m0 j : Nat) :
    (l.foldl (fun m i => m ||| (1 <<< i)) m0).testBit j = true ↔
      m0.testBit j = true ∨ j ∈ l := by
  induction l generalizing m0 with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_iff, List.mem_cons, @eq_comm _ i j]
    exact or_assoc

/-- The names of the atoms `pe m` are distinct. -/
theorem pe_name_inj {m m' : Nat} (h : "u" ++ Nat.repr m = "u" ++ Nat.repr m') : m = m' := by
  have h2 : Nat.repr m = Nat.repr m' := (String.append_right_inj "u").1 h
  have h3 : Nat.toDigits 10 m = Nat.toDigits 10 m' := by
    rw [← Nat.toList_repr, ← Nat.toList_repr, h2]
  calc m = Nat.ofDigitChars 10 (Nat.toDigits 10 m) 0 := Nat.ofDigitChars_ten_toDigits.symm
    _ = Nat.ofDigitChars 10 (Nat.toDigits 10 m') 0 := by rw [h3]
    _ = m' := Nat.ofDigitChars_ten_toDigits

/-! ## 2. The dictionary -/

instance instFinitePt (Q : FinPO) : Finite Q.Pt := Finite.of_equiv _ Fin.equivSubtype

section Dict

variable (Q : FinPO)

theorem mem_maskSet {m : Nat} {x : Q.Pt} : x ∈ Q.maskSet m ↔ m.testBit x.1 = true := Iff.rfl

theorem maskSet_and (a b : Nat) : Q.maskSet (a &&& b) = Q.maskSet a ∩ Q.maskSet b := by
  ext x
  simp only [mem_maskSet, Set.mem_inter_iff, Nat.testBit_and, Bool.and_eq_true]

theorem maskSet_or (a b : Nat) : Q.maskSet (a ||| b) = Q.maskSet a ∪ Q.maskSet b := by
  ext x
  simp only [mem_maskSet, Set.mem_union, Nat.testBit_or, Bool.or_eq_true]

theorem maskSet_zero : Q.maskSet 0 = ∅ := by
  ext x
  simp [mem_maskSet]

theorem full_lt : Q.full < 2 ^ Q.n := by
  have := Nat.two_pow_pos Q.n
  unfold FinPO.full
  omega

theorem maskSet_full : Q.maskSet Q.full = Set.univ := by
  ext x
  simp [mem_maskSet, FinPO.full, x.2]

theorem opr_lt {r : Nat} (hr : r < Q.n) : Q.full ^^^ (1 <<< r) < 2 ^ Q.n :=
  Nat.xor_lt_two_pow (full_lt Q) (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hr)

theorem maskSet_opr {r : Nat} (hr : r < Q.n) :
    Q.maskSet (Q.full ^^^ (1 <<< r)) = {q | q ≠ ⟨r, hr⟩} := by
  ext x
  simp only [mem_maskSet, FinPO.full, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one, Set.mem_setOf_eq, ne_eq, Subtype.ext_iff]
  have := x.2
  by_cases h : x.1 = r
  · simp [h, hr]
  · simp [h, this, Ne.symm h]

theorem testBit_himp (a b j : Nat) : (Q.himp a b).testBit j = true ↔
    j < Q.n ∧ ∀ k < Q.n, Q.le j k = true → a.testBit k = true → b.testBit k = true := by
  unfold FinPO.himp
  rw [testBit_foldl]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filter, List.mem_range,
    List.all_eq_true, bimp3, mem]

theorem himp_lt (a b : Nat) : Q.himp a b < 2 ^ Q.n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Bool.eq_false_iff, Ne, testBit_himp]
  exact fun h => absurd h.1 (by omega)

theorem maskSet_inj {m m' : Nat} (hm : m < 2 ^ Q.n) (hm' : m' < 2 ^ Q.n)
    (h : Q.maskSet m = Q.maskSet m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < Q.n
  · exact Bool.eq_iff_iff.2 (Set.ext_iff.1 h ⟨i, hi⟩)
  · have h2 : 2 ^ Q.n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm h2),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm' h2)]

/-- Every set of points is coded by a mask below `2 ^ Q.n`. -/
theorem exists_mask (A : Set Q.Pt) : ∃ m < 2 ^ Q.n, Q.maskSet m = A := by
  classical
  refine ⟨((List.range Q.n).filter fun i => decide (∃ hi : i < Q.n, (⟨i, hi⟩ : Q.Pt) ∈ A)).foldl
    (fun m i => m ||| (1 <<< i)) 0, ?_, ?_⟩
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Bool.eq_false_iff, Ne, testBit_foldl]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filter, List.mem_range]
    exact fun h => absurd h.1 (by omega)
  · ext x
    rw [mem_maskSet, testBit_foldl]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    exact ⟨fun h => h.2.2, fun h => ⟨x.2, x.2, h⟩⟩

theorem mem_ups {m : Nat} : m ∈ Q.ups ↔ m < 2 ^ Q.n ∧ Q.isUp m = true := by
  simp [FinPO.ups, List.mem_filter, List.mem_range]

theorem mem_pairE (D : Nat → Nat → Bool) (a b : Nat) (φ : PLLFormula) :
    φ ∈ pairE Q D a b ↔ φ = iff' (pe (a &&& b)) ((pe a).and (pe b)) ∨
      φ = iff' (pe (Q.himp a b)) ((pe a).ifThen (pe b)) ∨
      (D a b = true ∧ φ = iff' (pe (a ||| b)) ((pe a).or (pe b))) := by
  unfold pairE
  cases h : D a b <;> simp

/-! The order on the points is passed as an instance `inst`, and every `≤` and
`IsUpperSet` on `Q.Pt` below names it: on the subtype `Q.Pt` of `ℕ`, a bare `≤`
would find the order of `ℕ` (`Subtype.le`) before the instance. -/

variable [inst : PartialOrder Q.Pt]

theorem isUp_iff (hle : ∀ i j : Q.Pt, inst.le i j ↔ Q.le i.1 j.1 = true) (m : Nat) :
    Q.isUp m = true ↔ @IsUpperSet Q.Pt inst.toLE (Q.maskSet m) := by
  simp only [FinPO.isUp, List.all_eq_true, List.mem_range, bimp3, IsUpperSet, mem_maskSet, hle,
    mem]
  constructor
  · intro H x y hxy hx
    exact H x.1 x.2 y.1 y.2 hx hxy
  · intro H i hi j hj h1 h2
    exact @H ⟨i, hi⟩ ⟨j, hj⟩ h2 h1

theorem maskSet_himp (hle : ∀ i j : Q.Pt, inst.le i j ↔ Q.le i.1 j.1 = true) (a b : Nat) :
    Q.maskSet (Q.himp a b) = Undec.himp (Q.maskSet a) (Q.maskSet b) := by
  ext x
  simp only [mem_maskSet, Undec.himp, Set.mem_setOf_eq, testBit_himp, hle]
  constructor
  · rintro ⟨-, H⟩ q hq ha
    exact H q.1 q.2 hq ha
  · intro H
    exact ⟨x.2, fun k hk h1 h2 => H ⟨k, hk⟩ h1 h2⟩

end Dict

/-! ## 3. Transfer of forcing between two valuations on one frame -/

/-- The worlds of the Medvedev frame on `V` that force `φ` under `v` are those
that force `ψ` under `v'`. -/
def FEq {V : Type} {v v' : String → Set (Set V)} (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a)
    (hv' : ∀ a D E, E ⊆ D → D ∈ v' a → E ∈ v' a) (φ ψ : PLLFormula) : Prop :=
  ∀ E : World V, (medvedevModel V v hv).force E φ ↔ (medvedevModel V v' hv').force E ψ

section FEq

variable {V : Type} {v v' : String → Set (Set V)}
  {hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a} {hv' : ∀ a D E, E ⊆ D → D ∈ v' a → E ∈ v' a}
  {φ φ' ψ ψ' : PLLFormula}

theorem feq_and (h1 : FEq hv hv' φ φ') (h2 : FEq hv hv' ψ ψ') :
    FEq hv hv' (φ.and ψ) (φ'.and ψ') :=
  fun E => and_congr (h1 E) (h2 E)

theorem feq_or (h1 : FEq hv hv' φ φ') (h2 : FEq hv hv' ψ ψ') :
    FEq hv hv' (φ.or ψ) (φ'.or ψ') :=
  fun E => or_congr (h1 E) (h2 E)

theorem feq_ifThen (h1 : FEq hv hv' φ φ') (h2 : FEq hv hv' ψ ψ') :
    FEq hv hv' (φ.ifThen ψ) (φ'.ifThen ψ') :=
  fun _ => forall_congr' fun F => imp_congr_right fun _ => imp_congr (h1 F) (h2 F)

theorem feq_false : FEq hv hv' .falsePLL .falsePLL := fun _ => Iff.rfl

theorem feq_iff' (h1 : FEq hv hv' φ φ') (h2 : FEq hv hv' ψ ψ') :
    FEq hv hv' (iff' φ ψ) (iff' φ' ψ') :=
  feq_and (feq_ifThen h1 h2) (feq_ifThen h2 h1)

/-- Two conjunctions whose clauses match each other, both ways. -/
theorem feq_conjAll {l1 l2 : List PLLFormula}
    (h1 : ∀ φ ∈ l1, ∃ ψ ∈ l2, FEq hv hv' φ ψ) (h2 : ∀ ψ ∈ l2, ∃ φ ∈ l1, FEq hv hv' φ ψ) :
    FEq hv hv' (conjAll l1) (conjAll l2) := by
  intro E
  rw [force_conjAll, force_conjAll]
  constructor
  · intro H ψ hψ
    obtain ⟨φ, hφ, he⟩ := h2 ψ hψ
    exact (he E).1 (H φ hφ)
  · intro H φ hφ
    obtain ⟨ψ, hψ, he⟩ := h1 φ hφ
    exact (he E).2 (H ψ hψ)

end FEq

theorem mem_flat2 {α β : Type} {l : List α} {f : α → α → List β} {x : β} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hx : x ∈ f a b) (pre : List β) :
    x ∈ pre ++ l.flatMap fun a => l.flatMap fun b => f a b :=
  List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, hx⟩⟩))

/-! ## 4. `canonE` and `canon` are forced at the same worlds -/

/-- The atoms `pe m` under `v` and `pa (maskSet m)` under `v'` agree, for the
masks below `2 ^ Q.n`. -/
def HC (Q : FinPO) {V : Type} (v v' : String → Set (Set V)) : Prop :=
  ∀ m < 2 ^ Q.n, ∀ S : Set V,
    S ∈ v ("u" ++ Nat.repr m) ↔ S ∈ v' (atomName "u" (setIdx (Q.maskSet m)))

section Corr

variable (Q : FinPO) {V : Type} {v v' : String → Set (Set V)}
  {hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a} {hv' : ∀ a D E, E ⊆ D → D ∈ v' a → E ∈ v' a}

theorem feq_pe (hc : HC Q v v') {m : Nat} (hm : m < 2 ^ Q.n) {A : Set Q.Pt}
    (hA : Q.maskSet m = A) : FEq hv hv' (pe m) (pa A) := by
  subst hA
  exact fun E => hc m hm E.1

theorem feq_clause_and (hc : HC Q v v') {a b : Nat} (ha : a < 2 ^ Q.n) (hb : b < 2 ^ Q.n) :
    FEq hv hv' (iff' (pe (a &&& b)) ((pe a).and (pe b)))
      (iff' (pa (Q.maskSet a ∩ Q.maskSet b)) ((pa (Q.maskSet a)).and (pa (Q.maskSet b)))) :=
  feq_iff' (feq_pe Q hc (Nat.and_lt_two_pow a hb) (maskSet_and Q a b))
    (feq_and (feq_pe Q hc ha rfl) (feq_pe Q hc hb rfl))

theorem feq_clause_or (hc : HC Q v v') {a b : Nat} (ha : a < 2 ^ Q.n) (hb : b < 2 ^ Q.n) :
    FEq hv hv' (iff' (pe (a ||| b)) ((pe a).or (pe b)))
      (iff' (pa (Q.maskSet a ∪ Q.maskSet b)) ((pa (Q.maskSet a)).or (pa (Q.maskSet b)))) :=
  feq_iff' (feq_pe Q hc (Nat.or_lt_two_pow ha hb) (maskSet_or Q a b))
    (feq_or (feq_pe Q hc ha rfl) (feq_pe Q hc hb rfl))

variable [inst : PartialOrder Q.Pt]

theorem feq_clause_himp (hle : ∀ i j : Q.Pt, inst.le i j ↔ Q.le i.1 j.1 = true)
    (hc : HC Q v v') {a b : Nat} (ha : a < 2 ^ Q.n) (hb : b < 2 ^ Q.n) :
    FEq hv hv' (iff' (pe (Q.himp a b)) ((pe a).ifThen (pe b)))
      (iff' (pa (Undec.himp (Q.maskSet a) (Q.maskSet b)))
        ((pa (Q.maskSet a)).ifThen (pa (Q.maskSet b)))) :=
  feq_iff' (feq_pe Q hc (himp_lt Q a b) (maskSet_himp Q hle a b))
    (feq_ifThen (feq_pe Q hc ha rfl) (feq_pe Q hc hb rfl))

/-- `ΔE(Q, D)` and `Δ(Q.Pt, decodeD D)` are forced at the same worlds. -/
theorem feq_Delta (hle : ∀ i j : Q.Pt, inst.le i j ↔ Q.le i.1 j.1 = true)
    (hc : HC Q v v') (D : Nat → Nat → Bool) :
    FEq hv hv' (DeltaE Q D) (Delta Q.Pt (Q.decodeD D)) := by
  unfold DeltaE Delta
  apply feq_conjAll
  · intro φ hφ
    rcases List.mem_append.1 hφ with hφ | hφ
    · rcases List.mem_cons.1 hφ with rfl | hφ
      · exact ⟨notPLL (pa (∅ : Set Q.Pt)), List.mem_append.2 (.inl (List.mem_cons_self ..)),
          feq_ifThen (feq_pe Q hc (Nat.two_pow_pos _) (maskSet_zero Q)) feq_false⟩
      · rcases List.mem_cons.1 hφ with rfl | hφ
        · exact ⟨pa (Set.univ : Set Q.Pt),
            List.mem_append.2 (.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
            feq_pe Q hc (full_lt Q) (maskSet_full Q)⟩
        · cases hφ
    · obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
      obtain ⟨b, hb, hφ⟩ := List.mem_flatMap.1 hφ
      obtain ⟨ha1, ha2⟩ := (mem_ups Q).1 ha
      obtain ⟨hb1, hb2⟩ := (mem_ups Q).1 hb
      have hA : Q.maskSet a ∈ upsets Q.Pt := mem_upsets.2 ((isUp_iff Q hle a).1 ha2)
      have hB : Q.maskSet b ∈ upsets Q.Pt := mem_upsets.2 ((isUp_iff Q hle b).1 hb2)
      rcases (mem_pairE Q D a b φ).1 hφ with rfl | rfl | ⟨hab, rfl⟩
      · exact ⟨_, mem_flat2 hA hB ((mem_pairClauses _ _ _ _).2 (.inl rfl)) _,
          feq_clause_and Q hc ha1 hb1⟩
      · exact ⟨_, mem_flat2 hA hB ((mem_pairClauses _ _ _ _).2 (.inr (.inl rfl))) _,
          feq_clause_himp Q hle hc ha1 hb1⟩
      · exact ⟨_, mem_flat2 hA hB ((mem_pairClauses _ _ _ _).2
            (.inr (.inr ⟨⟨a, b, ha1, hb1, hab, rfl, rfl⟩, rfl⟩))) _,
          feq_clause_or Q hc ha1 hb1⟩
  · intro ψ hψ
    rcases List.mem_append.1 hψ with hψ | hψ
    · rcases List.mem_cons.1 hψ with rfl | hψ
      · exact ⟨(pe 0).ifThen .falsePLL, List.mem_append.2 (.inl (List.mem_cons_self ..)),
          feq_ifThen (feq_pe Q hc (Nat.two_pow_pos _) (maskSet_zero Q)) feq_false⟩
      · rcases List.mem_cons.1 hψ with rfl | hψ
        · exact ⟨pe Q.full,
            List.mem_append.2 (.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
            feq_pe Q hc (full_lt Q) (maskSet_full Q)⟩
        · cases hψ
    · obtain ⟨A, hA, hψ⟩ := List.mem_flatMap.1 hψ
      obtain ⟨B, hB, hψ⟩ := List.mem_flatMap.1 hψ
      have hA' := mem_upsets.1 hA
      have hB' := mem_upsets.1 hB
      rcases (mem_pairClauses _ A B ψ).1 hψ with rfl | rfl | ⟨⟨a, b, ha, hb, hab, rfl, rfl⟩, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := exists_mask Q A
        obtain ⟨b, hb, rfl⟩ := exists_mask Q B
        exact ⟨_, mem_flat2 ((mem_ups Q).2 ⟨ha, (isUp_iff Q hle a).2 hA'⟩)
          ((mem_ups Q).2 ⟨hb, (isUp_iff Q hle b).2 hB'⟩) ((mem_pairE Q D a b _).2 (.inl rfl)) _,
          feq_clause_and Q hc ha hb⟩
      · obtain ⟨a, ha, rfl⟩ := exists_mask Q A
        obtain ⟨b, hb, rfl⟩ := exists_mask Q B
        exact ⟨_, mem_flat2 ((mem_ups Q).2 ⟨ha, (isUp_iff Q hle a).2 hA'⟩)
          ((mem_ups Q).2 ⟨hb, (isUp_iff Q hle b).2 hB'⟩)
          ((mem_pairE Q D a b _).2 (.inr (.inl rfl))) _,
          feq_clause_himp Q hle hc ha hb⟩
      · exact ⟨_, mem_flat2 ((mem_ups Q).2 ⟨ha, (isUp_iff Q hle a).2 hA'⟩)
          ((mem_ups Q).2 ⟨hb, (isUp_iff Q hle b).2 hB'⟩)
          ((mem_pairE Q D a b _).2 (.inr (.inr ⟨hab, rfl⟩))) _,
          feq_clause_or Q hc ha hb⟩

/-- `canonE Q r D` and `canon Q.Pt r' (decodeD D)` are forced at the same worlds. -/
theorem feq_canon (hle : ∀ i j : Q.Pt, inst.le i j ↔ Q.le i.1 j.1 = true)
    (hc : HC Q v v') {r : Nat} (hr : r < Q.n) (D : Nat → Nat → Bool) :
    FEq hv hv' (canonE Q r D) (canon Q.Pt ⟨r, hr⟩ (Q.decodeD D)) :=
  feq_ifThen (feq_Delta Q hle hc D) (feq_pe Q hc (opr_lt Q hr) (maskSet_opr Q hr))

/-! ## 5. M1 -/

/-- The two canonical formulas are valid together: a valuation for either
gives one for the other, with `HC`. -/
theorem kripke_iff (hle : ∀ i j : Q.Pt, inst.le i j ↔ Q.le i.1 j.1 = true)
    {r : Nat} (hr : r < Q.n) (D : Nat → Nat → Bool) :
    KripkeValid (canonE Q r D) ↔ KripkeValid (canon Q.Pt ⟨r, hr⟩ (Q.decodeD D)) := by
  constructor
  · intro hE n v' hv' w
    let v : String → Set (Set (Fin n)) := fun s =>
      {S | ∀ m, s = "u" ++ Nat.repr m → S ∈ v' (atomName "u" (setIdx (Q.maskSet m)))}
    have hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a :=
      fun _ D E hED hD m hm => hv' _ D E hED (hD m hm)
    have hc : HC Q v v' := by
      intro m _ S
      constructor
      · intro hS
        exact hS m rfl
      · intro hS m' hm'
        obtain rfl := pe_name_inj hm'
        exact hS
    exact (feq_canon Q (hv := hv) (hv' := hv') hle hc hr D w).1 (hE n v hv w)
  · intro hC n v hv w
    let v' : String → Set (Set (Fin n)) := fun s =>
      {S | ∀ m < 2 ^ Q.n, s = atomName "u" (setIdx (Q.maskSet m)) → S ∈ v ("u" ++ Nat.repr m)}
    have hv' : ∀ a D E, E ⊆ D → D ∈ v' a → E ∈ v' a :=
      fun _ D E hED hD m hm he => hv _ D E hED (hD m hm he)
    have hc : HC Q v v' := by
      intro m hm S
      constructor
      · intro hS m' hm' he
        have h1 : pa (Q.maskSet m) = pa (Q.maskSet m') := congrArg PLLFormula.prop he
        obtain rfl : m = m' := maskSet_inj Q hm hm' (pa_inj h1)
        exact hS
      · intro hS
        exact hS m hm rfl
    exact (feq_canon Q (hv := hv) (hv' := hv') hle hc hr D w).2 (hC n v' hv' w)

end Corr

/-- **M1**: U1 for the computed canonical formula. -/
theorem canonECriterion : CanonECriterion := by
  intro Q h r hr hroot D hD
  letI : PartialOrder Q.Pt := Q.po h
  have hle : ∀ i j : Q.Pt, (Q.po h).le i j ↔ Q.le i.1 j.1 = true := fun _ _ => Iff.rfl
  rw [kripke_iff Q hle hr D]
  refine canonCriterion Q.Pt ⟨r, hr⟩ (fun q => hroot q.1 q.2) (Q.decodeD D) ?_
  rintro U W ⟨a, b, -, -, hab, rfl, rfl⟩
  exact ⟨(isUp_iff Q hle a).1 (hD a b hab).1, (isUp_iff Q hle b).1 (hD a b hab).2.1⟩

end PLLND.PST.Eff.Canon

#axioms_within PLLND.PST.Eff.Canon.canonECriterion [propext, Classical.choice, Quot.sound]
