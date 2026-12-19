import LaxLogic.PLL.Semantics.CircuitFrames
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The logic of all circuits is finitely axiomatised and decidable

* `cirD_iff`: `CirD ∅ φ ↔ UnboundedValid φ`, soundness and completeness.
* `unboundedValid_iff_frames`: a formula is valid iff one of the finitely many
  `∨`-free formulas in its normal form is true in all frames on its atoms.
* `decUnboundedValid`: the resulting decision procedure.
-/

open PLLFormula

namespace PLLND.Circuits

/-! ## 1. Every frame comes from a circuit -/

/-- Every constant `q` is the statement `q = 1`. -/
abbrev pos : Reading String := fun q => (q, true)

/-- `X` is the set of signals that are 1 in `U` at time `t`. -/
def StateAt (U : Exec String) (t : Nat) (X : Finset String) : Prop :=
  ∀ a, a ∈ X ↔ U a t = true

theorem StateAt.unique {U : Exec String} {t : Nat} {X Y : Finset String}
    (h : StateAt U t X) (h' : StateAt U t Y) : X = Y :=
  Finset.ext fun a => (h a).trans (h' a).symm

/-- What the executions `𝒟` must do to represent the frame `(𝒞, ℰ)`. -/
structure Represents (𝒟 : Set (Exec String)) (𝒞 ℰ : Finset (Finset String)) : Prop where
  inv : TimeInvariant 𝒟
  state : ∀ U ∈ 𝒟, ∀ t, ∃ X ∈ 𝒞, StateAt U t X
  up : ∀ U ∈ 𝒟, ∀ s t X Y, s ≤ t → StateAt U s X → StateAt U t Y → X ⊆ Y
  visits : ∀ U ∈ 𝒟, ∀ s X Y, StateAt U s X → Y ∈ 𝒞 → X ⊆ Y → ∃ t, s ≤ t ∧ StateAt U t Y
  stays : ∀ U ∈ 𝒟, ∀ s N X Y, StateAt U s X → StateAt U (s + N) X → Y ∈ ℰ → X ⊆ Y →
    ∃ t, s ≤ t ∧ StateAt U t Y ∧ StateAt U (t + N) Y
  leaves : ∀ U ∈ 𝒟, ∀ X ∈ 𝒞, (∀ N, ∃ t, StateAt U t X ∧ StateAt U (t + N) X) →
    ∀ Y ∈ 𝒞, X ⊆ Y → Y = X
  short : ∀ U ∈ 𝒟, ∀ X ∈ 𝒞, X ∉ ℰ → ∀ t, StateAt U t X → StateAt U (t + 1) X →
    ∀ Y ∈ 𝒞, X ⊆ Y → Y = X
  all_run : ∀ X ∈ 𝒞, ∃ U ∈ 𝒟, StateAt U 0 X
  all_wait : ∀ X ∈ ℰ, ∀ N, ∃ U ∈ 𝒟, StateAt U 0 X ∧ StateAt U N X

section Represent
variable {𝒟 : Set (Exec String)} {𝒞 ℰ : Finset (Finset String)}

/-- At time `s` some execution in `E` is in state `X`. -/
def Runs (E : Set (Exec String)) (s : Nat) (X : Finset String) : Prop :=
  ∃ U ∈ E, StateAt U s X

/-- At time `s` executions in `E` are in state `X` and stay there for arbitrarily
long. -/
def Waits (E : Set (Exec String)) (s : Nat) (X : Finset String) : Prop :=
  ∀ N, ∃ U ∈ E, StateAt U s X ∧ StateAt U (s + N) X

theorem StateAt.shift_iff {U : Exec String} {d t : Nat} {X : Finset String} :
    StateAt (shift U d) t X ↔ StateAt U (t + d) X := Iff.rfl

theorem tr_max (hF : IsFrame 𝒞 ℰ) {Z : Finset String} (hZ : Z ∈ 𝒞) (hm : ∀ Y ∈ 𝒞, Z ⊆ Y → Y = Z) (φ : PLLFormula) :
    Tr 𝒞 ℰ φ true Z ↔ Tr 𝒞 ℰ φ false Z := by
  induction φ with
  | prop p => exact Iff.rfl
  | falsePLL => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | or φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | ifThen φ ψ ihφ ihψ =>
      refine ⟨fun h => ⟨h.1, fun _ Y hY hZY hφ => ?_⟩, fun h => ⟨h.1, fun h => Bool.noConfusion h⟩⟩
      obtain rfl := hm Y (hF.2 hY) hZY
      exact ihψ.1 (h.1 Y hZ (fun _ h => h) (ihφ.2 hφ))
  | somehow φ ih =>
      constructor
      · rintro (⟨_, Y, hY, hZY, h⟩ | ⟨h, _⟩)
        · obtain rfl := hm Y hY hZY
          exact .inr ⟨rfl, ih.1 h⟩
        · cases h
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · cases h
        · exact .inl ⟨rfl, Z, hZ, fun _ h => h, ih.2 h⟩

theorem Waits.later (R : Represents 𝒟 𝒞 ℰ) {E : Set (Exec String)} (hE𝒟 : E ⊆ 𝒟) {s t : Nat}
    (hst : s ≤ t) {X : Finset String} (h : Waits E s X) : Waits E t X := by
  intro N
  obtain ⟨U, hU, h₁, h₂⟩ := h (t - s + N)
  have h₂ : StateAt U (t + N) X := by rwa [show t + N = s + (t - s + N) by omega]
  obtain ⟨Y, _, hY⟩ := R.state U (hE𝒟 hU) t
  obtain rfl : Y = X := (R.up U (hE𝒟 hU) _ _ _ _ (Nat.le_add_right _ _) hY h₂).antisymm
    (R.up U (hE𝒟 hU) _ _ _ _ hst h₁ hY)
  exact ⟨U, hU, hY, h₂⟩

theorem Runs.earlier {E : Set (Exec String)} (hE : TimeInvariant E) {s t : Nat} (hst : s ≤ t)
    {X : Finset String} (h : Runs E t X) : Runs E s X := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨shift U (t - s), hE U hU _, by
    rw [StateAt.shift_iff, show s + (t - s) = t by omega]; exact h⟩

theorem Waits.earlier {E : Set (Exec String)} (hE : TimeInvariant E) {s t : Nat} (hst : s ≤ t)
    {X : Finset String} (h : Waits E t X) : Waits E s X := by
  intro N
  obtain ⟨U, hU, h₁, h₂⟩ := h N
  refine ⟨shift U (t - s), hE U hU _, ?_, ?_⟩
  · rw [StateAt.shift_iff, show s + (t - s) = t by omega]; exact h₁
  · rw [StateAt.shift_iff, show s + N + (t - s) = t + N by omega]; exact h₂

/-- After a bounded time, every execution in `E` has reached the last state, or a
state in which `E` waits. -/
theorem settle (R : Represents 𝒟 𝒞 ℰ) {E : Set (Exec String)} (hE : TimeInvariant E)
    (hE𝒟 : E ⊆ 𝒟) (s : Nat) : ∃ t, s ≤ t ∧ ∀ U ∈ E, ∀ X ∈ 𝒞, StateAt U t X →
      (∀ Y ∈ 𝒞, X ⊆ Y → Y = X) ∨ ∃ Z ∈ ℰ, Z ⊆ X ∧ Waits E s Z := by
  classical
  let good : Finset String → Prop := fun Z =>
    (∀ Y ∈ 𝒞, Z ⊆ Y → Y = Z) ∨ (Z ∈ ℰ ∧ Waits E s Z)
  have bound : ∀ Z ∈ 𝒞, ∃ N, ¬ good Z → ∀ U ∈ E, ∀ x, s ≤ x → StateAt U x Z →
      ¬ StateAt U (x + N) Z := by
    intro Z hZ
    by_cases hg : good Z
    · exact ⟨0, fun h => (h hg).elim⟩
    obtain ⟨hmax, hw⟩ := not_or.1 hg
    by_cases hZℰ : Z ∈ ℰ
    · obtain ⟨N, hN⟩ := not_forall.1 fun h => hw ⟨hZℰ, h⟩
      refine ⟨N, fun _ U hU x hx h₁ h₂ => hN ⟨shift U (x - s), hE U hU _, ?_, ?_⟩⟩
      · rw [StateAt.shift_iff, show s + (x - s) = x by omega]; exact h₁
      · rw [StateAt.shift_iff, show s + N + (x - s) = x + N by omega]; exact h₂
    · exact ⟨1, fun _ U hU x _ h₁ h₂ => hmax (R.short U (hE𝒟 hU) Z hZ hZℰ x h₁ h₂)⟩
  choose! N hN using bound
  obtain ⟨B, hB⟩ := (𝒞.image N).exists_le
  obtain ⟨K, hK⟩ := (𝒞.image Finset.card).exists_le
  have hB : ∀ Z ∈ 𝒞, N Z ≤ B := fun Z hZ => hB _ (Finset.mem_image_of_mem _ hZ)
  have hK : ∀ Z ∈ 𝒞, Z.card ≤ K := fun Z hZ => hK _ (Finset.mem_image_of_mem _ hZ)
  have main : ∀ j, ∀ U ∈ E, ∀ X ∈ 𝒞, StateAt U (s + j * B) X →
      (∃ Z ∈ 𝒞, good Z ∧ Z ⊆ X) ∨ j ≤ X.card := by
    intro j
    induction j with
    | zero => exact fun _ _ _ _ _ => .inr (Nat.zero_le _)
    | succ j ih =>
        intro U hU X hX hUX
        obtain ⟨Y, hY, hUY⟩ := R.state U (hE𝒟 hU) (s + j * B)
        have hle : s + j * B ≤ s + (j + 1) * B := by rw [Nat.succ_mul]; omega
        have hYX := R.up U (hE𝒟 hU) _ _ _ _ hle hUY hUX
        rcases ih U hU Y hY hUY with ⟨Z, hZ, hg, hZY⟩ | hcard
        · exact .inl ⟨Z, hZ, hg, hZY.trans hYX⟩
        · by_cases hg : good Y
          · exact .inl ⟨Y, hY, hg, hYX⟩
          · refine .inr (Nat.lt_of_le_of_lt hcard (Finset.card_lt_card ?_))
            refine hYX.ssubset_of_ne fun e => ?_
            subst e
            -- `Y` would last for `B ≥ N Y` steps
            obtain ⟨Z, _, hZ⟩ := R.state U (hE𝒟 hU) (s + j * B + N Y)
            have hb := hB Y hY
            have h₁ := R.up U (hE𝒟 hU) _ _ _ _ (Nat.le_add_right _ _) hUY hZ
            have h₂ := R.up U (hE𝒟 hU) _ _ _ _ (by rw [Nat.succ_mul]; omega) hZ hUX
            exact hN Y hY hg U hU _ (Nat.le_add_right _ _) hUY (h₂.antisymm h₁ ▸ hZ)
  refine ⟨s + (K + 1) * B, Nat.le_add_right _ _, fun U hU X hX hUX => ?_⟩
  rcases main _ U hU X hX hUX with ⟨Z, hZ, hmax | hw, hZX⟩ | hcard
  · obtain rfl := hmax X hX hZX
    exact .inl hmax
  · exact .inr ⟨Z, hw.1, hZX, hw.2⟩
  · exact absurd (hK X hX) (Nat.not_le.2 hcard)

/-- Forcing in a circuit that represents a frame is truth at the worlds of the
frame that the set of executions meets. -/
theorem force_iff_tr (hF : IsFrame 𝒞 ℰ) (R : Represents 𝒟 𝒞 ℰ) (A : PLLFormula) : OrFree A →
    ∀ (E : Set (Exec String)) (hE : TimeInvariant E), E ⊆ 𝒟 → ∀ s,
      ((UM pos).force (wd pos E hE s) A ↔
        (∀ X ∈ 𝒞, Runs E s X → Tr 𝒞 ℰ A true X) ∧
        (∀ X ∈ ℰ, Waits E s X → Tr 𝒞 ℰ A false X)) := by
  have wr : ∀ {E : Set (Exec String)} {s X}, Waits E s X → Runs E s X := fun h =>
    (h 0).elim fun U hU => ⟨U, hU.1, hU.2.1⟩
  induction A with
  | prop p =>
      intro _ E hE hE𝒟 s
      constructor
      · intro h
        have : ∀ X, Runs E s X → p ∈ X := fun X ⟨U, hU, hX⟩ =>
          (hX p).2 (h U hU s (Nat.le_refl _))
        exact ⟨fun X _ hX => this X hX, fun X _ hX => this X (wr hX)⟩
      · rintro ⟨h, _⟩ U hU x hx
        obtain ⟨X, hX, hUX⟩ := R.state U (hE𝒟 hU) s
        obtain ⟨Y, _, hUY⟩ := R.state U (hE𝒟 hU) x
        exact (hUY p).1 (R.up U (hE𝒟 hU) _ _ _ _ hx hUX hUY (h X hX ⟨U, hU, hUX⟩))
  | falsePLL =>
      intro _ E hE hE𝒟 s
      constructor
      · intro h
        have h : E = ∅ := h
        subst h
        exact ⟨fun X _ ⟨_, hU, _⟩ => hU.elim, fun X _ hX => (wr hX).elim fun _ hU => hU.1.elim⟩
      · rintro ⟨h, _⟩
        refine Set.eq_empty_of_forall_notMem fun U hU => ?_
        obtain ⟨X, hX, hUX⟩ := R.state U (hE𝒟 hU) s
        exact h X hX ⟨U, hU, hUX⟩
  | and φ ψ ihφ ihψ =>
      intro hA E hE hE𝒟 s
      refine (and_congr (ihφ hA.1 E hE hE𝒟 s) (ihψ hA.2 E hE hE𝒟 s)).trans ?_
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun X hX h => ⟨h₁.1 X hX h, h₂.1 X hX h⟩,
          fun X hX h => ⟨h₁.2 X hX h, h₂.2 X hX h⟩⟩,
        fun h => ⟨⟨fun X hX hr => (h.1 X hX hr).1, fun X hX hr => (h.2 X hX hr).1⟩,
          fun X hX hr => (h.1 X hX hr).2, fun X hX hr => (h.2 X hX hr).2⟩⟩
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA E hE hE𝒟 s
      constructor
      · intro h
        have run : ∀ X, Runs E s X → ∀ Y ∈ 𝒞, X ⊆ Y → Tr 𝒞 ℰ φ true Y → Tr 𝒞 ℰ ψ true Y := by
          rintro X ⟨U, hU, hUX⟩ Y hY hXY hφ
          obtain ⟨t, hst, hUY⟩ := R.visits U (hE𝒟 hU) s X Y hUX hY hXY
          have hO : orbit U ⊆ E := orbit_subset hE hU
          have above : ∀ Z, Runs (orbit U) t Z → Y ⊆ Z := by
            rintro Z ⟨_, ⟨d, rfl⟩, hZ⟩
            exact R.up U (hE𝒟 hU) _ _ _ _ (Nat.le_add_right t d) hUY hZ
          have hφ' := (ihφ hA.1 (orbit U) (orbit_inv U) (hO.trans hE𝒟) t).2
            ⟨fun Z hZ hr => Tr.mono hF φ (above Z hr) hZ id hφ, fun Z hZ hw => by
              refine (tr_max hF (hF.2 hZ) (R.leaves U (hE𝒟 hU) Z (hF.2 hZ) fun N => ?_) φ).1
                (Tr.mono hF φ (above Z (wr hw)) (hF.2 hZ) id hφ)
              obtain ⟨_, ⟨d, rfl⟩, h₁, h₂⟩ := hw N
              exact ⟨t + d, h₁, by
                rw [show t + d + N = t + N + d by omega]; exact h₂⟩⟩
          exact ((ihψ hA.2 _ _ (hO.trans hE𝒟) t).1
            (h (wd pos (orbit U) (orbit_inv U) t) ⟨hO, hst⟩ hφ')).1 Y hY ⟨U, mem_orbit U, hUY⟩
        refine ⟨fun X _ hr => ⟨run X hr, fun h => Bool.noConfusion h⟩,
          fun X _ hw => ⟨run X (wr hw), fun _ Y hY hXY hφ => ?_⟩⟩
        -- the executions of `E` that have reached `Y`
        let G : Set (Exec String) := {U | U ∈ E ∧ ∀ Z, StateAt U s Z → Y ⊆ Z}
        have hG : TimeInvariant G := fun U hU d => ⟨hE U hU.1 d, fun Z hZ => by
          obtain ⟨Z', _, hZ'⟩ := R.state U (hE𝒟 hU.1) s
          exact (hU.2 Z' hZ').trans
            (R.up U (hE𝒟 hU.1) _ _ _ _ (Nat.le_add_right s d) hZ' hZ)⟩
        have hGE : G ⊆ E := fun _ h => h.1
        have above : ∀ Z, Runs G s Z → Y ⊆ Z := fun Z ⟨U, hU, hZ⟩ => hU.2 Z hZ
        have hφ' := (ihφ hA.1 G hG (hGE.trans hE𝒟) s).2
          ⟨fun Z hZ hr => Tr.mono hF φ (above Z hr) hZ (fun h => Bool.noConfusion h) hφ,
           fun Z hZ hw => Tr.mono hF φ (above Z (wr hw)) (hF.2 hZ) id hφ⟩
        refine ((ihψ hA.2 _ _ (hGE.trans hE𝒟) s).1
          (h (wd pos G hG s) ⟨hGE, Nat.le_refl _⟩ hφ')).2 Y hY fun N => ?_
        obtain ⟨U, hU, h₁, h₂⟩ := hw N
        obtain ⟨t, hst, h₃, h₄⟩ := R.stays U (hE𝒟 hU) s N X Y h₁ h₂ hY hXY
        refine ⟨shift U (t - s), ⟨hE U hU _, fun Z hZ => ?_⟩, ?_, ?_⟩
        · rw [StateAt.shift_iff, show s + (t - s) = t by omega] at hZ
          rw [h₃.unique hZ]
        · rw [StateAt.shift_iff, show s + (t - s) = t by omega]; exact h₃
        · rw [StateAt.shift_iff, show s + N + (t - s) = t + N by omega]; exact h₄
      · rintro ⟨h₁, h₂⟩ ⟨⟨E', _, hE'⟩, t⟩ ⟨hE'E, hst⟩ hφ
        have hst : s ≤ t := hst
        have hE'E : E' ⊆ E := hE'E
        have hφ := (ihφ hA.1 E' hE' (hE'E.trans hE𝒟) t).1 hφ
        refine (ihψ hA.2 E' hE' (hE'E.trans hE𝒟) t).2 ⟨fun X hX hr => ?_, fun X hX hw => ?_⟩
        · obtain ⟨U, hU, hUX⟩ := hr
          exact (h₁ X hX (Runs.earlier hE hst ⟨U, hE'E hU, hUX⟩)).1 X hX (fun _ h => h)
            (hφ.1 X hX ⟨U, hU, hUX⟩)
        · exact (h₂ X hX (Waits.earlier hE hst fun N =>
            (hw N).elim fun U hU => ⟨U, hE'E hU.1, hU.2⟩)).2 rfl X hX (fun _ h => h) (hφ.2 X hX hw)
  | somehow φ ih =>
      intro hA E hE hE𝒟 s
      rw [somehow_iff]
      constructor
      · rintro ⟨t, hst, h⟩
        have hst : s ≤ t := hst
        have h := (ih hA E hE hE𝒟 t).1 h
        constructor
        · rintro X _ ⟨U, hU, hUX⟩
          obtain ⟨Y, hY, hUY⟩ := R.state U (hE𝒟 hU) t
          exact .inl ⟨rfl, Y, hY, R.up U (hE𝒟 hU) _ _ _ _ hst hUX hUY, h.1 Y hY ⟨U, hU, hUY⟩⟩
        · exact fun X hX hw => .inr ⟨rfl, h.2 X hX (hw.later R hE𝒟 hst)⟩
      · rintro ⟨h₁, h₂⟩
        have h₂ : ∀ X ∈ ℰ, Waits E s X → Tr 𝒞 ℰ φ false X := fun X hX hw => by
          rcases h₂ X hX hw with ⟨h, _⟩ | ⟨_, h⟩
          · cases h
          · exact h
        obtain ⟨t, hst, ht⟩ := settle R hE hE𝒟 s
        refine ⟨t, hst, (ih hA E hE hE𝒟 t).2 ⟨fun X hX hr => ?_, fun X hX hw =>
          h₂ X hX (hw.earlier hE hst)⟩⟩
        obtain ⟨U, hU, hUX⟩ := hr
        rcases ht U hU X hX hUX with hmax | ⟨Z, hZ, hZX, hw⟩
        · rcases h₁ X hX (Runs.earlier hE hst ⟨U, hU, hUX⟩) with ⟨_, Y, hY, hXY, h⟩ | ⟨h, _⟩
          · exact hmax Y hY hXY ▸ h
          · cases h
        · exact Tr.mono hF φ hZX hX (fun h => Bool.noConfusion h) (h₂ Z hZ hw)

end Represent

/-! ### The circuit of a frame -/

section Build
variable (𝒞 ℰ : Finset (Finset String))

/-- The time spent in state `X` by the `n`-th execution. -/
def gap (n : Nat) (X : Finset String) : Nat := if X ∈ ℰ then n + 1 else 1

/-- The time at which the `n`-th execution enters state `X`. -/
def start (n : Nat) (X : Finset String) : Nat := ∑ Y ∈ 𝒞.filter (· ⊂ X), gap ℰ n Y

/-- The `n`-th execution. -/
def frameExec (n : Nat) : Exec String := fun a t =>
  decide (∃ X ∈ 𝒞, a ∈ X ∧ start 𝒞 ℰ n X ≤ t)

/-- The circuit of the frame. -/
def frameCircuit : Set (Exec String) := {U | ∃ n, U ∈ orbit (frameExec 𝒞 ℰ n)}

variable {𝒞 ℰ}

theorem gap_pos (n X) : 1 ≤ gap ℰ n X := by unfold gap; split <;> omega

theorem start_add {n : Nat} {X Y : Finset String} (hX : X ∈ 𝒞) (hXY : X ⊂ Y) :
    start 𝒞 ℰ n X + gap ℰ n X ≤ start 𝒞 ℰ n Y := by
  classical
  have hn : X ∉ 𝒞.filter (· ⊂ X) := fun h => (Finset.mem_filter.1 h).2.ne rfl
  rw [start, Nat.add_comm, ← Finset.sum_insert hn]
  refine Finset.sum_le_sum_of_subset fun Z hZ => ?_
  rcases Finset.mem_insert.1 hZ with rfl | hZ
  · exact Finset.mem_filter.2 ⟨hX, hXY⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hZ
    exact Finset.mem_filter.2 ⟨h₁, h₂.trans hXY⟩

theorem stateAt_iff (hc : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ⊆ Y ∨ Y ⊆ X) (hne : 𝒞.Nonempty) (n t : Nat) :
    (∃ X ∈ 𝒞, StateAt (frameExec 𝒞 ℰ n) t X) ∧
    ∀ X ∈ 𝒞, StateAt (frameExec 𝒞 ℰ n) t X ↔
      start 𝒞 ℰ n X ≤ t ∧ ∀ Y ∈ 𝒞, X ⊂ Y → t < start 𝒞 ℰ n Y := by
  classical
  have back : ∀ X ∈ 𝒞, (start 𝒞 ℰ n X ≤ t ∧ ∀ Y ∈ 𝒞, X ⊂ Y → t < start 𝒞 ℰ n Y) →
      StateAt (frameExec 𝒞 ℰ n) t X := by
    rintro X hX ⟨h₁, h₂⟩ a
    refine ⟨fun ha => decide_eq_true ⟨X, hX, ha, h₁⟩, fun h => ?_⟩
    obtain ⟨Y, hY, haY, hYt⟩ := of_decide_eq_true h
    rcases hc X hX Y hY with h | h
    · by_cases e : X = Y
      · exact e ▸ haY
      · exact absurd (h₂ Y hY (h.ssubset_of_ne e)) (Nat.not_lt.2 hYt)
    · exact h haY
  have ex : ∃ X ∈ 𝒞, start 𝒞 ℰ n X ≤ t ∧ ∀ Y ∈ 𝒞, X ⊂ Y → t < start 𝒞 ℰ n Y := by
    obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image 𝒞 Finset.card hne
    have h0 : start 𝒞 ℰ n B = 0 := by
      rw [start, Finset.filter_eq_empty_iff.2, Finset.sum_empty]
      exact fun Y hY h => absurd (hmin Y hY) (Nat.not_le.2 (Finset.card_lt_card h))
    obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image (𝒞.filter fun X => start 𝒞 ℰ n X ≤ t)
      Finset.card ⟨B, Finset.mem_filter.2 ⟨hB, by rw [h0]; exact Nat.zero_le _⟩⟩
    obtain ⟨hX, hXt⟩ := Finset.mem_filter.1 hX
    refine ⟨X, hX, hXt, fun Y hY hXY => ?_⟩
    by_contra h
    exact absurd (hmax Y (Finset.mem_filter.2 ⟨hY, Nat.not_lt.1 h⟩))
      (Nat.not_le.2 (Finset.card_lt_card hXY))
  obtain ⟨Z, hZ, hZt⟩ := ex
  refine ⟨⟨Z, hZ, back Z hZ hZt⟩, fun X hX => ⟨fun h => ?_, back X hX⟩⟩
  rw [h.unique (back Z hZ hZt)]; exact hZt

/-- An execution leaves a state that is not the last after its gap. -/
theorem stay_lt (hc : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ⊆ Y ∨ Y ⊆ X) (hne : 𝒞.Nonempty) {n s N : Nat}
    {X Y : Finset String} (hX : X ∈ 𝒞) (hY : Y ∈ 𝒞) (hXY : X ⊂ Y)
    (h₁ : StateAt (frameExec 𝒞 ℰ n) s X) (h₂ : StateAt (frameExec 𝒞 ℰ n) (s + N) X) :
    N < gap ℰ n X := by
  classical
  -- the next state
  obtain ⟨Z, hZ, hmin⟩ := Finset.exists_min_image (𝒞.filter (X ⊂ ·)) Finset.card
    ⟨Y, Finset.mem_filter.2 ⟨hY, hXY⟩⟩
  obtain ⟨hZ, hXZ⟩ := Finset.mem_filter.1 hZ
  have hn : X ∉ 𝒞.filter (· ⊂ X) := fun h => (Finset.mem_filter.1 h).2.ne rfl
  have e : start 𝒞 ℰ n Z = start 𝒞 ℰ n X + gap ℰ n X := by
    rw [start, start, Nat.add_comm, ← Finset.sum_insert hn]
    refine Finset.sum_congr (Finset.ext fun W => ?_) fun _ _ => rfl
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hW, hWZ⟩
      rcases hc W hW X hX with h | h
      · by_cases h' : W = X
        · exact .inl h'
        · exact .inr ⟨hW, h.ssubset_of_ne h'⟩
      · by_cases h' : X = W
        · exact .inl h'.symm
        · exact absurd (hmin W (Finset.mem_filter.2 ⟨hW, h.ssubset_of_ne h'⟩))
            (Nat.not_le.2 (Finset.card_lt_card hWZ))
    · rintro (rfl | ⟨hW, h⟩)
      · exact ⟨hX, hXZ⟩
      · exact ⟨hW, h.trans hXZ⟩
  have h₁ := (((stateAt_iff hc hne n s).2 X hX).1 h₁).1
  have h₂ := (((stateAt_iff hc hne n (s + N)).2 X hX).1 h₂).2 Z hZ hXZ
  omega

theorem frameCircuit_represents (hF : IsFrame 𝒞 ℰ) (hne : 𝒞.Nonempty) :
    Represents (frameCircuit 𝒞 ℰ) 𝒞 ℰ := by
  classical
  have hc := hF.1
  have iff := fun n t => stateAt_iff (ℰ := ℰ) hc hne n t
  have stay := fun {n s N X Y} => stay_lt (𝒞 := 𝒞) (ℰ := ℰ) hc hne (n := n) (s := s) (N := N)
    (X := X) (Y := Y)
  have mem : ∀ {n t X}, StateAt (frameExec 𝒞 ℰ n) t X → X ∈ 𝒞 := fun {n t X} h => by
    obtain ⟨Y, hY, h'⟩ := (iff n t).1; exact h.unique h' ▸ hY
  have at_start : ∀ {n X N}, X ∈ 𝒞 → N < gap ℰ n X →
      StateAt (frameExec 𝒞 ℰ n) (start 𝒞 ℰ n X + N) X := fun {n X N} hX hN =>
    ((iff n _).2 X hX).2 ⟨Nat.le_add_right _ _, fun Y _ hXY => by
      have := start_add (ℰ := ℰ) (n := n) hX hXY; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro U ⟨n, hU⟩ d; exact ⟨n, orbit_inv _ U hU d⟩
  · rintro _ ⟨n, d, rfl⟩ t; exact (iff n (t + d)).1
  · rintro _ ⟨n, d, rfl⟩ s t X Y hst hX hY
    have hX' := mem hX; have hY' := mem hY
    by_contra hcon
    have hYX : Y ⊂ X := ((hc X hX' Y hY').resolve_left hcon).ssubset_of_ne
      fun e => hcon (e ▸ fun _ h => h)
    have h₁ := (((iff n _).2 X hX').1 hX).1
    have h₂ := (((iff n _).2 Y hY').1 hY).2 X hX' hYX
    omega
  · rintro _ ⟨n, d, rfl⟩ s X Y hX hY hXY
    by_cases e : X = Y
    · exact ⟨s, Nat.le_refl _, e ▸ hX⟩
    · have h := (((iff n _).2 X (mem hX)).1 hX).2 Y hY (hXY.ssubset_of_ne e)
      have h' : StateAt (frameExec 𝒞 ℰ n) (start 𝒞 ℰ n Y + 0) Y := at_start hY (gap_pos n Y)
      refine ⟨start 𝒞 ℰ n Y - d, by omega, ?_⟩
      rw [StateAt.shift_iff, show start 𝒞 ℰ n Y - d + d = start 𝒞 ℰ n Y + 0 by omega]
      exact h'
  · rintro _ ⟨n, d, rfl⟩ s N X Y h₁ h₂ hY hXY
    by_cases e : X = Y
    · exact ⟨s, Nat.le_refl _, e ▸ h₁, e ▸ h₂⟩
    · have hss := hXY.ssubset_of_ne e
      have hlt := stay (mem h₁) (hF.2 hY) hss h₁
        (by rw [StateAt.shift_iff] at h₂; rwa [show s + d + N = s + N + d by omega])
      have hN : N < gap ℰ n Y := by
        have : gap ℰ n X ≤ n + 1 := by unfold gap; split <;> omega
        rw [gap, if_pos hY]; omega
      have h := (((iff n _).2 X (mem h₁)).1 h₁).2 Y (hF.2 hY) hss
      refine ⟨start 𝒞 ℰ n Y - d, by omega, ?_, ?_⟩
      · rw [StateAt.shift_iff, show start 𝒞 ℰ n Y - d + d = start 𝒞 ℰ n Y + 0 by omega]
        exact at_start (hF.2 hY) (gap_pos n Y)
      · rw [StateAt.shift_iff, show start 𝒞 ℰ n Y - d + N + d = start 𝒞 ℰ n Y + N by omega]
        exact at_start (hF.2 hY) hN
  · rintro _ ⟨n, d, rfl⟩ X hX h Y hY hXY
    by_contra hcon
    obtain ⟨t, h₁, h₂⟩ := h (gap ℰ n X)
    rw [StateAt.shift_iff] at h₁ h₂
    exact Nat.lt_irrefl _ (stay hX hY (hXY.ssubset_of_ne (Ne.symm hcon)) h₁
      (by rwa [show t + d + gap ℰ n X = t + gap ℰ n X + d by omega]))
  · rintro _ ⟨n, d, rfl⟩ X hX hXℰ t h₁ h₂ Y hY hXY
    by_contra hcon
    rw [StateAt.shift_iff] at h₁ h₂
    have := stay hX hY (hXY.ssubset_of_ne (Ne.symm hcon)) h₁
      (N := 1) (by rwa [show t + d + 1 = t + 1 + d by omega])
    rw [gap, if_neg hXℰ] at this
    exact Nat.lt_irrefl _ this
  · intro X hX
    refine ⟨shift (frameExec 𝒞 ℰ 0) (start 𝒞 ℰ 0 X), ⟨0, _, rfl⟩, ?_⟩
    rw [StateAt.shift_iff, Nat.zero_add]
    exact at_start (N := 0) hX (gap_pos 0 X)
  · intro X hX N
    refine ⟨shift (frameExec 𝒞 ℰ N) (start 𝒞 ℰ N X), ⟨N, _, rfl⟩, ?_, ?_⟩
    · rw [StateAt.shift_iff, Nat.zero_add]
      exact at_start (N := 0) (hF.2 hX) (gap_pos N X)
    · rw [StateAt.shift_iff, Nat.add_comm]
      exact at_start (hF.2 hX) (by rw [gap, if_pos hX]; omega)

end Build

/-- An `∨`-free formula that holds in the circuit of all executions is true in
all frames. -/
theorem trueIn_of_force {A : PLLFormula} (hA : OrFree A)
    (h : (UM pos).force (wd pos Set.univ univ_invariant 0) A)
    {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) : TrueIn 𝒞 ℰ A := by
  by_cases hne : 𝒞.Nonempty
  · have R := frameCircuit_represents hF hne
    have h := (force_iff_tr hF R A hA _ R.inv (fun _ h => h) 0).1
      ((UM pos).force_hered (w := wd pos Set.univ univ_invariant 0)
        ⟨fun _ _ => trivial, Nat.le_refl _⟩ h)
    exact ⟨fun X hX => h.1 X hX (R.all_run X hX), fun X hX => h.2 X hX fun N => by
      simpa using R.all_wait X hX N⟩
  · have e := Finset.not_nonempty_iff_eq_empty.1 hne
    subst e
    exact ⟨fun X hX => absurd hX (Finset.notMem_empty X),
      fun X hX => absurd (hF.2 hX) (Finset.notMem_empty X)⟩

/-! ## 2. Normal form: a finite disjunction of `∨`-free formulas -/

/-- All conjunctions of `α ⊃ g α`, `α ∈ αs`, for functions `g` into `βs`. -/
def choices : List PLLFormula → List PLLFormula → List PLLFormula
  | [], _ => [.ifThen .falsePLL .falsePLL]
  | α :: αs, βs => βs.flatMap fun β => (choices αs βs).map fun γ => .and (.ifThen α β) γ

/-- The disjuncts of the normal form. -/
def nf : PLLFormula → List PLLFormula
  | .prop p => [.prop p]
  | .falsePLL => [.falsePLL]
  | .and φ ψ => (nf φ).flatMap fun α => (nf ψ).map fun β => .and α β
  | .or φ ψ => nf φ ++ nf ψ
  | .ifThen φ ψ => choices (nf φ) (nf ψ)
  | .somehow φ => (nf φ).map .somehow

theorem mem_choices {αs βs : List PLLFormula} {α γ} :
    γ ∈ choices (α :: αs) βs ↔ ∃ β ∈ βs, ∃ γ' ∈ choices αs βs, .and (.ifThen α β) γ' = γ := by
  simp only [choices, List.mem_flatMap, List.mem_map]

theorem nf_ne : ∀ φ, nf φ ≠ []
  | .prop _ => List.cons_ne_nil _ _
  | .falsePLL => List.cons_ne_nil _ _
  | .and φ ψ => by
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (nf_ne φ)
      obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (nf_ne ψ)
      exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)
  | .or φ ψ => fun h => nf_ne φ (List.append_eq_nil_iff.1 h).1
  | .ifThen φ ψ => by
      obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (nf_ne ψ)
      have : ∀ αs, ∃ γ, γ ∈ choices αs (nf ψ) := by
        intro αs
        induction αs with
        | nil => exact ⟨_, List.mem_singleton.2 rfl⟩
        | cons α αs ih =>
            obtain ⟨γ, hγ⟩ := ih
            exact ⟨_, mem_choices.2 ⟨β, hβ, γ, hγ, rfl⟩⟩
      exact List.ne_nil_of_mem (this _).choose_spec
  | .somehow φ => fun h => nf_ne φ (List.map_eq_nil_iff.1 h)

theorem choices_orFree {βs : List PLLFormula} (hβ : ∀ β ∈ βs, OrFree β) :
    ∀ αs : List PLLFormula, (∀ α ∈ αs, OrFree α) → ∀ γ ∈ choices αs βs, OrFree γ
  | [], _, γ, h => by rw [List.mem_singleton.1 h]; exact ⟨trivial, trivial⟩
  | α :: αs, hα, γ, h => by
      obtain ⟨β, hβ', γ', hγ', rfl⟩ := mem_choices.1 h
      exact ⟨⟨hα α (List.mem_cons_self ..), hβ β hβ'⟩,
        choices_orFree hβ αs (fun α h => hα α (List.mem_cons_of_mem _ h)) γ' hγ'⟩

theorem nf_orFree : ∀ φ, ∀ α ∈ nf φ, OrFree α
  | .prop _, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .falsePLL, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .and φ ψ, _, h => by
      obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 h
      exact ⟨nf_orFree φ α hα, nf_orFree ψ β hβ⟩
  | .or φ ψ, α, h => (List.mem_append.1 h).elim (nf_orFree φ α) (nf_orFree ψ α)
  | .ifThen φ ψ, γ, h => choices_orFree (nf_orFree ψ) _ (nf_orFree φ) γ h
  | .somehow φ, _, h => by
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 h
      exact nf_orFree φ α hα

theorem choices_atoms {βs : List PLLFormula} : ∀ αs : List PLLFormula, ∀ γ ∈ choices αs βs,
    ∀ p ∈ atoms γ, (∃ α ∈ αs, p ∈ atoms α) ∨ ∃ β ∈ βs, p ∈ atoms β
  | [], γ, h, p, hp => by rw [List.mem_singleton.1 h] at hp; exact (List.not_mem_nil hp).elim
  | α :: αs, γ, h, p, hp => by
      obtain ⟨β, hβ, γ', hγ', rfl⟩ := mem_choices.1 h
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · exact .inl ⟨α, List.mem_cons_self .., hp⟩
        · exact .inr ⟨β, hβ, hp⟩
      · exact (choices_atoms αs γ' hγ' p hp).imp_left
          fun ⟨α, h, hp⟩ => ⟨α, List.mem_cons_of_mem _ h, hp⟩

theorem nf_atoms : ∀ φ, ∀ α ∈ nf φ, ∀ p ∈ atoms α, p ∈ atoms φ
  | .prop _, _, h, _, hp => by rw [List.mem_singleton.1 h] at hp; exact hp
  | .falsePLL, _, h, _, hp => by rw [List.mem_singleton.1 h] at hp; exact hp
  | .and φ ψ, _, h, p, hp => by
      obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 h
      exact List.mem_append.2 ((List.mem_append.1 hp).imp (nf_atoms φ α hα p) (nf_atoms ψ β hβ p))
  | .or φ ψ, α, h, p, hp => List.mem_append.2 ((List.mem_append.1 h).imp
      (fun h => nf_atoms φ α h p hp) fun h => nf_atoms ψ α h p hp)
  | .ifThen φ ψ, γ, h, p, hp => List.mem_append.2 ((choices_atoms _ γ h p hp).imp
      (fun ⟨α, hα, hp⟩ => nf_atoms φ α hα p hp) fun ⟨β, hβ, hp⟩ => nf_atoms ψ β hβ p hp)
  | .somehow φ, _, h, p, hp => by
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 h
      exact nf_atoms φ α hα p hp

/-- `β₁ ∨ (β₂ ∨ … ∨ ⊥)`. -/
def bigOr : List PLLFormula → PLLFormula
  | [] => .falsePLL
  | β :: βs => .or β (bigOr βs)

namespace CirD
variable {Γ : Set PLLFormula} {A B χ φ : PLLFormula}

theorem or_left (h : CirD Γ A) : CirD Γ (.or A B) := nd₁ (.orIntro1 (.iden (by simp))) h
theorem or_right (h : CirD Γ B) : CirD Γ (.or A B) := nd₁ (.orIntro2 (.iden (by simp))) h

theorem or_elim (h : CirD Γ (.or A B)) (h₁ : CirD (insert A Γ) χ) (h₂ : CirD (insert B Γ) χ) :
    CirD Γ χ := by
  refine nd (Δ := [.or A B, .ifThen A χ, .ifThen B χ])
    (.orElim (φ := A) (ψ := B) (.iden (by simp))
      (.impElim (φ := A) (.iden (by simp)) (.iden (by simp)))
      (.impElim (φ := B) (.iden (by simp)) (.iden (by simp)))) ?_
  intro ξ hξ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
  rcases hξ with rfl | rfl | rfl
  · exact h
  · exact ded h₁
  · exact ded h₂

theorem bigOr_intro : ∀ {l : List PLLFormula}, A ∈ l → CirD Γ A → CirD Γ (bigOr l)
  | _ :: _, h, h' => (List.mem_cons.1 h).elim (fun e => e ▸ or_left h')
      fun h => or_right (bigOr_intro h h')

theorem bigOr_elim : ∀ {l : List PLLFormula} {Γ : Set PLLFormula}, CirD Γ (bigOr l) →
    (∀ A ∈ l, CirD (insert A Γ) χ) → CirD Γ χ
  | [], _, h, _ => exfalso h
  | A :: l, _, h, h' => or_elim h (h' A (List.mem_cons_self ..))
      (bigOr_elim (l := l) self fun B hB => mono
        (Set.insert_subset_insert (Set.subset_insert _ _)) (h' B (List.mem_cons_of_mem _ hB)))

/-- `α ⊃ β₁ ∨ … ∨ βₙ` gives some `α ⊃ βᵢ`, for `∨`-free `α`. -/
theorem split_bigOr (hA : OrFree A) {l : List PLLFormula} (hne : l ≠ [])
    (h : CirD Γ (.ifThen A (bigOr l))) (h' : ∀ B ∈ l, CirD (insert (.ifThen A B) Γ) χ) :
    CirD Γ χ := by
  have main : ∀ (l : List PLLFormula) (Γ : Set PLLFormula), CirD Γ (.ifThen A (bigOr l)) →
      (∀ B ∈ l, CirD (insert (.ifThen A B) Γ) χ) →
      CirD (insert (.ifThen A .falsePLL) Γ) χ → CirD Γ χ := by
    intro l
    induction l with
    | nil => exact fun Γ h _ h₀ => cut h h₀
    | cons B l ih =>
        intro Γ h h' h₀
        refine or_elim ((ax (.split B (bigOr l) hA)).mp h) (h' B (List.mem_cons_self ..)) ?_
        exact ih _ self (fun C hC => mono (Set.insert_subset_insert (Set.subset_insert _ _))
          (h' C (List.mem_cons_of_mem _ hC)))
          (mono (Set.insert_subset_insert (Set.subset_insert _ _)) h₀)
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ hne
  refine main l Γ h h' (cut (A := .ifThen A B) (ded (exfalso (self.wk.mp self))) ?_)
  exact mono (Set.insert_subset_insert (Set.subset_insert _ _)) (h' B hB)

end CirD

/-- Choosing a disjunct for every `α`. -/
theorem choices_elim {βs : List PLLFormula} (hne : βs ≠ []) {χ : PLLFormula} :
    ∀ (αs : List PLLFormula) {Γ : Set PLLFormula}, (∀ α ∈ αs, OrFree α) →
      (∀ α ∈ αs, CirD Γ (.ifThen α (bigOr βs))) →
      (∀ γ ∈ choices αs βs, CirD (insert γ Γ) χ) → CirD Γ χ
  | [], _, _, _, h => .cut (.ded .self) (h _ (List.mem_singleton.2 rfl))
  | α :: αs, Γ, hα, hΓ, h => by
      refine CirD.split_bigOr (hα α (List.mem_cons_self ..)) hne (hΓ α (List.mem_cons_self ..))
        fun β hβ => ?_
      refine choices_elim hne αs (fun α h => hα α (List.mem_cons_of_mem _ h))
        (fun α h => (hΓ α (List.mem_cons_of_mem _ h)).wk) fun γ hγ => ?_
      refine .cut (A := .and (.ifThen α β) γ) (.and_intro CirD.self.wk .self) ?_
      exact (h _ (mem_choices.2 ⟨β, hβ, γ, hγ, rfl⟩)).mono
        (Set.insert_subset_insert ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))

theorem choices_apply {βs : List PLLFormula} : ∀ (αs : List PLLFormula), ∀ γ ∈ choices αs βs,
    ∀ α ∈ αs, ∃ β ∈ βs, ∀ Γ, CirD Γ γ → CirD Γ (.ifThen α β)
  | α' :: αs, _, h, α, hα => by
      obtain ⟨β, hβ, γ', hγ', rfl⟩ := mem_choices.1 h
      rcases List.mem_cons.1 hα with rfl | hα
      · exact ⟨β, hβ, fun _ h => h.and_left⟩
      · obtain ⟨β', hβ', h'⟩ := choices_apply αs γ' hγ' α hα
        exact ⟨β', hβ', fun Γ h => h' Γ h.and_right⟩

/-- `φ` and the disjunction of its normal form derive each other. -/
theorem nf_equiv (φ : PLLFormula) : ∀ Γ : Set PLLFormula,
    (CirD Γ φ → CirD Γ (bigOr (nf φ))) ∧ ∀ α ∈ nf φ, CirD Γ α → CirD Γ φ := by
  induction φ with
  | prop p => exact fun Γ => ⟨fun h => h.or_left, fun α hα h => List.mem_singleton.1 hα ▸ h⟩
  | falsePLL => exact fun Γ => ⟨fun h => h.or_left, fun α hα h => List.mem_singleton.1 hα ▸ h⟩
  | and φ ψ ihφ ihψ =>
      intro Γ
      constructor
      · intro h
        refine ((ihφ Γ).1 h.and_left).bigOr_elim fun α hα => ?_
        refine ((ihψ _).1 h.and_right.wk).bigOr_elim fun β hβ => ?_
        exact .bigOr_intro (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)
          (.and_intro CirD.self.wk .self)
      · intro γ hγ h
        obtain ⟨α, hα, hγ⟩ := List.mem_flatMap.1 hγ
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
        exact .and_intro ((ihφ Γ).2 α hα h.and_left) ((ihψ Γ).2 β hβ h.and_right)
  | or φ ψ ihφ ihψ =>
      intro Γ
      constructor
      · intro h
        refine h.or_elim ?_ ?_
        · exact ((ihφ _).1 .self).bigOr_elim fun α hα =>
            .bigOr_intro (List.mem_append_left _ hα) .self
        · exact ((ihψ _).1 .self).bigOr_elim fun α hα =>
            .bigOr_intro (List.mem_append_right _ hα) .self
      · intro α hα h
        rcases List.mem_append.1 hα with hα | hα
        · exact ((ihφ Γ).2 α hα h).or_left
        · exact ((ihψ Γ).2 α hα h).or_right
  | ifThen φ ψ ihφ ihψ =>
      intro Γ
      constructor
      · intro h
        refine choices_elim (nf_ne ψ) (nf φ) (nf_orFree φ)
          (fun α hα => .ded ((ihψ _).1 (h.wk.mp ((ihφ _).2 α hα .self)))) fun γ hγ => ?_
        exact .bigOr_intro hγ .self
      · intro γ hγ h
        refine .ded (((ihφ _).1 .self).bigOr_elim fun α hα => ?_)
        obtain ⟨β, hβ, h'⟩ := choices_apply _ γ hγ α hα
        exact (ihψ _).2 β hβ ((h' _ h.wk.wk).mp .self)
  | somehow φ ih =>
      intro Γ
      constructor
      · intro h
        have main : ∀ (l : List PLLFormula) (Γ : Set PLLFormula), CirD Γ (.somehow (bigOr l)) →
            CirD Γ (bigOr (l.map .somehow)) := by
          intro l
          induction l with
          | nil => exact fun _ h => h.noFail
          | cons α l ih =>
              intro Γ h
              show CirD Γ (.or (.somehow α) (bigOr (l.map .somehow)))
              exact ((CirD.ax (.orDist α (bigOr l))).mp h).or_elim (CirD.or_left .self)
                (CirD.or_right (ih _ .self))
        exact main _ Γ (h.bind (.lax ((ih _).1 .self)))
      · intro γ hγ h
        obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hγ
        exact h.bind (.lax ((ih _).2 α hα .self))

/-! ## 3. Completeness and decidability -/

/-- Soundness with hypotheses. -/
theorem cirD_force {S : Type} {lit : Reading S} {Γ : Set PLLFormula} {φ : PLLFormula}
    (h : CirD Γ φ) (w : (UM lit).W) (hw : ∀ χ ∈ Γ, (UM lit).force w χ) :
    (UM lit).force w φ := by
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := h
  exact soundness p (UM lit) w fun χ hχ => (hΔ χ hχ).elim (hw χ) fun h => cax_sound h w

theorem force_bigOr {S : Type} {lit : Reading S} {w : (UM lit).W} (hw : w.1.1.Nonempty) :
    ∀ {l : List PLLFormula}, (UM lit).force w (bigOr l) → ∃ α ∈ l, (UM lit).force w α
  | [], h => (hw.ne_empty h).elim
  | _ :: _, h => h.elim (fun h => ⟨_, List.mem_cons_self .., h⟩) fun h =>
      (force_bigOr hw h).elim fun α hα => ⟨α, List.mem_cons_of_mem _ hα.1, hα.2⟩

/-- A formula that holds in the circuit of all executions, with independent
signals, has a derivable disjunct. -/
theorem exists_derivable {φ : PLLFormula}
    (h : (UM pos).force (wd pos Set.univ univ_invariant 0) φ) {𝒱 : Finset String}
    (h𝒱 : Over 𝒱 φ) : ∃ α ∈ nf φ, (∀ 𝒞 ℰ, IsFrame 𝒞 ℰ → TrueIn 𝒞 ℰ α) ∧ CirD ∅ α := by
  have h' := cirD_force ((nf_equiv φ {φ}).1 (.hyp rfl)) _ fun χ hχ => by
    rw [Set.mem_singleton_iff.1 hχ]; exact h
  obtain ⟨α, hα, h'⟩ := force_bigOr (w := wd pos Set.univ univ_invariant 0) ⟨fun _ _ => true, trivial⟩ h'
  have hT : ∀ 𝒞 ℰ, IsFrame 𝒞 ℰ → TrueIn 𝒞 ℰ α := fun _ _ hF =>
    trueIn_of_force (nf_orFree φ α hα) h' hF
  exact ⟨α, hα, hT, cirD_of_frames (nf_orFree φ α hα) (fun p hp => h𝒱 p (nf_atoms φ α hα p hp))
    fun 𝒞 _ ℰ _ hF => hT 𝒞 ℰ hF⟩

/-- **Soundness and completeness.**  The theorems of `CirD` are the formulas valid
in all circuits. -/
theorem cirD_iff (φ : PLLFormula) : CirD ∅ φ ↔ UnboundedValid φ := by
  refine ⟨cirD_sound, fun h => ?_⟩
  obtain ⟨α, hα, _, h'⟩ := exists_derivable (𝒱 := (atoms φ).toFinset)
    ((unboundedValid_iff φ).1 h _ pos Set.univ _) fun p hp => List.mem_toFinset.2 hp
  exact (nf_equiv φ ∅).2 α hα h'

/-- One circuit decides: that of all executions, with independent signals. -/
theorem unboundedValid_iff_universal (φ : PLLFormula) :
    UnboundedValid φ ↔ ∃ d : LSol φ, ∀ V : Exec String, LSolves pos φ d V := by
  refine ⟨fun h => h String pos, fun ⟨d, hd⟩ => ?_⟩
  obtain ⟨α, hα, _, h'⟩ := exists_derivable (φ := φ) (𝒱 := (atoms φ).toFinset)
    ((wd_force φ _ _).2 ⟨d, fun V _ => hd _⟩) fun p hp => List.mem_toFinset.2 hp
  exact (cirD_iff φ).1 ((nf_equiv φ ∅).2 α hα h')

/-- True in all frames on the atoms `𝒱`. -/
def FrameValid (𝒱 : Finset String) (α : PLLFormula) : Prop :=
  ∀ 𝒞 ∈ 𝒱.powerset.powerset, ∀ ℰ ∈ 𝒱.powerset.powerset, IsFrame 𝒞 ℰ → TrueIn 𝒞 ℰ α

instance (𝒱 α) : Decidable (FrameValid 𝒱 α) :=
  inferInstanceAs (Decidable (∀ 𝒞 ∈ _, ∀ ℰ ∈ _, IsFrame 𝒞 ℰ → TrueIn 𝒞 ℰ α))

/-- **Finite frames.**  `φ` is valid in all circuits iff some disjunct of its
normal form is true in all frames on its atoms. -/
theorem unboundedValid_iff_frames {φ : PLLFormula} {𝒱 : Finset String} (h𝒱 : Over 𝒱 φ) :
    UnboundedValid φ ↔ ∃ α ∈ nf φ, FrameValid 𝒱 α := by
  constructor
  · intro h
    obtain ⟨α, hα, hT, _⟩ := exists_derivable ((unboundedValid_iff φ).1 h _ pos Set.univ _) h𝒱
    exact ⟨α, hα, fun 𝒞 _ ℰ _ hF => hT 𝒞 ℰ hF⟩
  · rintro ⟨α, hα, h⟩
    refine (cirD_iff φ).1 ((nf_equiv φ ∅).2 α hα (cirD_of_frames (nf_orFree φ α hα)
      (fun p hp => h𝒱 p (nf_atoms φ α hα p hp)) fun 𝒞 h𝒞 ℰ hℰ => ?_))
    exact h 𝒞 (Finset.mem_powerset.2 h𝒞) ℰ (Finset.mem_powerset.2 hℰ)

/-- **Decidability**, by running through the finite frames. -/
instance decUnboundedValid : DecidablePred UnboundedValid := fun φ =>
  decidable_of_iff (∃ α ∈ nf φ, FrameValid (atoms φ).toFinset α)
    (unboundedValid_iff_frames fun _ hp => List.mem_toFinset.2 hp).symm

instance (φ : PLLFormula) : Decidable (CirD ∅ φ) := decidable_of_iff _ (cirD_iff φ).symm

/-- **Disjunction property.** -/
theorem disjunction_property {φ ψ : PLLFormula} (h : UnboundedValid (.or φ ψ)) :
    UnboundedValid φ ∨ UnboundedValid ψ := by
  obtain ⟨α, hα, _, h'⟩ := exists_derivable (𝒱 := (atoms (.or φ ψ)).toFinset)
    ((unboundedValid_iff _).1 h _ pos Set.univ _) fun p hp => List.mem_toFinset.2 hp
  rcases List.mem_append.1 hα with hα | hα
  · exact .inl ((cirD_iff φ).1 ((nf_equiv φ ∅).2 α hα h'))
  · exact .inr ((cirD_iff ψ).1 ((nf_equiv ψ ∅).2 α hα h'))

/-! ## 4. The decision procedure at work -/

section Examples
private abbrev p : PLLFormula := .prop "p"
private abbrev q : PLLFormula := .prop "q"

/-- info: [true, true, true] -/
#guard_msgs in
#eval [.ifThen (.somehow p) (notPLL (notPLL p)), notPLL (notPLL (std p)),
  .ifThen (.somehow (.or p q)) (.or (.somehow p) (.somehow q))].map
    fun φ => decide (UnboundedValid φ)

/-- info: [false, false, false, false] -/
#guard_msgs in
#eval [.ifThen (.somehow p) p, std p, .or p (notPLL p),
  .or (.ifThen p q) (.ifThen q p)].map fun φ => decide (UnboundedValid φ)

end Examples

end PLLND.Circuits

#axioms_within PLLND.Circuits.force_iff_tr [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.frameCircuit_represents [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.nf_equiv [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.cirD_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.unboundedValid_iff_universal [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.unboundedValid_iff_frames [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.decUnboundedValid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.disjunction_property [propext, Classical.choice, Quot.sound]
