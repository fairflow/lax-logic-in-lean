import LaxLogic.PLL.PST.CutFreeO.Decide
import LaxLogic.PLL.PST.CutFree.Results

/-!
# PST stage 5: a choice-free decision procedure for task 1's calculus (C5)

The construction of `Decide.lean` for the calculus `CutFree.Der` of the
`◯`-free fragment (task 1): bounded backward search `derG`, sound
(`derG_sound`) and complete (`derG_complete`) for `CutFree.Der`, monotone in
the context (`derG_wk`), and stable on the sequents inside the closure
`cl Γ C` after as many steps as there are such sequents (`derG_bound`, with
the counting lemma `Decide.stable`).  The procedure decides `G` on every
sequent, `◯`-free or not; `C5` asks it only on `◯`-free ones.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (dnf sub cl₀ cl linSet orFreeB orFreeB_iff mem_cl₀_root mem_sub_left
  mem_cl_sub mem_cl_dnf mem_cl_lin mem_cl_of_cl₀)
open Decide (Oracle botStep linPair allNonempty orFreeB_false orFreeB_false' bound_list
  append_sub subsets filter_mem_subsets seqs stable)

namespace DecideG

/-- `isIPL`, as a Boolean. -/
def iplB : PLLFormula → Bool
  | .prop _ => true
  | .falsePLL => true
  | .and φ ψ => iplB φ && iplB ψ
  | .or φ ψ => iplB φ && iplB ψ
  | .ifThen φ ψ => iplB φ && iplB ψ
  | .somehow _ => false

theorem and_iff {a b : Bool} {p q : Prop} (ha : a = true ↔ p) (hb : b = true ↔ q) :
    (a && b) = true ↔ p ∧ q :=
  ⟨fun h => ⟨ha.mp (Bool.and_eq_true_iff.mp h).1, hb.mp (Bool.and_eq_true_iff.mp h).2⟩,
    fun h => Bool.and_eq_true_iff.mpr ⟨ha.mpr h.1, hb.mpr h.2⟩⟩

theorem iplB_iff : ∀ φ : PLLFormula, iplB φ = true ↔ isIPL φ
  | .prop _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | .falsePLL => ⟨fun _ => trivial, fun _ => rfl⟩
  | .and φ ψ => and_iff (iplB_iff φ) (iplB_iff ψ)
  | .or φ ψ => and_iff (iplB_iff φ) (iplB_iff ψ)
  | .ifThen φ ψ => and_iff (iplB_iff φ) (iplB_iff ψ)
  | .somehow _ => ⟨fun h => absurd h Bool.false_ne_true, fun h => h.elim⟩

/-! ## 1. One step -/

def rightStep (o : Oracle) (Γ : List PLLFormula) : PLLFormula → Bool
  | .prop a => decide (PLLFormula.prop a ∈ Γ)
  | .and A B => o Γ A && o Γ B
  | .or A B => o Γ A || o Γ B
  | .ifThen A B => o (A :: Γ) B
  | _ => false

def leftStep (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : PLLFormula → Bool
  | .and A B => o (A :: B :: Γ) C
  | .or A B => o (A :: Γ) C && o (B :: Γ) C
  | .ifThen A B => o Γ A && o (B :: Γ) C
  | _ => false

def splitStep (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  Γ.any fun γ => !orFreeB γ && iplB γ && (dnf γ).all fun α => o (α :: Γ) C

def linStep (K : List PLLFormula) (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  CutFree.flatB C && K.any fun α => K.any fun β =>
    CutFree.flatB α && CutFree.flatB β && linPair o Γ C α β

def step (K : List PLLFormula) (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  rightStep o Γ C || botStep Γ || Γ.any (leftStep o Γ C) || splitStep o Γ C || linStep K o Γ C

def derG (K : List PLLFormula) : Nat → Oracle
  | 0, _, _ => false
  | n + 1, Γ, C => derG K n Γ C || step K (derG K n) Γ C

/-! ## 2. Soundness -/

section Sound
variable {K : List PLLFormula} {o : Oracle}
variable (ho : ∀ Γ C, o Γ C = true → Nonempty (CutFree.Der K Γ C))
include ho

theorem rightStep_sound {Γ : List PLLFormula} :
    ∀ {C : PLLFormula}, rightStep o Γ C = true → Nonempty (CutFree.Der K Γ C)
  | .prop a, h => ⟨.ax (of_decide_eq_true h)⟩
  | .falsePLL, h => absurd h Bool.false_ne_true
  | .somehow _, h => absurd h Bool.false_ne_true
  | .and A B, h => by
      simp only [rightStep, Bool.and_eq_true] at h
      obtain ⟨d₁⟩ := ho _ _ h.1
      obtain ⟨d₂⟩ := ho _ _ h.2
      exact ⟨.andR d₁ d₂⟩
  | .or A B, h => by
      simp only [rightStep, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨d⟩ := ho _ _ h
        exact ⟨.orR₁ d⟩
      · obtain ⟨d⟩ := ho _ _ h
        exact ⟨.orR₂ d⟩
  | .ifThen A B, h => by
      simp only [rightStep] at h
      obtain ⟨d⟩ := ho _ _ h
      exact ⟨.impR d⟩

theorem leftStep_sound {Γ : List PLLFormula} {C : PLLFormula} :
    ∀ {x : PLLFormula}, x ∈ Γ → leftStep o Γ C x = true → Nonempty (CutFree.Der K Γ C)
  | .prop _, _, h => absurd h Bool.false_ne_true
  | .falsePLL, _, h => absurd h Bool.false_ne_true
  | .somehow _, _, h => absurd h Bool.false_ne_true
  | .and A B, hx, h => by
      simp only [leftStep] at h
      obtain ⟨d⟩ := ho _ _ h
      exact ⟨.andL hx d⟩
  | .or A B, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h
      obtain ⟨d₁⟩ := ho _ _ h.1
      obtain ⟨d₂⟩ := ho _ _ h.2
      exact ⟨.orL hx d₁ d₂⟩
  | .ifThen A B, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h
      obtain ⟨d₁⟩ := ho _ _ h.1
      obtain ⟨d₂⟩ := ho _ _ h.2
      exact ⟨.impL hx d₁ d₂⟩

theorem step_sound {Γ : List PLLFormula} {C : PLLFormula} (h : step K o Γ C = true) :
    Nonempty (CutFree.Der K Γ C) := by
  simp only [step, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h)
  · exact rightStep_sound ho h
  · exact ⟨.botL (of_decide_eq_true h)⟩
  · obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    exact leftStep_sound ho hx h
  · obtain ⟨γ, hγ, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨d⟩ := allNonempty (β := fun α => CutFree.Der K (α :: Γ) C) (dnf γ)
      fun α hα => ho _ _ (h.2 α hα)
    exact ⟨.split hγ (orFreeB_false h.1.1) ((iplB_iff γ).1 h.1.2) d⟩
  · simp only [linStep, linPair, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hC, α, hα, β, hβ, ⟨fα, fβ⟩, h₁, h₂⟩ := h
    obtain ⟨d₁⟩ := ho _ _ h₁
    obtain ⟨d₂⟩ := ho _ _ h₂
    exact ⟨.lin hα hβ ((CutFree.flatB_iff α).1 fα) ((CutFree.flatB_iff β).1 fβ)
      ((CutFree.flatB_iff C).1 hC) d₁ d₂⟩

end Sound

theorem derG_sound {K : List PLLFormula} :
    ∀ (n : Nat) {Γ : List PLLFormula} {C : PLLFormula},
      derG K n Γ C = true → Nonempty (CutFree.Der K Γ C)
  | 0, _, _, h => absurd h Bool.false_ne_true
  | n + 1, _, _, h => by
      simp only [derG, Bool.or_eq_true] at h
      rcases h with h | h
      · exact derG_sound n h
      · exact step_sound (o := derG K n) (fun _ _ h' => derG_sound n h') h

/-! ## 3. Completeness of the search -/

section Complete
variable {K : List PLLFormula} {o : Oracle} {Γ : List PLLFormula} {C : PLLFormula}

theorem step_of_right (h : rightStep o Γ C = true) : step K o Γ C = true := by
  simp only [step, h, Bool.true_or]

theorem step_of_bot (h : PLLFormula.falsePLL ∈ Γ) : step K o Γ C = true := by
  have h' : botStep Γ = true := decide_eq_true h
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_left {x : PLLFormula} (hx : x ∈ Γ) (h : leftStep o Γ C x = true) :
    step K o Γ C = true := by
  have h' : Γ.any (leftStep o Γ C) = true := List.any_eq_true.2 ⟨x, hx, h⟩
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_split {γ : PLLFormula} (hγ : γ ∈ Γ) (hn : orFreeB γ = false) (hi : isIPL γ)
    (h : ∀ α ∈ dnf γ, o (α :: Γ) C = true) : step K o Γ C = true := by
  have h' : splitStep o Γ C = true := List.any_eq_true.2 ⟨γ, hγ, by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    exact ⟨⟨hn, (iplB_iff γ).2 hi⟩, h⟩⟩
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_lin {α β : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K) (fα : Flat α) (fβ : Flat β)
    (hC : Flat C) (h : linPair o Γ C α β = true) : step K o Γ C = true := by
  have h' : linStep K o Γ C = true := by
    simp only [linStep, Bool.and_eq_true, List.any_eq_true]
    exact ⟨(CutFree.flatB_iff C).2 hC, α, hα, β, hβ,
      ⟨(CutFree.flatB_iff α).2 fα, (CutFree.flatB_iff β).2 fβ⟩, h⟩
  simp only [step, h', Bool.or_true]

theorem derG_of_step {n : Nat} (h : step K (derG K n) Γ C = true) :
    derG K (n + 1) Γ C = true := by
  simp only [derG, h, Bool.or_true]

theorem derG_succ_iff {n : Nat} : derG K (n + 1) Γ C = true ↔
    derG K n Γ C = true ∨ step K (derG K n) Γ C = true := by
  simp only [derG, Bool.or_eq_true]

theorem derG_succ {n : Nat} (h : derG K n Γ C = true) : derG K (n + 1) Γ C = true := by
  simp only [derG, h, Bool.true_or]

theorem derG_mono {m n : Nat} (hmn : m ≤ n) (h : derG K m Γ C = true) :
    derG K n Γ C = true := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact derG_succ ih

end Complete

theorem derG_complete {K : List PLLFormula} :
    ∀ {Γ : List PLLFormula} {C : PLLFormula}, CutFree.Der K Γ C → ∃ n, derG K n Γ C = true
  | _, _, .ax h => ⟨1, derG_of_step (step_of_right (by
      simp only [rightStep]
      exact decide_eq_true h))⟩
  | _, _, .botL h => ⟨1, derG_of_step (step_of_bot h)⟩
  | _, _, .andL h d => by
      obtain ⟨n, hn⟩ := derG_complete d
      exact ⟨n + 1, derG_of_step (step_of_left h (by simp only [leftStep]; exact hn))⟩
  | _, _, .andR d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derG_complete d₁
      obtain ⟨n₂, h₂⟩ := derG_complete d₂
      exact ⟨n₁ + n₂ + 1, derG_of_step (step_of_right (by
        simp only [rightStep, Bool.and_eq_true]
        exact ⟨derG_mono (Nat.le_add_right ..) h₁, derG_mono (Nat.le_add_left ..) h₂⟩))⟩
  | _, _, .orL h d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derG_complete d₁
      obtain ⟨n₂, h₂⟩ := derG_complete d₂
      exact ⟨n₁ + n₂ + 1, derG_of_step (step_of_left h (by
        simp only [leftStep, Bool.and_eq_true]
        exact ⟨derG_mono (Nat.le_add_right ..) h₁, derG_mono (Nat.le_add_left ..) h₂⟩))⟩
  | _, _, .orR₁ d => by
      obtain ⟨n, hn⟩ := derG_complete d
      exact ⟨n + 1, derG_of_step (step_of_right (by
        simp only [rightStep, Bool.or_eq_true]
        exact .inl hn))⟩
  | _, _, .orR₂ d => by
      obtain ⟨n, hn⟩ := derG_complete d
      exact ⟨n + 1, derG_of_step (step_of_right (by
        simp only [rightStep, Bool.or_eq_true]
        exact .inr hn))⟩
  | _, _, .impR d => by
      obtain ⟨n, hn⟩ := derG_complete d
      exact ⟨n + 1, derG_of_step (step_of_right (by simp only [rightStep]; exact hn))⟩
  | _, _, .impL h d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derG_complete d₁
      obtain ⟨n₂, h₂⟩ := derG_complete d₂
      exact ⟨n₁ + n₂ + 1, derG_of_step (step_of_left h (by
        simp only [leftStep, Bool.and_eq_true]
        exact ⟨derG_mono (Nat.le_add_right ..) h₁, derG_mono (Nat.le_add_left ..) h₂⟩))⟩
  | Γ, C, .split (γ := γ) h hγ hγ' d => by
      have ih : ∀ α ∈ dnf γ, ∃ n, derG K n (α :: Γ) C = true :=
        fun α hα => derG_complete (d α hα)
      obtain ⟨n, hn⟩ := bound_list (P := fun α n => derG K n (α :: Γ) C = true)
        (fun _ _ _ hmn h => derG_mono hmn h) _ ih
      exact ⟨n + 1, derG_of_step (step_of_split h (orFreeB_false' hγ) hγ' hn)⟩
  | _, _, .lin hα hβ fα fβ hC d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derG_complete d₁
      obtain ⟨n₂, h₂⟩ := derG_complete d₂
      exact ⟨n₁ + n₂ + 1, derG_of_step (step_of_lin hα hβ fα fβ hC (by
        simp only [linPair, Bool.and_eq_true]
        exact ⟨derG_mono (Nat.le_add_right ..) h₁, derG_mono (Nat.le_add_left ..) h₂⟩))⟩

/-! ## 4. Monotonicity of a step -/

structure Closed (K : List PLLFormula) (U : PLLFormula → Prop) : Prop where
  and_ : ∀ {A B : PLLFormula}, U (.and A B) → U A ∧ U B
  or_ : ∀ {A B : PLLFormula}, U (.or A B) → U A ∧ U B
  imp : ∀ {A B : PLLFormula}, U (.ifThen A B) → U A ∧ U B
  dnf_ : ∀ {φ α : PLLFormula}, U φ → orFreeB φ = false → α ∈ dnf φ → U α
  pair : ∀ {α β : PLLFormula}, α ∈ K → β ∈ K → U (.ifThen α β)

section Mono
variable {K : List PLLFormula} {U : PLLFormula → Prop} {o o' : Oracle}
  {Γ Γ' : List PLLFormula} {C : PLLFormula}
variable (hc : Closed K U) (hL : Decide.Lift U o o' Γ Γ')
include hc hL

theorem rightStep_mono (hΓ : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ {C : PLLFormula}, U C → rightStep o Γ C = true → rightStep o' Γ' C = true
  | .prop a, _, h => decide_eq_true (hΓ _ (of_decide_eq_true h))
  | .falsePLL, _, h => absurd h Bool.false_ne_true
  | .somehow _, _, h => absurd h Bool.false_ne_true
  | .and A B, hC, h => by
      simp only [rightStep, Bool.and_eq_true] at h ⊢
      exact ⟨hL.zero (hc.and_ hC).1 h.1, hL.zero (hc.and_ hC).2 h.2⟩
  | .or A B, hC, h => by
      simp only [rightStep, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact .inl (hL.zero (hc.or_ hC).1 h)
      · exact .inr (hL.zero (hc.or_ hC).2 h)
  | .ifThen A B, hC, h => by
      simp only [rightStep] at h ⊢
      exact hL.one (hc.imp hC).1 (hc.imp hC).2 h

theorem leftStep_mono (hC : U C) :
    ∀ {x : PLLFormula}, U x → leftStep o Γ C x = true → leftStep o' Γ' C x = true
  | .prop _, _, h => absurd h Bool.false_ne_true
  | .falsePLL, _, h => absurd h Bool.false_ne_true
  | .somehow _, _, h => absurd h Bool.false_ne_true
  | .and A B, hx, h => by
      simp only [leftStep] at h ⊢
      exact hL.two (hc.and_ hx).1 (hc.and_ hx).2 hC h
  | .or A B, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h ⊢
      exact ⟨hL.one (hc.or_ hx).1 hC h.1, hL.one (hc.or_ hx).2 hC h.2⟩
  | .ifThen A B, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h ⊢
      exact ⟨hL.zero (hc.imp hx).1 h.1, hL.one (hc.imp hx).2 hC h.2⟩

theorem step_mono (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΓU : ∀ x ∈ Γ, U x) (hC : U C)
    (h : step K o Γ C = true) : step K o' Γ' C = true := by
  simp only [step, Bool.or_eq_true] at h ⊢
  rcases h with ((((h | h) | h) | h) | h)
  · exact .inl (.inl (.inl (.inl (rightStep_mono hc hL hΓ hC h))))
  · exact .inl (.inl (.inl (.inr
      (decide_eq_true (hΓ _ (of_decide_eq_true (p := PLLFormula.falsePLL ∈ Γ) h))))))
  · obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    exact .inl (.inl (.inr (List.any_eq_true.2
      ⟨x, hΓ x hx, leftStep_mono hc hL hC (hΓU x hx) h⟩)))
  · obtain ⟨γ, hγ, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine .inl (.inr (List.any_eq_true.2 ⟨γ, hΓ γ hγ, ?_⟩))
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    exact ⟨h.1, fun α hα => hL.one (hc.dnf_ (hΓU γ hγ) h.1.1 hα) hC (h.2 α hα)⟩
  · simp only [linStep, linPair, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hC', α, hα, β, hβ, hf, h₁, h₂⟩ := h
    refine .inr ?_
    simp only [linStep, linPair, Bool.and_eq_true, List.any_eq_true]
    exact ⟨hC', α, hα, β, hβ, hf, hL.one (hc.pair hα hβ) hC h₁, hL.one (hc.pair hβ hα) hC h₂⟩

end Mono

theorem closedTrue (K : List PLLFormula) : Closed K fun _ => True where
  and_ _ := ⟨trivial, trivial⟩
  or_ _ := ⟨trivial, trivial⟩
  imp _ := ⟨trivial, trivial⟩
  dnf_ _ _ _ := trivial
  pair _ _ := trivial

theorem derG_wk {K : List PLLFormula} :
    ∀ (n : Nat) {Γ Γ' : List PLLFormula} {C : PLLFormula}, (∀ x ∈ Γ, x ∈ Γ') →
      derG K n Γ C = true → derG K n Γ' C = true
  | 0, _, _, _, _, h => absurd h Bool.false_ne_true
  | n + 1, _, _, _, hΓ, h => by
      simp only [derG, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact .inl (derG_wk n hΓ h)
      · exact .inr (step_mono (o := derG K n) (o' := derG K n) (closedTrue K)
          (fun l _ _ _ h' => derG_wk n (append_sub (l := l) hΓ) h') hΓ
          (fun _ _ => trivial) trivial h)

theorem closedCl (Γ₀ : List PLLFormula) (C₀ : PLLFormula) :
    Closed (linSet Γ₀ C₀) (· ∈ cl Γ₀ C₀) where
  and_ {A B} h := ⟨mem_cl_sub h (mem_sub_left (a := A) (b := B)).2.2.1,
    mem_cl_sub h (mem_sub_left (a := A) (b := B)).2.2.2.1⟩
  or_ {A B} h := ⟨mem_cl_sub h (mem_sub_left (a := A) (b := B)).2.2.2.2.1,
    mem_cl_sub h (mem_sub_left (a := A) (b := B)).2.2.2.2.2⟩
  imp {A B} h := ⟨mem_cl_sub h (mem_sub_left (a := A) (b := B)).1,
    mem_cl_sub h (mem_sub_left (a := A) (b := B)).2.1⟩
  dnf_ h hn hα := mem_cl_dnf h (orFreeB_false hn) hα
  pair hα hβ := mem_cl_lin hα hβ

/-! ## 5. Stabilisation and the procedure -/

section Main
variable {K U : List PLLFormula} (hc : Closed K (· ∈ U))
include hc

theorem agree_succ {m : Nat}
    (h : ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derG K (m + 1) Δ G = true →
      derG K m Δ G = true) :
    ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derG K (m + 1 + 1) Δ G = true →
      derG K (m + 1) Δ G = true := by
  intro Δ G hΔ hG h'
  rcases (derG_succ_iff (n := m + 1)).1 h' with h' | h'
  · exact h'
  · refine derG_of_step (step_mono (o := derG K (m + 1)) (o' := derG K m) (Γ := Δ)
      (Γ' := Δ) hc (fun l C' hl hC' h'' => h _ _ ?_ hC' h'') (fun _ hx => hx) hΔ hG h')
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hl y hy
    · exact hΔ y hy

theorem agree_all {k : Nat}
    (h : ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derG K (k + 1) Δ G = true →
      derG K k Δ G = true) :
    ∀ j Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derG K (k + j) Δ G = true →
      derG K k Δ G = true := by
  have hs : ∀ j, ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derG K (k + j + 1) Δ G = true →
      derG K (k + j) Δ G = true := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact agree_succ hc ih
  intro j
  induction j with
  | zero => exact fun _ _ _ _ h' => h'
  | succ j ih => exact fun Δ G hΔ hG h' => ih Δ G hΔ hG (hs j Δ G hΔ hG h')

theorem derG_bound {Δ : List PLLFormula} {G : PLLFormula} (hΔ : ∀ y ∈ Δ, y ∈ U) (hG : G ∈ U)
    {n : Nat} (h : derG K n Δ G = true) : derG K (seqs U).length Δ G = true := by
  let norm : List PLLFormula → List PLLFormula := fun Δ => U.filter fun x => decide (x ∈ Δ)
  have norm_sub : ∀ Δ, (∀ y ∈ Δ, y ∈ U) → ∀ y ∈ Δ, y ∈ norm Δ := fun Δ hΔ y hy =>
    List.mem_filter.2 ⟨hΔ y hy, decide_eq_true hy⟩
  have sub_norm : ∀ Δ, ∀ y ∈ norm Δ, y ∈ Δ := fun Δ y hy =>
    of_decide_eq_true (List.mem_filter.1 hy).2
  obtain ⟨k, hk, hagree⟩ := stable (seqs U) (fun n s => derG K n s.1 s.2)
    (fun _ _ h => derG_succ h)
  have hagreeU : ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derG K (k + 1) Δ G = true →
      derG K k Δ G = true := by
    intro Δ G hΔ hG h
    have hs : (norm Δ, G) ∈ seqs U :=
      List.mem_flatMap.2 ⟨norm Δ, filter_mem_subsets _ U, List.mem_map.2 ⟨G, hG, rfl⟩⟩
    exact derG_wk k (sub_norm Δ) (hagree _ hs (derG_wk (k + 1) (norm_sub Δ hΔ) h))
  rcases Nat.le_total n k with hnk | hkn
  · exact derG_mono (Nat.le_trans hnk hk) h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact derG_mono hk (agree_all hc hagreeU j Δ G hΔ hG h)

end Main

/-- The procedure. -/
def decG (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  derG (linSet Γ C) (seqs (cl Γ C)).length Γ C

/-- **`decG` decides `G`** on every sequent. -/
theorem decG_iff (Γ : List PLLFormula) (C : PLLFormula) : decG Γ C = true ↔ CutFree.G Γ C :=
  ⟨fun h => derG_sound _ h, fun ⟨d⟩ => by
    obtain ⟨n, hn⟩ := derG_complete d
    exact derG_bound (closedCl Γ C)
      (fun _ hx => mem_cl_of_cl₀ (mem_cl₀_root (List.mem_cons_of_mem _ hx)))
      (mem_cl_of_cl₀ (mem_cl₀_root (List.mem_cons_self ..))) hn⟩

/-- **C5 of task 1**, choice-free. -/
theorem c5 : CutFree.C5 := ⟨decG, fun Γ C _ _ => decG_iff Γ C⟩

end DecideG

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Quot.sound]
