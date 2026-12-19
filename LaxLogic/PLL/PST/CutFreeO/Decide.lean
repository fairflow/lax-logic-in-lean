import LaxLogic.PLL.PST.CutFreeO.Results

/-!
# PST stage 5, task 2: a decision procedure for `H` (D5)

`H Γ C` is derivability in the calculus `Der` with the sets
`compSet Γ C`, `boundSet Γ C`.  The procedure is bounded backward search:

* `step o Γ C` holds when some rule instance with conclusion `Γ ⇒ C` has all
  its premisses accepted by the oracle `o`;
* `derN n` iterates `step` `n` times (`derN (n+1) = derN n ∨ step (derN n)`);
* `derN n Γ C` is sound (`derN_sound`), and every derivation is found at some
  `n` (`derN_complete`);
* `derN n` depends only on the members of the context (`derN_wk`), and on the
  sequents inside `clO Γ C` the stages stop growing after at most as many
  steps as there are sequents with context a sublist of `clO Γ C`
  (`stable`, by counting), since every premiss of a sequent inside `clO Γ C`
  is inside `clO Γ C` (`closedClO`, from the closure lemmas of D4).

So `dec Γ C := derN (number of those sequents) Γ C` decides `H` (`d5`).  The
search is not meant to be run: the bound is exponential in `|clO Γ C|`.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (dnf sub cl₀ orFreeB orFreeB_iff mem_cl₀_root mem_sub_left)

namespace Decide

/-! ## 1. One step of backward search -/

/-- An oracle: a Boolean judgement on sequents. -/
abbrev Oracle := List PLLFormula → PLLFormula → Bool

def isLax : PLLFormula → Bool
  | .somehow _ => true
  | _ => false

/-- The right rules, `ax`, and `◯R` in both forms. -/
def rightStep (o : Oracle) (Γ : List PLLFormula) : PLLFormula → Bool
  | .prop a => decide (PLLFormula.prop a ∈ Γ)
  | .falsePLL => false
  | .and A B => o Γ A && o Γ B
  | .or A B => o Γ A || o Γ B
  | .ifThen A B => o (A :: Γ) B
  | .somehow A => o Γ A || (!orFreeB A && (dnf A).any fun α => o Γ (.somehow α))

/-- `⊥L`. -/
def botStep (Γ : List PLLFormula) : Bool := decide (PLLFormula.falsePLL ∈ Γ)

/-- The left rules on one context formula `x`. -/
def leftStep (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : PLLFormula → Bool
  | .and A B => o (A :: B :: Γ) C
  | .or A B => o (A :: Γ) C && o (B :: Γ) C
  | .ifThen A B => o Γ A && o (B :: Γ) C
  | .somehow A => isLax C && o (A :: Γ) C
  | _ => false

/-- *Split*. -/
def splitStep (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  Γ.any fun γ => !orFreeB γ && (dnf γ).all fun α => o (α :: Γ) C

def linPair (o : Oracle) (Γ : List PLLFormula) (C α β : PLLFormula) : Bool :=
  o (.ifThen α β :: Γ) C && o (.ifThen β α :: Γ) C

def delayPair (o : Oracle) (Γ : List PLLFormula) (C α β : PLLFormula) : Bool :=
  o (.ifThen (.somehow α) (.somehow β) :: Γ) C &&
    o (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α) :: Γ) C

/-- *Lin* and *Delay*. -/
def linStep (K : List PLLFormula) (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  orFreeB C && K.any fun α => K.any fun β =>
    CutFree.flatB α && CutFree.flatB β && (linPair o Γ C α β || delayPair o Γ C α β)

/-- *Bounded*. -/
def boundStep (K' : List PLLFormula) (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) :
    Bool :=
  CutFree.flatB C && K'.any fun c => orFreeB c && o (std c :: Γ) C

/-- One step: some rule instance with conclusion `Γ ⇒ C` has its premisses
accepted by `o`. -/
def step (K K' : List PLLFormula) (o : Oracle) (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  rightStep o Γ C || botStep Γ || Γ.any (leftStep o Γ C) || splitStep o Γ C ||
    linStep K o Γ C || boundStep K' o Γ C || o Γ (.somehow .falsePLL)

/-- `n` steps. -/
def derN (K K' : List PLLFormula) : Nat → Oracle
  | 0, _, _ => false
  | n + 1, Γ, C => derN K K' n Γ C || step K K' (derN K K' n) Γ C

/-! ## 2. Soundness -/

section Sound
variable {K K' : List PLLFormula} {o : Oracle}

theorem orFreeB_false {φ : PLLFormula} (h : orFreeB φ = false) : ¬ OrFree φ := fun h' => by
  have e := (orFreeB_iff φ).2 h'
  rw [h] at e
  exact Bool.false_ne_true e

theorem orFreeB_false' {φ : PLLFormula} (h : ¬ OrFree φ) : orFreeB φ = false := by
  cases e : orFreeB φ
  · rfl
  · exact (h ((orFreeB_iff φ).1 e)).elim

/-- A family of nonempty types over a list has a nonempty product (by
decidable equality, without choice). -/
theorem allNonempty {β : PLLFormula → Type} :
    ∀ (l : List PLLFormula), (∀ α ∈ l, Nonempty (β α)) → Nonempty (∀ α, α ∈ l → β α)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, h => by
      obtain ⟨da⟩ := h a (List.mem_cons_self ..)
      obtain ⟨dl⟩ := allNonempty l fun α hα => h α (List.mem_cons_of_mem _ hα)
      exact ⟨fun α hα => if e : α = a then by subst e; exact da
        else dl α ((List.mem_cons.1 hα).resolve_left e)⟩

variable (ho : ∀ Γ C, o Γ C = true → Nonempty (Der K K' Γ C))
include ho

theorem rightStep_sound {Γ : List PLLFormula} :
    ∀ {C : PLLFormula}, rightStep o Γ C = true → Nonempty (Der K K' Γ C)
  | .prop a, h => ⟨.ax (of_decide_eq_true h)⟩
  | .falsePLL, h => absurd h Bool.false_ne_true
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
  | .somehow A, h => by
      simp only [rightStep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_true] at h
      rcases h with h | ⟨hn, α, hα, h⟩
      · obtain ⟨d⟩ := ho _ _ h
        exact ⟨.laxR d⟩
      · obtain ⟨d⟩ := ho _ _ h
        exact ⟨.laxDnf (orFreeB_false hn) hα d⟩

theorem leftStep_sound {Γ : List PLLFormula} {C : PLLFormula} :
    ∀ {x : PLLFormula}, x ∈ Γ → leftStep o Γ C x = true → Nonempty (Der K K' Γ C)
  | .prop _, _, h => absurd h Bool.false_ne_true
  | .falsePLL, _, h => absurd h Bool.false_ne_true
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
  | .somehow A, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h
      obtain ⟨hC, h⟩ := h
      cases C with
      | somehow B =>
          obtain ⟨d⟩ := ho _ _ h
          exact ⟨.laxL hx d⟩
      | _ => exact absurd hC Bool.false_ne_true

theorem step_sound {Γ : List PLLFormula} {C : PLLFormula} (h : step K K' o Γ C = true) :
    Nonempty (Der K K' Γ C) := by
  simp only [step, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · exact rightStep_sound ho h
  · exact ⟨.botL (of_decide_eq_true h)⟩
  · obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    exact leftStep_sound ho hx h
  · obtain ⟨γ, hγ, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨d⟩ := allNonempty (β := fun α => Der K K' (α :: Γ) C) (dnf γ)
      fun α hα => ho _ _ (h.2 α hα)
    exact ⟨.split hγ (orFreeB_false h.1) d⟩
  · simp only [linStep, linPair, delayPair, Bool.and_eq_true, Bool.or_eq_true,
      List.any_eq_true] at h
    obtain ⟨hC, α, hα, β, hβ, ⟨fα, fβ⟩, h⟩ := h
    have fα' := (CutFree.flatB_iff α).1 fα
    have fβ' := (CutFree.flatB_iff β).1 fβ
    have hC' := (orFreeB_iff C).1 hC
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨d₁⟩ := ho _ _ h₁
      obtain ⟨d₂⟩ := ho _ _ h₂
      exact ⟨.lin hα hβ fα' fβ' hC' d₁ d₂⟩
    · obtain ⟨d₁⟩ := ho _ _ h₁
      obtain ⟨d₂⟩ := ho _ _ h₂
      exact ⟨.delay hα hβ fα' fβ' hC' d₁ d₂⟩
  · simp only [boundStep, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hC, c, hc, hc', h⟩ := h
    obtain ⟨d⟩ := ho _ _ h
    exact ⟨.bounded hc ((orFreeB_iff c).1 hc') ((CutFree.flatB_iff C).1 hC) d⟩
  · obtain ⟨d⟩ := ho _ _ h
    exact ⟨.noFail d⟩

end Sound

theorem derN_sound {K K' : List PLLFormula} :
    ∀ (n : Nat) {Γ : List PLLFormula} {C : PLLFormula},
      derN K K' n Γ C = true → Nonempty (Der K K' Γ C)
  | 0, _, _, h => absurd h Bool.false_ne_true
  | n + 1, _, _, h => by
      simp only [derN, Bool.or_eq_true] at h
      rcases h with h | h
      · exact derN_sound n h
      · exact step_sound (o := derN K K' n) (fun _ _ h' => derN_sound n h') h

/-! ## 3. Completeness of the search -/

section Complete
variable {K K' : List PLLFormula} {o : Oracle} {Γ : List PLLFormula} {C : PLLFormula}

theorem step_of_right (h : rightStep o Γ C = true) : step K K' o Γ C = true := by
  simp only [step, h, Bool.true_or]

theorem step_of_bot (h : PLLFormula.falsePLL ∈ Γ) : step K K' o Γ C = true := by
  have h' : botStep Γ = true := decide_eq_true h
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_left {x : PLLFormula} (hx : x ∈ Γ) (h : leftStep o Γ C x = true) :
    step K K' o Γ C = true := by
  have h' : Γ.any (leftStep o Γ C) = true := List.any_eq_true.2 ⟨x, hx, h⟩
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_split {γ : PLLFormula} (hγ : γ ∈ Γ) (hn : orFreeB γ = false)
    (h : ∀ α ∈ dnf γ, o (α :: Γ) C = true) : step K K' o Γ C = true := by
  have h' : splitStep o Γ C = true := List.any_eq_true.2 ⟨γ, hγ, by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    exact ⟨hn, h⟩⟩
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_lin {α β : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K) (fα : Flat α) (fβ : Flat β)
    (hC : OrFree C) (h : linPair o Γ C α β = true ∨ delayPair o Γ C α β = true) :
    step K K' o Γ C = true := by
  have h' : linStep K o Γ C = true := by
    simp only [linStep, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true]
    exact ⟨(orFreeB_iff C).2 hC, α, hα, β, hβ,
      ⟨(CutFree.flatB_iff α).2 fα, (CutFree.flatB_iff β).2 fβ⟩, h⟩
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_bound {c : PLLFormula} (hc : c ∈ K') (hc' : OrFree c) (hC : Flat C)
    (h : o (std c :: Γ) C = true) : step K K' o Γ C = true := by
  have h' : boundStep K' o Γ C = true := by
    simp only [boundStep, Bool.and_eq_true, List.any_eq_true]
    exact ⟨(CutFree.flatB_iff C).2 hC, c, hc, (orFreeB_iff c).2 hc', h⟩
  simp only [step, h', Bool.true_or, Bool.or_true]

theorem step_of_nf (h : o Γ (.somehow .falsePLL) = true) : step K K' o Γ C = true := by
  simp only [step, h, Bool.or_true]

theorem derN_of_step {n : Nat} (h : step K K' (derN K K' n) Γ C = true) :
    derN K K' (n + 1) Γ C = true := by
  simp only [derN, h, Bool.or_true]

theorem derN_succ_iff {n : Nat} : derN K K' (n + 1) Γ C = true ↔
    derN K K' n Γ C = true ∨ step K K' (derN K K' n) Γ C = true := by
  simp only [derN, Bool.or_eq_true]

theorem derN_succ {n : Nat} (h : derN K K' n Γ C = true) : derN K K' (n + 1) Γ C = true := by
  simp only [derN, h, Bool.true_or]

theorem derN_mono {m n : Nat} (hmn : m ≤ n) (h : derN K K' m Γ C = true) :
    derN K K' n Γ C = true := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact derN_succ ih

theorem bound_list {P : PLLFormula → Nat → Prop} (hP : ∀ α m n, m ≤ n → P α m → P α n) :
    ∀ (l : List PLLFormula), (∀ α ∈ l, ∃ n, P α n) → ∃ n, ∀ α ∈ l, P α n
  | [], _ => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, h => by
      obtain ⟨n₁, h₁⟩ := h a (List.mem_cons_self ..)
      obtain ⟨n₂, h₂⟩ := bound_list hP l fun α hα => h α (List.mem_cons_of_mem _ hα)
      refine ⟨n₁ + n₂, fun α hα => ?_⟩
      rcases List.mem_cons.1 hα with rfl | hα
      · exact hP _ _ _ (Nat.le_add_right ..) h₁
      · exact hP _ _ _ (Nat.le_add_left ..) (h₂ α hα)

end Complete

theorem derN_complete {K K' : List PLLFormula} :
    ∀ {Γ : List PLLFormula} {C : PLLFormula}, Der K K' Γ C → ∃ n, derN K K' n Γ C = true
  | _, _, .ax h => ⟨1, derN_of_step (step_of_right (by
      simp only [rightStep]
      exact decide_eq_true h))⟩
  | _, _, .botL h => ⟨1, derN_of_step (step_of_bot h)⟩
  | _, _, .andL h d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_left h (by simp only [leftStep]; exact hn))⟩
  | _, _, .andR d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derN_complete d₁
      obtain ⟨n₂, h₂⟩ := derN_complete d₂
      exact ⟨n₁ + n₂ + 1, derN_of_step (step_of_right (by
        simp only [rightStep, Bool.and_eq_true]
        exact ⟨derN_mono (Nat.le_add_right ..) h₁, derN_mono (Nat.le_add_left ..) h₂⟩))⟩
  | _, _, .orL h d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derN_complete d₁
      obtain ⟨n₂, h₂⟩ := derN_complete d₂
      exact ⟨n₁ + n₂ + 1, derN_of_step (step_of_left h (by
        simp only [leftStep, Bool.and_eq_true]
        exact ⟨derN_mono (Nat.le_add_right ..) h₁, derN_mono (Nat.le_add_left ..) h₂⟩))⟩
  | _, _, .orR₁ d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_right (by
        simp only [rightStep, Bool.or_eq_true]
        exact .inl hn))⟩
  | _, _, .orR₂ d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_right (by
        simp only [rightStep, Bool.or_eq_true]
        exact .inr hn))⟩
  | _, _, .impR d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_right (by simp only [rightStep]; exact hn))⟩
  | _, _, .impL h d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derN_complete d₁
      obtain ⟨n₂, h₂⟩ := derN_complete d₂
      exact ⟨n₁ + n₂ + 1, derN_of_step (step_of_left h (by
        simp only [leftStep, Bool.and_eq_true]
        exact ⟨derN_mono (Nat.le_add_right ..) h₁, derN_mono (Nat.le_add_left ..) h₂⟩))⟩
  | _, _, .laxR d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_right (by
        simp only [rightStep, Bool.or_eq_true]
        exact .inl hn))⟩
  | _, _, .laxL h d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_left h (by
        simp only [leftStep, isLax, Bool.true_and]
        exact hn))⟩
  | _, _, .laxDnf hD hα d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_right (by
        simp only [rightStep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          List.any_eq_true]
        exact .inr ⟨orFreeB_false' hD, _, hα, hn⟩))⟩
  | Γ, C, .split (γ := γ) h hγ d => by
      have ih : ∀ α ∈ dnf γ, ∃ n, derN K K' n (α :: Γ) C = true :=
        fun α hα => derN_complete (d α hα)
      obtain ⟨n, hn⟩ := bound_list (P := fun α n => derN K K' n (α :: Γ) C = true)
        (fun _ _ _ hmn h => derN_mono hmn h) _ ih
      exact ⟨n + 1, derN_of_step (step_of_split h (orFreeB_false' hγ) hn)⟩
  | _, _, .lin hα hβ fα fβ hC d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derN_complete d₁
      obtain ⟨n₂, h₂⟩ := derN_complete d₂
      exact ⟨n₁ + n₂ + 1, derN_of_step (step_of_lin hα hβ fα fβ hC (.inl (by
        simp only [linPair, Bool.and_eq_true]
        exact ⟨derN_mono (Nat.le_add_right ..) h₁, derN_mono (Nat.le_add_left ..) h₂⟩)))⟩
  | _, _, .delay hα hβ fα fβ hC d₁ d₂ => by
      obtain ⟨n₁, h₁⟩ := derN_complete d₁
      obtain ⟨n₂, h₂⟩ := derN_complete d₂
      exact ⟨n₁ + n₂ + 1, derN_of_step (step_of_lin hα hβ fα fβ hC (.inr (by
        simp only [delayPair, Bool.and_eq_true]
        exact ⟨derN_mono (Nat.le_add_right ..) h₁, derN_mono (Nat.le_add_left ..) h₂⟩)))⟩
  | _, _, .bounded hc hc' hα d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_bound hc hc' hα hn)⟩
  | _, _, .noFail d => by
      obtain ⟨n, hn⟩ := derN_complete d
      exact ⟨n + 1, derN_of_step (step_of_nf hn)⟩

/-! ## 4. Monotonicity of a step -/

/-- What a set of formulas `U` must hold so that the premisses of a sequent
inside `U` are inside `U`. -/
structure Closed (K K' : List PLLFormula) (U : PLLFormula → Prop) : Prop where
  and_ : ∀ {A B : PLLFormula}, U (.and A B) → U A ∧ U B
  or_ : ∀ {A B : PLLFormula}, U (.or A B) → U A ∧ U B
  imp : ∀ {A B : PLLFormula}, U (.ifThen A B) → U A ∧ U B
  lax : ∀ {A : PLLFormula}, U (.somehow A) → U A
  dnf_ : ∀ {φ α : PLLFormula}, U φ → orFreeB φ = false → α ∈ dnf φ → U α
  laxDnf : ∀ {D α : PLLFormula}, U (.somehow D) → orFreeB D = false → α ∈ dnf D →
    U (.somehow α)
  pair : ∀ {α β : PLLFormula}, α ∈ K → β ∈ K → U (.ifThen α β) ∧
    U (.ifThen (.somehow α) (.somehow β)) ∧
    U (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α))
  bound : ∀ {c : PLLFormula}, c ∈ K' → U (std c)
  nf : U (.somehow .falsePLL)

/-- `o` below `o'` on the premisses inside `U`, with context `Γ` widened to `Γ'`. -/
def Lift (U : PLLFormula → Prop) (o o' : Oracle) (Γ Γ' : List PLLFormula) : Prop :=
  ∀ (l : List PLLFormula) (C' : PLLFormula), (∀ y ∈ l, U y) → U C' →
    o (l ++ Γ) C' = true → o' (l ++ Γ') C' = true

section Mono
variable {K K' : List PLLFormula} {U : PLLFormula → Prop} {o o' : Oracle}
  {Γ Γ' : List PLLFormula} {C : PLLFormula}

theorem Lift.zero (hL : Lift U o o' Γ Γ') {C' : PLLFormula} (hC : U C')
    (h : o Γ C' = true) : o' Γ' C' = true :=
  hL [] C' (fun _ h => absurd h List.not_mem_nil) hC h

theorem Lift.one (hL : Lift U o o' Γ Γ') {x C' : PLLFormula} (hx : U x) (hC : U C')
    (h : o (x :: Γ) C' = true) : o' (x :: Γ') C' = true :=
  hL [x] C' (fun y hy => by rw [List.mem_singleton.1 hy]; exact hx) hC h

theorem Lift.two (hL : Lift U o o' Γ Γ') {x y C' : PLLFormula} (hx : U x) (hy : U y)
    (hC : U C') (h : o (x :: y :: Γ) C' = true) : o' (x :: y :: Γ') C' = true :=
  hL [x, y] C' (fun z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · rw [List.mem_singleton.1 hz]; exact hy) hC h

variable (hc : Closed K K' U) (hL : Lift U o o' Γ Γ')
include hc hL

theorem rightStep_mono (hΓ : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ {C : PLLFormula}, U C → rightStep o Γ C = true → rightStep o' Γ' C = true
  | .prop a, _, h => decide_eq_true (hΓ _ (of_decide_eq_true h))
  | .falsePLL, _, h => absurd h Bool.false_ne_true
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
  | .somehow A, hC, h => by
      simp only [rightStep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_true] at h ⊢
      rcases h with h | ⟨hn, α, hα, h⟩
      · exact .inl (hL.zero (hc.lax hC) h)
      · exact .inr ⟨hn, α, hα, hL.zero (hc.laxDnf hC hn hα) h⟩

theorem leftStep_mono (hC : U C) :
    ∀ {x : PLLFormula}, U x → leftStep o Γ C x = true → leftStep o' Γ' C x = true
  | .prop _, _, h => absurd h Bool.false_ne_true
  | .falsePLL, _, h => absurd h Bool.false_ne_true
  | .and A B, hx, h => by
      simp only [leftStep] at h ⊢
      exact hL.two (hc.and_ hx).1 (hc.and_ hx).2 hC h
  | .or A B, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h ⊢
      exact ⟨hL.one (hc.or_ hx).1 hC h.1, hL.one (hc.or_ hx).2 hC h.2⟩
  | .ifThen A B, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h ⊢
      exact ⟨hL.zero (hc.imp hx).1 h.1, hL.one (hc.imp hx).2 hC h.2⟩
  | .somehow A, hx, h => by
      simp only [leftStep, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hL.one (hc.lax hx) hC h.2⟩

theorem step_mono (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΓU : ∀ x ∈ Γ, U x) (hC : U C)
    (h : step K K' o Γ C = true) : step K K' o' Γ' C = true := by
  simp only [step, Bool.or_eq_true] at h ⊢
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · exact .inl (.inl (.inl (.inl (.inl (.inl (rightStep_mono hc hL hΓ hC h))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr
      (decide_eq_true (hΓ _ (of_decide_eq_true (p := PLLFormula.falsePLL ∈ Γ) h))))))))
  · obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    exact .inl (.inl (.inl (.inl (.inr (List.any_eq_true.2
      ⟨x, hΓ x hx, leftStep_mono hc hL hC (hΓU x hx) h⟩)))))
  · obtain ⟨γ, hγ, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine .inl (.inl (.inl (.inr (List.any_eq_true.2 ⟨γ, hΓ γ hγ, ?_⟩))))
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    exact ⟨h.1, fun α hα => hL.one (hc.dnf_ (hΓU γ hγ) h.1 hα) hC (h.2 α hα)⟩
  · simp only [linStep, linPair, delayPair, Bool.and_eq_true, Bool.or_eq_true,
      List.any_eq_true] at h
    obtain ⟨hC', α, hα, β, hβ, hf, h⟩ := h
    have hp := hc.pair hα hβ
    have hp' := hc.pair hβ hα
    refine .inl (.inl (.inr ?_))
    simp only [linStep, linPair, delayPair, Bool.and_eq_true, Bool.or_eq_true,
      List.any_eq_true]
    refine ⟨hC', α, hα, β, hβ, hf, ?_⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨hL.one hp.1 hC h₁, hL.one hp'.1 hC h₂⟩
    · exact .inr ⟨hL.one hp.2.1 hC h₁, hL.one hp.2.2 hC h₂⟩
  · simp only [boundStep, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hC', c, hc', hc'', h⟩ := h
    refine .inl (.inr ?_)
    simp only [boundStep, Bool.and_eq_true, List.any_eq_true]
    exact ⟨hC', c, hc', hc'', hL.one (hc.bound hc') hC h⟩
  · exact .inr (hL.zero hc.nf h)

end Mono

/-! ## 5. The context counts only by its members -/

theorem closedTrue (K K' : List PLLFormula) : Closed K K' fun _ => True where
  and_ _ := ⟨trivial, trivial⟩
  or_ _ := ⟨trivial, trivial⟩
  imp _ := ⟨trivial, trivial⟩
  lax _ := trivial
  dnf_ _ _ _ := trivial
  laxDnf _ _ _ := trivial
  pair _ _ := ⟨trivial, trivial, trivial⟩
  bound _ := trivial
  nf := trivial

theorem append_sub {l Γ Γ' : List PLLFormula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ x ∈ l ++ Γ, x ∈ l ++ Γ' := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (hΓ x hx)

theorem derN_wk {K K' : List PLLFormula} :
    ∀ (n : Nat) {Γ Γ' : List PLLFormula} {C : PLLFormula}, (∀ x ∈ Γ, x ∈ Γ') →
      derN K K' n Γ C = true → derN K K' n Γ' C = true
  | 0, _, _, _, _, h => absurd h Bool.false_ne_true
  | n + 1, _, _, _, hΓ, h => by
      simp only [derN, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact .inl (derN_wk n hΓ h)
      · exact .inr (step_mono (o := derN K K' n) (o' := derN K K' n) (closedTrue K K')
          (fun l _ _ _ h' => derN_wk n (append_sub (l := l) hΓ) h') hΓ
          (fun _ _ => trivial) trivial h)

/-! ## 6. The closure `clO` is closed under premisses -/

theorem closedClO (Γ₀ : List PLLFormula) (C₀ : PLLFormula) :
    Closed (compSet Γ₀ C₀) (boundSet Γ₀ C₀) (· ∈ clO Γ₀ C₀) where
  and_ {A B} h := ⟨mem_clO_sub h (mem_sub_left (a := A) (b := B)).2.2.1,
    mem_clO_sub h (mem_sub_left (a := A) (b := B)).2.2.2.1⟩
  or_ {A B} h := ⟨mem_clO_sub h (mem_sub_left (a := A) (b := B)).2.2.2.2.1,
    mem_clO_sub h (mem_sub_left (a := A) (b := B)).2.2.2.2.2⟩
  imp {A B} h := ⟨mem_clO_sub h (mem_sub_left (a := A) (b := B)).1,
    mem_clO_sub h (mem_sub_left (a := A) (b := B)).2.1⟩
  lax h := mem_clO_sub h mem_sub_lax
  dnf_ h hn hα := mem_clO_dnf h (orFreeB_false hn) hα
  laxDnf {D α} h hn hα := mem_clO_dnf h (orFreeB_false hn) (by
    rw [dnf_somehow (orFreeB_false hn)]
    exact List.mem_map.2 ⟨α, hα, rfl⟩)
  pair hα hβ := ⟨(clO_pair hα hβ).1, (clO_pair hα hβ).2.2.1, (clO_pair hα hβ).2.2.2⟩
  bound hc := (clO_bound hc).1
  nf := clO_nf

/-! ## 7. Counting -/

/-- The sublists of a list (as chosen subsets, in order). -/
def subsets : List PLLFormula → List (List PLLFormula)
  | [] => [[]]
  | a :: l => (subsets l).flatMap fun s => [s, a :: s]

theorem filter_mem_subsets (p : PLLFormula → Bool) :
    ∀ (l : List PLLFormula), l.filter p ∈ subsets l
  | [] => List.mem_singleton.2 rfl
  | a :: l => by
      rw [List.filter_cons]
      refine List.mem_flatMap.2 ⟨l.filter p, filter_mem_subsets p l, ?_⟩
      split
      · exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
      · exact List.mem_cons_self ..

/-- The sequents with context a sublist of `U` and goal in `U`. -/
def seqs (U : List PLLFormula) : List (List PLLFormula × PLLFormula) :=
  (subsets U).flatMap fun S => U.map fun G => (S, G)

theorem count_le {σ : Type} {p q : σ → Bool} :
    ∀ {l : List σ}, (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | a :: l, h => by
      have ih := count_le (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [List.filter_cons, List.filter_cons]
      cases hp : p a <;> cases hq : q a
      · simpa using ih
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.le_succ_of_le ih
      · exact absurd (h a (List.mem_cons_self ..) hp) (by rw [hq]; exact Bool.false_ne_true)
      · simp only [↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ ih

theorem count_lt {σ : Type} {p q : σ → Bool} :
    ∀ {l : List σ}, (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) → (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hq, hp⟩ => by
      have hle := count_le (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [List.filter_cons, List.filter_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_le hle
      · have ih := count_lt (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
          ⟨x, hx, hq, hp⟩
        cases hpa : p a <;> cases hqa : q a
        · simpa using ih
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.lt_succ_of_lt ih
        · exact absurd (h a (List.mem_cons_self ..) hpa) (by rw [hqa]; exact Bool.false_ne_true)
        · simp only [↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ ih

/-- **Stabilisation by counting**: a family of Boolean predicates on a list,
growing with `n`, stops growing at some `k ≤` the length of the list. -/
theorem stable {σ : Type} (l : List σ) (f : Nat → σ → Bool)
    (hmono : ∀ n x, f n x = true → f (n + 1) x = true) :
    ∃ k, k ≤ l.length ∧ ∀ x ∈ l, f (k + 1) x = true → f k x = true := by
  let dis : Nat → Bool := fun k => l.any fun x => f (k + 1) x && !f k x
  have grow : ∀ n, (∀ k, k < n → dis k = true) → n ≤ (l.filter (f n)).length := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
        intro h
        have h₁ := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
        obtain ⟨x, hx, hd⟩ := List.any_eq_true.1 (h n (Nat.lt_succ_self n))
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
        have h₂ := count_lt (p := f n) (q := f (n + 1)) (fun y _ => hmono n y) ⟨x, hx, hd⟩
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h₁ h₂)
  cases e : (List.range (l.length + 1)).any fun k => !dis k with
  | true =>
      obtain ⟨k, hk, hd⟩ := List.any_eq_true.1 e
      refine ⟨k, Nat.lt_succ_iff.1 (List.mem_range.1 hk), fun x hx h => ?_⟩
      cases e' : f k x
      · have : dis k = true := List.any_eq_true.2 ⟨x, hx, by rw [h, e']; rfl⟩
        rw [this] at hd
        exact absurd hd Bool.false_ne_true
      · rfl
  | false =>
      have hall : ∀ k, k < l.length + 1 → dis k = true := fun k hk => by
        have := List.any_eq_false.1 e k (List.mem_range.2 hk)
        cases e' : dis k
        · rw [e'] at this; exact absurd rfl this
        · rfl
      have h₁ := grow (l.length + 1) hall
      have h₂ := List.length_filter_le (f (l.length + 1)) l
      exact absurd (Nat.le_trans h₁ h₂) (Nat.not_succ_le_self _)

/-! ## 8. The decision procedure -/

/-- The procedure: `derN` with as many steps as there are sequents inside
`clO Γ C`. -/
def dec (Γ : List PLLFormula) (C : PLLFormula) : Bool :=
  derN (compSet Γ C) (boundSet Γ C) (seqs (clO Γ C)).length Γ C

section Main
variable {K K' U : List PLLFormula} (hc : Closed K K' (· ∈ U))
include hc

/-- Agreement of two stages on the sequents inside `U` propagates. -/
theorem agree_succ {m : Nat}
    (h : ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derN K K' (m + 1) Δ G = true →
      derN K K' m Δ G = true) :
    ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derN K K' (m + 1 + 1) Δ G = true →
      derN K K' (m + 1) Δ G = true := by
  intro Δ G hΔ hG h'
  rcases (derN_succ_iff (n := m + 1)).1 h' with h' | h'
  · exact h'
  · refine derN_of_step (step_mono (o := derN K K' (m + 1)) (o' := derN K K' m) (Γ := Δ)
      (Γ' := Δ) hc (fun l C' hl hC' h'' => h _ _ ?_ hC' h'')
      (fun _ hx => hx) hΔ hG h')
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hl y hy
    · exact hΔ y hy

theorem agree_all {k : Nat}
    (h : ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derN K K' (k + 1) Δ G = true →
      derN K K' k Δ G = true) :
    ∀ j Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derN K K' (k + j) Δ G = true →
      derN K K' k Δ G = true := by
  have hs : ∀ j, ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derN K K' (k + j + 1) Δ G = true →
      derN K K' (k + j) Δ G = true := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact agree_succ hc ih
  intro j
  induction j with
  | zero => exact fun _ _ _ _ h' => h'
  | succ j ih => exact fun Δ G hΔ hG h' => ih Δ G hΔ hG (hs j Δ G hΔ hG h')

/-- Every sequent inside `U` that the search accepts at some stage, it
accepts at stage `|seqs U|`. -/
theorem derN_bound {Δ : List PLLFormula} {G : PLLFormula} (hΔ : ∀ y ∈ Δ, y ∈ U) (hG : G ∈ U)
    {n : Nat} (h : derN K K' n Δ G = true) : derN K K' (seqs U).length Δ G = true := by
  let norm : List PLLFormula → List PLLFormula := fun Δ => U.filter fun x => decide (x ∈ Δ)
  have norm_sub : ∀ Δ, (∀ y ∈ Δ, y ∈ U) → ∀ y ∈ Δ, y ∈ norm Δ := fun Δ hΔ y hy =>
    List.mem_filter.2 ⟨hΔ y hy, decide_eq_true hy⟩
  have sub_norm : ∀ Δ, ∀ y ∈ norm Δ, y ∈ Δ := fun Δ y hy =>
    of_decide_eq_true (List.mem_filter.1 hy).2
  obtain ⟨k, hk, hagree⟩ := stable (seqs U) (fun n s => derN K K' n s.1 s.2)
    (fun _ _ h => derN_succ h)
  have hagreeU : ∀ Δ G, (∀ y ∈ Δ, y ∈ U) → G ∈ U → derN K K' (k + 1) Δ G = true →
      derN K K' k Δ G = true := by
    intro Δ G hΔ hG h
    have hs : (norm Δ, G) ∈ seqs U :=
      List.mem_flatMap.2 ⟨norm Δ, filter_mem_subsets _ U, List.mem_map.2 ⟨G, hG, rfl⟩⟩
    exact derN_wk k (sub_norm Δ) (hagree _ hs (derN_wk (k + 1) (norm_sub Δ hΔ) h))
  rcases Nat.le_total n k with hnk | hkn
  · exact derN_mono (Nat.le_trans hnk hk) h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact derN_mono hk (agree_all hc hagreeU j Δ G hΔ hG h)

end Main

/-- **D5, a decision procedure for `H`.** -/
theorem d5 : D5 := ⟨dec, fun Γ C => ⟨fun h => derN_sound _ h, fun ⟨d⟩ => by
  obtain ⟨n, hn⟩ := derN_complete d
  exact derN_bound (closedClO Γ C)
    (fun _ hx => clO_of_cl₀ (mem_cl₀_root (List.mem_cons_of_mem _ hx)))
    (clO_of_cl₀ (mem_cl₀_root (List.mem_cons_self ..))) hn⟩⟩

end Decide

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Quot.sound]
