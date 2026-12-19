import LaxLogic.PLL.PST.CutFreeO.Complete
import LaxLogic.PLL.Semantics.Kripke

/-!
# PST stage 5, task 2: the flat route does not reach the leaves `F ⇒ ◯D`

The flat leaves `F ⇒ p`, `F ⇒ ⊥` are derived in `Complete.lean` through a PLL
derivation from `¬◯⊥`, the *Lin* comparisons `Θ`, the `std c` that *Bounded*
puts into the context, and `F`; cut elimination for G3iLL then gives a
derivation of `H`.  Under a goal `◯D` *Bounded* is not available, so the
analogue for the leaves `F ⇒ ◯D` is a PLL derivation from `¬◯⊥`, the *Lin*
and *Delay* comparisons over the comparison set, and `F` (`ClaimW`).

`ClaimW` is REFUTED (`claimW_refuted`).  The leaf `std p ↠ q ⇒ ◯q` is valid
in St (by *bounded*; `H` derives it by `◯R`, then *Bounded*), but the
constraint model of two worlds `false < true`, with `p`, `q` true at `true`
only and `◯` the identity (`Rₘ` the equality), satisfies at `false`: `¬◯⊥`,
every comparison true there (at least one of each pair), and `std p ↠ q`;
and not `◯q`.  So a proof of the leaves `F ⇒ ◯D` must interleave `◯R` with
*Bounded*: the derivations needed are not those of PLL from a fixed context.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits PLLND.PST.Fragment

/-- The first formula of a *Delay* comparison, `◯α ↠ ◯β`. -/
abbrev delayL (α β : PLLFormula) : PLLFormula := .ifThen (.somehow α) (.somehow β)

/-- The second formula of a *Delay* comparison, `(◯α ↠ ◯β) ↠ ◯α`. -/
abbrev delayR (α β : PLLFormula) : PLLFormula := .ifThen (delayL α β) (.somehow α)

/-- `Θ` decides every pair of `S` for *Lin* and for *Delay*, and holds only
such comparisons. -/
def DecidesW (S Θ : List PLLFormula) : Prop :=
  (∀ α ∈ S, ∀ β ∈ S, (.ifThen α β ∈ Θ ∨ .ifThen β α ∈ Θ) ∧
    (delayL α β ∈ Θ ∨ delayR α β ∈ Θ)) ∧
  ∀ θ ∈ Θ, ∃ α ∈ S, ∃ β ∈ S, θ = .ifThen α β ∨ θ = delayL α β ∨ θ = delayR α β

/-- **The flat route for the leaves `F ⇒ ◯D`**: a valid leaf, with every
*Lin* and *Delay* comparison over its comparison set decided, is derivable in
PLL from `¬◯⊥`, the comparisons and `F`. -/
def ClaimW : Prop :=
  ∀ (F : List PLLFormula) (D : PLLFormula) (Θ : List PLLFormula),
    (∀ f ∈ F, OrFree f) → OrFree D → DecidesW (compSet F (.somehow D)) Θ →
    StD {x | x ∈ F} (.somehow D) → LD (nf :: (Θ ++ F)) (.somehow D)

namespace Route

/-- Two worlds, `false < true`. -/
def Ri (a b : Bool) : Prop := a = false ∨ b = true

theorem ri_total (a b : Bool) : Ri a b ∨ Ri b a := by
  cases a <;> cases b <;> simp [Ri]

/-- The model: `p` and `q` true at `true` only, `◯` the identity. -/
def M : ConstraintModel where
  W := Bool
  Ri := Ri
  Rm a b := a = b
  F := ∅
  V a := {w | w = true ∧ (a = "p" ∨ a = "q")}
  refl_i w := by cases w <;> simp [Ri]
  trans_i {w v u} h h' := by cases w <;> cases v <;> cases u <;> simp_all [Ri]
  refl_m _ := rfl
  trans_m h h' := Eq.trans h h'
  sub_mi {w v} h := by
    have h : w = v := h
    subst h
    cases w <;> simp [Ri]
  hered_F _ h := by simp at h
  hered_V {a w v} h hw := by cases w <;> cases v <;> simp_all [Ri]
  full_F h := by simp at h

theorem force_lax (w : Bool) (φ : PLLFormula) : M.force w (.somehow φ) ↔ M.force w φ := by
  constructor
  · intro h
    obtain ⟨u, hu, h⟩ := h w (M.refl_i w)
    have hu : w = u := hu
    subst hu
    exact h
  · intro h v hv
    exact ⟨v, rfl, M.force_hered hv h⟩

/-- Every *Lin* comparison is decided (the frame is a chain). -/
theorem force_lin (α β : PLLFormula) (w : Bool) :
    M.force w (.ifThen α β) ∨ M.force w (.ifThen β α) := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  change ¬ (∀ v, M.Ri w v → M.force v α → M.force v β) at h₁
  change ¬ (∀ v, M.Ri w v → M.force v β → M.force v α) at h₂
  obtain ⟨v₁, h₁⟩ := not_forall.1 h₁
  obtain ⟨-, h₁⟩ := Classical.not_imp.1 h₁
  obtain ⟨ha₁, hb₁⟩ := Classical.not_imp.1 h₁
  obtain ⟨v₂, h₂⟩ := not_forall.1 h₂
  obtain ⟨-, h₂⟩ := Classical.not_imp.1 h₂
  obtain ⟨hb₂, ha₂⟩ := Classical.not_imp.1 h₂
  rcases ri_total v₁ v₂ with h | h
  · exact ha₂ (M.force_hered h ha₁)
  · exact hb₁ (M.force_hered h hb₂)

/-- Every *Delay* comparison is decided. -/
theorem force_delay (α β : PLLFormula) (w : Bool) :
    M.force w (delayL α β) ∨ M.force w (delayR α β) := by
  by_cases h : M.force w (delayL α β)
  · exact .inl h
  · refine .inr fun v _ hx => ?_
    change ¬ (∀ v, M.Ri w v → M.force v (.somehow α) → M.force v (.somehow β)) at h
    obtain ⟨v₁, h⟩ := not_forall.1 h
    obtain ⟨-, h⟩ := Classical.not_imp.1 h
    obtain ⟨ha₁, hb₁⟩ := Classical.not_imp.1 h
    rcases ri_total v v₁ with h' | h'
    · exact absurd (hx v₁ h' ha₁) hb₁
    · exact M.force_hered h' ha₁

theorem force_nf (w : Bool) : M.force w nf := by
  intro v _ h
  obtain ⟨u, _, hu⟩ := h v (M.refl_i v)
  exact (show False from hu).elim

theorem force_p : M.force true (.prop "p") :=
  show true = true ∧ ("p" = "p" ∨ "p" = "q") from ⟨rfl, .inl rfl⟩
theorem force_q : M.force true (.prop "q") :=
  show true = true ∧ ("q" = "p" ∨ "q" = "q") from ⟨rfl, .inr rfl⟩
theorem not_force_p : ¬ M.force false (.prop "p") := fun h =>
  Bool.false_ne_true (show false = true ∧ ("p" = "p" ∨ "p" = "q") from h).1
theorem not_force_q : ¬ M.force false (.prop "q") := fun h =>
  Bool.false_ne_true (show false = true ∧ ("q" = "p" ∨ "q" = "q") from h).1

theorem force_nnp (w : Bool) : M.force w (notPLL (notPLL (.prop "p"))) := by
  intro v _ h
  exact (show False from h true (Or.inr rfl) force_p).elim

theorem not_force_std : ¬ M.force false (std (.prop "p")) := fun h =>
  not_force_p ((force_lax false _).1 (h false (M.refl_i false) (force_nnp false)))

theorem force_hyp : M.force false (.ifThen (std (.prop "p")) (.prop "q")) := by
  intro v _ h
  cases v
  · exact absurd h not_force_std
  · exact force_q

theorem not_force_goal : ¬ M.force false (.somehow (.prop "q")) := fun h =>
  not_force_q ((force_lax false _).1 h)

end Route

open Route Classical in
/-- **`ClaimW` is REFUTED**, at the leaf `std p ↠ q ⇒ ◯q`. -/
theorem claimW_refuted : ¬ ClaimW := by
  intro hW
  let hyp : PLLFormula := .ifThen (std (.prop "p")) (.prop "q")
  let S := compSet [hyp] (.somehow (.prop "q"))
  let Θ : List PLLFormula :=
    (S.flatMap fun α => S.flatMap fun β => [.ifThen α β, delayL α β, delayR α β]).filter
      fun θ => decide (M.force false θ)
  have mem : ∀ α ∈ S, ∀ β ∈ S, ∀ θ ∈ [.ifThen α β, delayL α β, delayR α β],
      M.force false θ → θ ∈ Θ := fun α hα β hβ θ hθ hf =>
    List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨α, hα, List.mem_flatMap.2 ⟨β, hβ, hθ⟩⟩,
      decide_eq_true hf⟩
  have hdec : DecidesW S Θ := by
    refine ⟨fun α hα β hβ => ⟨?_, ?_⟩, fun θ hθ => ?_⟩
    · rcases force_lin α β false with h | h
      · exact .inl (mem α hα β hβ _ (by simp) h)
      · exact .inr (mem β hβ α hα _ (by simp) h)
    · rcases force_delay α β false with h | h
      · exact .inl (mem α hα β hβ _ (by simp) h)
      · exact .inr (mem α hα β hβ _ (by simp) h)
    · obtain ⟨hθ, -⟩ := List.mem_filter.1 hθ
      obtain ⟨α, hα, hθ⟩ := List.mem_flatMap.1 hθ
      obtain ⟨β, hβ, hθ⟩ := List.mem_flatMap.1 hθ
      exact ⟨α, hα, β, hβ, by simpa using hθ⟩
  have hval : StD {x | x ∈ [hyp]} (.somehow (.prop "q")) :=
    (Wait.sixSchemas _ _).2 (CirD.lax ((CirD.ax (.bounded (α := .prop "q") (C := .prop "p")
      ⟨trivial, trivial⟩ trivial)).mp (CirD.hyp (List.mem_singleton.2 rfl))))
  have hF : ∀ f ∈ [hyp], OrFree f := fun f hf => by
    rw [List.mem_singleton.1 hf]
    exact (CutFree.orFreeB_iff _).1 rfl
  obtain ⟨d⟩ := hW [hyp] (.prop "q") Θ hF trivial hdec hval
  refine not_force_goal (PLLND.soundness d M false fun ψ hψ => ?_)
  rcases List.mem_cons.1 hψ with rfl | hψ
  · exact force_nf false
  rcases List.mem_append.1 hψ with hψ | hψ
  · exact of_decide_eq_true (List.mem_filter.1 hψ).2
  · rw [List.mem_singleton.1 hψ]
    exact force_hyp

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Classical.choice, Quot.sound]
