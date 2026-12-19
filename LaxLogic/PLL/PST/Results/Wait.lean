import LaxLogic.PLL.PST.StatementsSix
import LaxLogic.PLL.PST.Results.Basic
import LaxLogic.PLL.Semantics.CircuitComplete

/-!
# PST: six schemas suffice

2026-12-18.  Proofs of three statements of `LaxLogic/PLL/PST/StatementsSix.lean`,
and the refutation of one goal of `Statements.lean`.

* `waitDerivable : WaitDerivable`.  Every instance of *wait*,

      ◯A ↠ [A | std C] D          A, C, D ∨-free,

  is derivable in PLL from instances of *bounded*, `(std C ↠ α) ↠ α` with
  `α` an atom or `⊥`.  From `◯A` and `A ↠ D`, `◯D`; so it is enough to
  derive, for `∨`-free `D`,

      ◯D ↠ ((std C ↠ D) ↠ D)                                        (`core`)

  by induction on `D`: an atom or `⊥` is an instance of *bounded*;
  `D₁ ∧ D₂` and `X ↠ Y` by the induction hypothesis (for `X ↠ Y`: from
  `◯(X ↠ Y)` and `X`, `◯Y`; from `std C ↠ (X ↠ Y)` and `X`, `std C ↠ Y`);
  `◯E` because `◯◯E ↠ ◯E`.

  The derivation was found by two agents of the campaign independently: the
  agent of task F, whose proof `core` and `wait_derivable` are (from its
  scratch file, checked by the operator), and the cold reader of the
  statements.

* `not_independent_wait : ¬ Independent .wait`: the goal `Independent .wait`
  is REFUTED.

* `sixSchemas : SixSchemas`: derivability from the six schemas (`StD`) and
  from the seven (`CirD`) are the same relation.

* `stComplete : StComplete`: `StD ∅ φ ↔ UnboundedValid φ`.

Notation: `¬A` is `A ↠ ⊥`, `std C` is `¬¬C ↠ ◯C`, `[X | Y] D` is
`(X ↠ D) ↠ ((Y ↠ D) ↠ D)`.
-/

open PLLFormula

namespace PLLND.PST.Wait
open PLLND.Circuits

/-! ## 1. *wait* from *bounded* -/

/-- `◯D ↠ ((std C ↠ D) ↠ D)` is derivable from instances of *bounded*, in
every context that has them. -/
theorem core {C : PLLFormula} (hC : OrFree C) (D : PLLFormula) : OrFree D →
    ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, InstOf .bounded χ) ∧
      ∀ Γ : List PLLFormula, (∀ χ ∈ Δ, χ ∈ Γ) →
        Nonempty (LaxND Γ (.ifThen (.somehow D) (.ifThen (.ifThen (std C) D) D))) := by
  induction D with
  | prop p =>
      intro _
      refine ⟨[.ifThen (.ifThen (std C) (.prop p)) (.prop p)], fun χ hχ => ?_, fun Γ hΓ => ?_⟩
      · rw [List.mem_singleton.1 hχ]
        exact .bounded ⟨trivial, trivial⟩ hC
      · exact ⟨.impIntro (.iden (List.mem_cons_of_mem _ (hΓ _ (List.mem_singleton.2 rfl))))⟩
  | falsePLL =>
      intro _
      refine ⟨[.ifThen (.ifThen (std C) .falsePLL) .falsePLL], fun χ hχ => ?_, fun Γ hΓ => ?_⟩
      · rw [List.mem_singleton.1 hχ]
        exact .bounded ⟨trivial, trivial⟩ hC
      · exact ⟨.impIntro (.iden (List.mem_cons_of_mem _ (hΓ _ (List.mem_singleton.2 rfl))))⟩
  | and D₁ D₂ ih₁ ih₂ =>
      intro hD
      obtain ⟨Δ₁, hΔ₁, d₁⟩ := ih₁ hD.1
      obtain ⟨Δ₂, hΔ₂, d₂⟩ := ih₂ hD.2
      refine ⟨Δ₁ ++ Δ₂, fun χ hχ => (List.mem_append.1 hχ).elim (hΔ₁ χ) (hΔ₂ χ), fun Γ hΓ => ?_⟩
      -- the context `std C ↠ D₁ ∧ D₂, ◯(D₁ ∧ D₂), Γ`
      obtain ⟨e₁⟩ := d₁ (.ifThen (std C) (.and D₁ D₂) :: .somehow (.and D₁ D₂) :: Γ)
        fun χ hχ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hΓ χ (List.mem_append_left _ hχ)))
      obtain ⟨e₂⟩ := d₂ (.ifThen (std C) (.and D₁ D₂) :: .somehow (.and D₁ D₂) :: Γ)
        fun χ hχ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hΓ χ (List.mem_append_right _ hχ)))
      exact ⟨.impIntro (.impIntro (.andIntro
        (.impElim
          (.impElim e₁ (.laxElim (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (.laxIntro (.andElim1 (.iden (List.mem_cons_self ..))))))
          (.impIntro (.andElim1 (.impElim
            (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (.iden (List.mem_cons_self ..))))))
        (.impElim
          (.impElim e₂ (.laxElim (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (.laxIntro (.andElim2 (.iden (List.mem_cons_self ..))))))
          (.impIntro (.andElim2 (.impElim
            (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (.iden (List.mem_cons_self ..))))))))⟩
  | or D₁ D₂ => exact fun hD => hD.elim
  | ifThen X Y _ ihY =>
      intro hD
      obtain ⟨Δ, hΔ, d⟩ := ihY hD.2
      refine ⟨Δ, hΔ, fun Γ hΓ => ?_⟩
      -- the context `X, std C ↠ (X ↠ Y), ◯(X ↠ Y), Γ`
      obtain ⟨e⟩ := d (X :: .ifThen (std C) (.ifThen X Y) :: .somehow (.ifThen X Y) :: Γ)
        fun χ hχ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (hΓ χ hχ)))
      exact ⟨.impIntro (.impIntro (.impIntro (.impElim
        (.impElim e
          (.laxElim
            (.iden (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            (.laxIntro (.impElim (.iden (List.mem_cons_self ..))
              (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
        (.impIntro (.impElim
          (.impElim
            (.iden (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            (.iden (List.mem_cons_self ..)))
          (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))⟩
  | somehow E _ =>
      intro _
      refine ⟨[], fun χ hχ => absurd hχ (List.not_mem_nil), fun Γ _ => ?_⟩
      exact ⟨.impIntro (.impIntro (.laxElim
        (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (.iden (List.mem_cons_self ..))))⟩

/-- **Every instance of *wait* is derivable in PLL from instances of
*bounded*.** -/
theorem waitDerivable : WaitDerivable := by
  intro χ h
  cases h with
  | @wait A C D hA hC hD =>
      obtain ⟨Δ, hΔ, d⟩ := core hC D hD
      -- the context `std C ↠ D, A ↠ D, ◯A, Δ`
      obtain ⟨e⟩ := d (.ifThen (std C) D :: .ifThen A D :: .somehow A :: Δ)
        fun χ hχ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))
      exact ⟨Δ, hΔ,
        ⟨.impIntro (.impIntro (.impIntro (.impElim
          (.impElim e
            (.laxElim
              (.iden (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
              (.laxIntro (.impElim
                (.iden (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
                (.iden (List.mem_cons_self ..))))))
          (.iden (List.mem_cons_self ..)))))⟩⟩

/-- An instance of *wait* is derivable without *wait*. -/
theorem wait_derivable {χ : PLLFormula} (h : InstOf .wait χ) : DerivableWithout .wait χ := by
  obtain ⟨Δ, hΔ, d⟩ := waitDerivable χ h
  exact ⟨Δ, fun χ' hχ' => ⟨.bounded, by decide, hΔ χ' hχ'⟩, d⟩

/-- ***wait* is not independent** of the other six schemas: the goal
`Independent .wait` is refuted. -/
theorem not_independent_wait : ¬ Independent .wait :=
  fun ⟨_, h, hn⟩ => hn (wait_derivable h)

/-! ## 2. The calculus with six schemas -/

section StD
variable {Γ : Set PLLFormula} {A B φ : PLLFormula}

theorem StD.hyp (h : φ ∈ Γ) : StD Γ φ :=
  ⟨[φ], fun _ hχ => .inl (List.mem_singleton.1 hχ ▸ h), ⟨.iden (List.mem_singleton.2 rfl)⟩⟩

theorem StD.ax (h : Ax φ) : StD Γ φ :=
  ⟨[φ], fun _ hχ => .inr (List.mem_singleton.1 hχ ▸ h), ⟨.iden (List.mem_singleton.2 rfl)⟩⟩

theorem StD.mp : StD Γ (.ifThen A B) → StD Γ A → StD Γ B
  | ⟨Δ, hΔ, ⟨p⟩⟩, ⟨Δ', hΔ', ⟨q⟩⟩ => ⟨Δ ++ Δ', fun χ hχ =>
      (List.mem_append.1 hχ).elim (hΔ χ) (hΔ' χ),
      ⟨.impElim (p.rename fun _ h => List.mem_append_left _ h)
        (q.rename fun _ h => List.mem_append_right _ h)⟩⟩

/-- Any PLL derivation from derivable premisses. -/
theorem StD.nd : ∀ {Δ : List PLLFormula} {φ : PLLFormula}, LaxND Δ φ →
    (∀ χ ∈ Δ, StD Γ χ) → StD Γ φ
  | [], _, p, _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, ⟨p⟩⟩
  | χ :: _, _, p, h =>
      StD.mp (StD.nd (.impIntro p) fun _ hχ => h _ (List.mem_cons_of_mem _ hχ))
        (h χ (List.mem_cons_self ..))

/-- An axiom of the seven-schema family is derivable from the six. -/
theorem StD.of_cax (h : CAx φ) : StD Γ φ := by
  obtain ⟨s, hs⟩ := (Basic.instOfIff φ).1 h
  by_cases hw : s = .wait
  · subst hw
    obtain ⟨Δ, hΔ, d⟩ := waitDerivable φ hs
    exact ⟨Δ, fun χ hχ => .inr ⟨.bounded, by decide, hΔ χ hχ⟩, d⟩
  · exact StD.ax ⟨s, hw, hs⟩

end StD

/-- **Six schemas suffice**: derivability from the six schemas and from the
seven are the same relation. -/
theorem sixSchemas : SixSchemas := by
  intro Γ φ
  constructor
  · rintro ⟨Δ, hΔ, p⟩
    exact ⟨Δ, fun χ hχ => (hΔ χ hχ).imp_right
      fun ⟨s, _, hs⟩ => (Basic.instOfIff χ).2 ⟨s, hs⟩, p⟩
  · rintro ⟨Δ, hΔ, ⟨p⟩⟩
    exact StD.nd p fun χ hχ => (hΔ χ hχ).elim StD.hyp StD.of_cax

/-- **St is sound and complete** for validity in all circuits. -/
theorem stComplete : StComplete := fun φ => (sixSchemas ∅ φ).trans (cirD_iff φ)

end PLLND.PST.Wait

#axioms_within PLLND.PST.Wait.waitDerivable [propext]
#axioms_within PLLND.PST.Wait.not_independent_wait [propext]
#axioms_within PLLND.PST.Wait.sixSchemas [propext]
#axioms_within PLLND.PST.Wait.stComplete [propext, Classical.choice, Quot.sound]
