import LaxLogic.PLL.PST.CutFreeO.FlatCut
import LaxLogic.PLL.PST.CutFreeO.Results
import LaxLogic.PLL.PST.CutFreeO.Statements2

/-!
# PST stage 5, task 3: admissible rules of `H`, and saturated sequents

For fixed sets `K`, `K'` (the comparison set and the bound set):

* `iden`: `A ∈ Γ ⟹ Γ ⇒ A` (any `A`);
* `nn_conv`: from the `std c` (the bodies `c` of the `◯`-subformulas of an
  `∨`-free `φ`), `φ ∈ Γ ⟹ Γ ⇒ nn φ` and `nn φ ∈ Γ ⟹ Γ ⇒ φ`, cut-free (the
  first direction uses *NoFail*, the second the `std c`);
* `nn_of_mem`: `φ ∈ Γ ⟹ Γ ⇒ nn φ` with no `std c` in `Γ` (by *Bounded*, the
  goal `nn φ` being flat);
* `Saturated K K' U N δ`: `N ⊆ U`, `N ⇒ δ` not derivable, and `N, φ ⇒ δ`
  derivable for every `φ ∈ U` not in `N`; `exists_sat`: every underivable
  `Γ ⇒ δ` with `Γ ⊆ U` extends to one;
* the properties of a saturated `N` (left rules read backwards, with flat cut
  for the flat formulas): `flat_mem`, `and_mem`, `imp_mem`, `lax_mem` (goal
  `◯B`), `std_mem` (flat goal), `lin_mem`, `delay_mem`, `bot_not`.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (sub cl₀ mem_sub_self sub_trans sub_orFree sub_flat)

namespace Canon

variable {K K' : List PLLFormula}

/-- Derivable in `Der K K'`. -/
abbrev Dv (K K' Γ : List PLLFormula) (C : PLLFormula) : Prop := Nonempty (Der K K' Γ C)

theorem wk {Γ Γ' : List PLLFormula} {C : PLLFormula} (h : ∀ x ∈ Γ, x ∈ Γ')
    (d : Dv K K' Γ C) : Dv K K' Γ' C :=
  FlatCut.wkN h d

theorem cons_mono {a : PLLFormula} {Γ Γ' : List PLLFormula} (h : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ x ∈ a :: Γ, x ∈ a :: Γ' := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (h x hx)

/-- The first *Delay* formula of a pair. -/
abbrev dL (α β : PLLFormula) : PLLFormula := .ifThen (.somehow α) (.somehow β)

/-- The second *Delay* formula of a pair. -/
abbrev dR (α β : PLLFormula) : PLLFormula := .ifThen (dL α β) (.somehow α)

/-! ## 1. Identity, and `◯` as `¬¬` -/

/-- **Identity.** -/
theorem iden : ∀ (A : PLLFormula) {Γ : List PLLFormula}, A ∈ Γ → Dv K K' Γ A
  | .prop _, _, h => ⟨.ax h⟩
  | .falsePLL, _, h => ⟨.botL h⟩
  | .and A B, Γ, h => by
      obtain ⟨d₁⟩ := iden A (Γ := A :: B :: Γ) (List.mem_cons_self ..)
      obtain ⟨d₂⟩ := iden B (Γ := A :: B :: Γ)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ⟨.andL h (.andR d₁ d₂)⟩
  | .or A B, Γ, h => by
      obtain ⟨d₁⟩ := iden A (Γ := A :: Γ) (List.mem_cons_self ..)
      obtain ⟨d₂⟩ := iden B (Γ := B :: Γ) (List.mem_cons_self ..)
      exact ⟨.orL h (.orR₁ d₁) (.orR₂ d₂)⟩
  | .ifThen A B, Γ, h => by
      obtain ⟨d₁⟩ := iden A (Γ := A :: Γ) (List.mem_cons_self ..)
      obtain ⟨d₂⟩ := iden B (Γ := B :: A :: Γ) (List.mem_cons_self ..)
      exact ⟨.impR (.impL (List.mem_cons_of_mem _ h) d₁ d₂)⟩
  | .somehow A, Γ, h => by
      obtain ⟨d⟩ := iden A (Γ := A :: Γ) (List.mem_cons_self ..)
      exact ⟨.laxL h (.laxR d)⟩

theorem std_lift {φ : PLLFormula} {Γ : List PLLFormula} {a : PLLFormula}
    (hs : ∀ c, .somehow c ∈ sub φ → std c ∈ Γ) : ∀ c, .somehow c ∈ sub φ → std c ∈ a :: Γ :=
  fun c hc => List.mem_cons_of_mem _ (hs c hc)

/-- **`φ` and `nn φ` derive each other** in `H`, from the `std c` of the bodies
of the `◯`-subformulas of `φ`. -/
theorem nn_conv : ∀ (φ : PLLFormula), OrFree φ → ∀ {Γ : List PLLFormula},
    (∀ c, .somehow c ∈ sub φ → std c ∈ Γ) →
      (φ ∈ Γ → Dv K K' Γ (nn φ)) ∧ (nn φ ∈ Γ → Dv K K' Γ φ)
  | .prop _, _, _, _ => ⟨fun h => iden _ h, fun h => iden _ h⟩
  | .falsePLL, _, _, _ => ⟨fun h => iden _ h, fun h => iden _ h⟩
  | .or _ _, hφ, _, _ => (hφ : False).elim
  | .and A B, hφ, Γ, hs => by
      have hA : ∀ {Δ : List PLLFormula}, (∀ x ∈ Γ, x ∈ Δ) →
          ∀ c, .somehow c ∈ sub A → std c ∈ Δ := fun hΔ c hc =>
        hΔ _ (hs c (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))
      have hB : ∀ {Δ : List PLLFormula}, (∀ x ∈ Γ, x ∈ Δ) →
          ∀ c, .somehow c ∈ sub B → std c ∈ Δ := fun hΔ c hc =>
        hΔ _ (hs c (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))
      have sub2 : ∀ {a b : PLLFormula}, ∀ x ∈ Γ, x ∈ a :: b :: Γ := fun _ hx =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      constructor
      · intro h
        obtain ⟨d₁⟩ := (nn_conv A hφ.1 (Γ := A :: B :: Γ) (hA sub2)).1 (List.mem_cons_self ..)
        obtain ⟨d₂⟩ := (nn_conv B hφ.2 (Γ := A :: B :: Γ) (hB sub2)).1
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨.andL h (.andR d₁ d₂)⟩
      · intro h
        obtain ⟨d₁⟩ := (nn_conv A hφ.1 (Γ := nn A :: nn B :: Γ) (hA sub2)).2
          (List.mem_cons_self ..)
        obtain ⟨d₂⟩ := (nn_conv B hφ.2 (Γ := nn A :: nn B :: Γ) (hB sub2)).2
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨.andL h (.andR d₁ d₂)⟩
  | .ifThen A B, hφ, Γ, hs => by
      have hA : ∀ {Δ : List PLLFormula}, (∀ x ∈ Γ, x ∈ Δ) →
          ∀ c, .somehow c ∈ sub A → std c ∈ Δ := fun hΔ c hc =>
        hΔ _ (hs c (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))
      have hB : ∀ {Δ : List PLLFormula}, (∀ x ∈ Γ, x ∈ Δ) →
          ∀ c, .somehow c ∈ sub B → std c ∈ Δ := fun hΔ c hc =>
        hΔ _ (hs c (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))
      have sub1 : ∀ {a : PLLFormula}, ∀ x ∈ Γ, x ∈ a :: Γ := fun _ hx => List.mem_cons_of_mem _ hx
      have sub2 : ∀ {a b : PLLFormula}, ∀ x ∈ Γ, x ∈ a :: b :: Γ := fun _ hx =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      constructor
      · intro h
        obtain ⟨d₁⟩ := (nn_conv A hφ.1 (Γ := nn A :: Γ) (hA sub1)).2 (List.mem_cons_self ..)
        obtain ⟨d₂⟩ := (nn_conv B hφ.2 (Γ := B :: nn A :: Γ) (hB sub2)).1 (List.mem_cons_self ..)
        exact ⟨.impR (.impL (List.mem_cons_of_mem _ h) d₁ d₂)⟩
      · intro h
        obtain ⟨d₁⟩ := (nn_conv A hφ.1 (Γ := A :: Γ) (hA sub1)).1 (List.mem_cons_self ..)
        obtain ⟨d₂⟩ := (nn_conv B hφ.2 (Γ := nn B :: A :: Γ) (hB sub2)).2 (List.mem_cons_self ..)
        exact ⟨.impR (.impL (List.mem_cons_of_mem _ h) d₁ d₂)⟩
  | .somehow A, hφ, Γ, hs => by
      have hA : ∀ {Δ : List PLLFormula}, (∀ x ∈ Γ, x ∈ Δ) →
          ∀ c, .somehow c ∈ sub A → std c ∈ Δ := fun hΔ c hc =>
        hΔ _ (hs c (List.mem_cons_of_mem _ hc))
      have hstd : std A ∈ Γ := hs A (mem_sub_self _)
      constructor
      · intro h
        -- `¬ nn A, Γ ⇒ ⊥` by *NoFail*, `◯L`, `◯R`, `↠L`
        have sub2 : ∀ x ∈ Γ, x ∈ A :: notPLL (nn A) :: Γ := fun _ hx =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
        obtain ⟨d₁⟩ := (nn_conv A hφ (Γ := A :: notPLL (nn A) :: Γ) (hA sub2)).1
          (List.mem_cons_self ..)
        exact ⟨.impR (.noFail (.laxL (List.mem_cons_of_mem _ h) (.laxR
          (.impL (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d₁
            (.botL (List.mem_cons_self ..))))))⟩
      · intro h
        have sub3 : ∀ x ∈ Γ, x ∈ nn A :: notPLL A :: Γ := fun _ hx =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
        obtain ⟨f₁⟩ := (nn_conv A hφ (Γ := nn A :: notPLL A :: Γ) (hA sub3)).2
          (List.mem_cons_self ..)
        obtain ⟨e⟩ := iden (K := K) (K' := K') (.somehow A) (Γ := .somehow A :: Γ)
          (List.mem_cons_self ..)
        -- `¬A, Γ ⇒ ¬ nn A`
        have e₁ : Der K K' (notPLL A :: Γ) (notPLL (nn A)) :=
          .impR (.impL (List.mem_cons_of_mem _ (List.mem_cons_self ..)) f₁
            (.botL (List.mem_cons_self ..)))
        exact ⟨.impL hstd (.impR (.impL (List.mem_cons_of_mem _ h) e₁
          (.botL (List.mem_cons_self ..)))) e⟩

/-- The bodies of the `◯`-subformulas of `φ`. -/
abbrev bodiesOf (φ : PLLFormula) : List PLLFormula := bodies [φ]

theorem mem_bodiesOf {φ c : PLLFormula} : c ∈ bodiesOf φ ↔ .somehow c ∈ sub φ := by
  rw [mem_bodies]
  constructor
  · rintro ⟨f, hf, h⟩
    rw [List.mem_singleton.1 hf] at h
    exact h
  · exact fun h => ⟨φ, List.mem_singleton_self _, h⟩

/-- **`φ ⇒ nn φ`** with no `std c` in the context, by *Bounded* (the goal is
flat). -/
theorem nn_of_mem {φ : PLLFormula} (hφ : OrFree φ) (hK' : ∀ c, .somehow c ∈ sub φ → c ∈ K')
    {Γ : List PLLFormula} (h : φ ∈ Γ) : Dv K K' Γ (nn φ) := by
  refine bounded_all (flat_nn hφ) (bodiesOf φ) Γ (fun c hc => ?_) ?_
  · have hc := mem_bodiesOf.1 hc
    exact ⟨hK' c hc, (sub_orFree hφ hc : OrFree (.somehow c))⟩
  · exact (nn_conv φ hφ (Γ := (bodiesOf φ).map std ++ Γ) (fun c hc =>
      List.mem_append_left _ (List.mem_map.2 ⟨c, mem_bodiesOf.2 hc, rfl⟩))).1
      (List.mem_append_right _ h)

/-! ## 2. Saturated sequents -/

/-- `N ⇒ δ` is **saturated** in `U`. -/
structure Saturated (K K' U N : List PLLFormula) (δ : PLLFormula) : Prop where
  sub : ∀ x ∈ N, x ∈ U
  nd : ¬ Dv K K' N δ
  max : ∀ φ ∈ U, φ ∉ N → Dv K K' (φ :: N) δ

theorem exists_sat_aux {δ : PLLFormula} : ∀ (L Γ : List PLLFormula), ¬ Dv K K' Γ δ →
    ∃ N, (∀ x ∈ Γ, x ∈ N) ∧ (∀ x ∈ N, x ∈ Γ ∨ x ∈ L) ∧ ¬ Dv K K' N δ ∧
      ∀ φ ∈ L, φ ∉ N → Dv K K' (φ :: N) δ
  | [], Γ, h => ⟨Γ, fun _ hx => hx, fun _ hx => .inl hx, h,
      fun _ hφ => absurd hφ List.not_mem_nil⟩
  | φ :: L, Γ, h => by
      by_cases hφ : Dv K K' (φ :: Γ) δ
      · obtain ⟨N, h₁, h₂, h₃, h₄⟩ := exists_sat_aux L Γ h
        refine ⟨N, h₁, fun x hx => (h₂ x hx).imp_right (List.mem_cons_of_mem _), h₃,
          fun ψ hψ hψN => ?_⟩
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact wk (cons_mono h₁) hφ
        · exact h₄ ψ hψ hψN
      · obtain ⟨N, h₁, h₂, h₃, h₄⟩ := exists_sat_aux L (φ :: Γ) hφ
        refine ⟨N, fun x hx => h₁ x (List.mem_cons_of_mem _ hx), fun x hx => ?_, h₃,
          fun ψ hψ hψN => ?_⟩
        · rcases h₂ x hx with hx | hx
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact .inr (List.mem_cons_self ..)
            · exact .inl hx
          · exact .inr (List.mem_cons_of_mem _ hx)
        · rcases List.mem_cons.1 hψ with rfl | hψ
          · exact absurd (h₁ _ (List.mem_cons_self ..)) hψN
          · exact h₄ ψ hψ hψN

/-- **Saturation**: an underivable `Γ ⇒ δ` with `Γ ⊆ U` extends to a saturated
sequent. -/
theorem exists_sat {U Γ : List PLLFormula} {δ : PLLFormula} (hΓ : ∀ x ∈ Γ, x ∈ U)
    (h : ¬ Dv K K' Γ δ) : ∃ N, (∀ x ∈ Γ, x ∈ N) ∧ Saturated K K' U N δ := by
  obtain ⟨N, h₁, h₂, h₃, h₄⟩ := exists_sat_aux (K := K) (K' := K') U Γ h
  exact ⟨N, h₁, ⟨fun x hx => (h₂ x hx).elim (hΓ x) id, h₃, h₄⟩⟩

namespace Saturated
variable {U N : List PLLFormula} {δ : PLLFormula} (hN : Saturated K K' U N δ)
include hN

theorem mem_of {φ : PLLFormula} (hφ : φ ∈ U) (h : Dv K K' (φ :: N) δ → Dv K K' N δ) : φ ∈ N := by
  by_contra hn
  exact hN.nd (h (hN.max φ hφ hn))

theorem bot_not : PLLFormula.falsePLL ∉ N := fun h => hN.nd ⟨.botL h⟩

/-- A flat member of `U` is in `N` iff `N` derives it (flat cut). -/
theorem flat_mem {α : PLLFormula} (hα : Flat α) (hαU : α ∈ U) (d : Dv K K' N α) : α ∈ N :=
  hN.mem_of hαU fun d' => FlatCut.flat_cut hα d d'

theorem and_mem {A B : PLLFormula} (h : PLLFormula.and A B ∈ N) (hA : A ∈ U) (hB : B ∈ U) :
    A ∈ N ∧ B ∈ N := by
  constructor
  · refine hN.mem_of hA fun d => ?_
    obtain ⟨d'⟩ := wk (C := δ) (Γ' := A :: B :: N) (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) d
    exact ⟨.andL h d'⟩
  · refine hN.mem_of hB fun d => ?_
    obtain ⟨d'⟩ := wk (C := δ) (Γ' := A :: B :: N) (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) d
    exact ⟨.andL h d'⟩

theorem imp_mem {A B : PLLFormula} (h : PLLFormula.ifThen A B ∈ N) (hB : B ∈ U)
    (dA : Dv K K' N A) : B ∈ N :=
  hN.mem_of hB fun ⟨d⟩ => dA.elim fun a => ⟨.impL h a d⟩

theorem lax_mem {A B : PLLFormula} (hδ : δ = .somehow B) (h : PLLFormula.somehow A ∈ N)
    (hA : A ∈ U) : A ∈ N :=
  hN.mem_of hA fun ⟨d⟩ => by subst hδ; exact ⟨.laxL h d⟩

theorem std_mem {c : PLLFormula} (hδ : Flat δ) (hc : c ∈ K') (hc' : OrFree c) (hU : std c ∈ U) :
    std c ∈ N :=
  hN.mem_of hU fun ⟨d⟩ => ⟨.bounded hc hc' hδ d⟩

theorem lin_mem {α β : PLLFormula} (hδ : OrFree δ) (hα : α ∈ K) (hβ : β ∈ K) (fα : Flat α)
    (fβ : Flat β) (h₁ : PLLFormula.ifThen α β ∈ U) (h₂ : PLLFormula.ifThen β α ∈ U) :
    PLLFormula.ifThen α β ∈ N ∨ PLLFormula.ifThen β α ∈ N := by
  by_contra hc
  obtain ⟨n₁, n₂⟩ := not_or.1 hc
  obtain ⟨d₁⟩ := hN.max _ h₁ n₁
  obtain ⟨d₂⟩ := hN.max _ h₂ n₂
  exact hN.nd ⟨.lin hα hβ fα fβ hδ d₁ d₂⟩

theorem delay_mem {α β : PLLFormula} (hδ : OrFree δ) (hα : α ∈ K) (hβ : β ∈ K) (fα : Flat α)
    (fβ : Flat β) (h₁ : dL α β ∈ U) (h₂ : dR α β ∈ U) :
    dL α β ∈ N ∨ dR α β ∈ N := by
  by_contra hc
  obtain ⟨n₁, n₂⟩ := not_or.1 hc
  obtain ⟨d₁⟩ := hN.max _ h₁ n₁
  obtain ⟨d₂⟩ := hN.max _ h₂ n₂
  exact hN.nd ⟨.delay hα hβ fα fβ hδ d₁ d₂⟩

end Saturated

end Canon

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Classical.choice, Quot.sound]
