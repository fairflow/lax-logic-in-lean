import LaxLogic.PLL.PST.Statements

/-!
# PST: *split* and *linear* are independent of the other six schemas

2026-12-18.  Two goals of `LaxLogic/PLL/PST/Statements.lean`, each by a
model.  The two models are those of the campaign's brief for stage 2
(`LaxLogic/PLL/PST/campaign/brief-2-1.md`, task F).

* `independent_split : Independent .split`.  Truth at a world of a frame
  (`Tr`, `CircuitFrames.lean`) is closed under the rules of `LaxND`
  (`tr_sound`), and every instance of the six other schemas is true at every
  world of every frame (`trueIn_inst`).  So what is derivable without *split*
  is true in every frame (`trueIn_of_derivableWithout_split`).  The instance

      (std s ↠ s ∨ std t) ↠ (std s ↠ s) ∨ (std s ↠ std t)

  of *split* is false at the waiting world `∅` of the frame
  `𝒞 = {∅, {s}, {s, t}}`, `ℰ = {∅, {s}}` (`not_tr_χsplit`).

* `independent_linear : Independent .linear`.  A constraint model `M5` on
  the five nonempty up-sets of the order `r < m₁, m₂ < t`.  Every instance
  of the six other schemas is forced at every world (`force_inst`), so what
  is derivable without *linear* is forced at every world
  (`force_of_derivableWithout_linear`).  The instance

      [p ↠ q | q ↠ p] s

  of *linear* is not forced at the world of all four points
  (`not_force_χlin`).  In `M5`, `◯χ` holds at a world iff `χ` holds at `{t}`
  (`force_somehow_iff`), and an `∨`-free formula that holds at two worlds
  holds at their union (`force_inf`).

Notation: `¬A` is `A ↠ ⊥`, `std C` is `¬¬C ↠ ◯C`, `[X | Y] D` is
`(X ↠ D) ↠ ((Y ↠ D) ↠ D)`.
-/

open PLLFormula

namespace PLLND.PST.IndepModels
open PLLND.Circuits

/-! ## 1. Truth in a frame -/

/-- What `LaxND` derives from formulas true at a world of a frame is true at
that world.  The worlds are `(true, X)` with `X ∈ 𝒞` and `(false, X)` with
`X ∈ ℰ`. -/
theorem tr_sound {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ)
    {Γ : List PLLFormula} {φ : PLLFormula} (p : LaxND Γ φ) :
    ∀ (m : Bool) (X : Finset String), X ∈ 𝒞 → (m = false → X ∈ ℰ) →
      (∀ χ ∈ Γ, Tr 𝒞 ℰ χ m X) → Tr 𝒞 ℰ φ m X := by
  induction p with
  | @iden Γ φ h => exact fun m X _ _ hΓ => hΓ φ h
  | @falsoElim Γ φ _ ih => exact fun m X hX hE hΓ => (ih m X hX hE hΓ).elim
  | @impIntro Γ φ ψ _ ih =>
      intro m X hX hE hΓ
      refine ⟨fun Y hY hXY hφ => ih true Y hY (fun h => Bool.noConfusion h) fun χ hχ => ?_,
        fun hm Y hY hXY hφ => ih false Y (hF.2 hY) (fun _ => hY) fun χ hχ => ?_⟩
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · exact hφ
        · exact Tr.mono hF χ hXY hY (fun _ => rfl) (hΓ χ hχ)
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · exact hφ
        · exact Tr.mono hF χ hXY (hF.2 hY) (fun h => hm.symm.trans h) (hΓ χ hχ)
  | @impElim Γ φ ψ _ _ ih₁ ih₂ =>
      intro m X hX hE hΓ
      have h₁ := ih₁ m X hX hE hΓ
      have h₂ := ih₂ m X hX hE hΓ
      cases m with
      | true => exact h₁.1 X hX (Finset.Subset.refl X) h₂
      | false => exact h₁.2 rfl X (hE rfl) (Finset.Subset.refl X) h₂
  | @andIntro Γ φ ψ _ _ ih₁ ih₂ =>
      exact fun m X hX hE hΓ => ⟨ih₁ m X hX hE hΓ, ih₂ m X hX hE hΓ⟩
  | @andElim1 Γ φ ψ _ ih => exact fun m X hX hE hΓ => (ih m X hX hE hΓ).1
  | @andElim2 Γ φ ψ _ ih => exact fun m X hX hE hΓ => (ih m X hX hE hΓ).2
  | @orIntro1 Γ φ ψ _ ih => exact fun m X hX hE hΓ => .inl (ih m X hX hE hΓ)
  | @orIntro2 Γ φ ψ _ ih => exact fun m X hX hE hΓ => .inr (ih m X hX hE hΓ)
  | @orElim Γ φ ψ χ _ _ _ ih₀ ih₁ ih₂ =>
      intro m X hX hE hΓ
      rcases ih₀ m X hX hE hΓ with h | h
      · exact ih₁ m X hX hE fun χ' hχ' => by
          rcases List.mem_cons.1 hχ' with rfl | hχ'
          · exact h
          · exact hΓ χ' hχ'
      · exact ih₂ m X hX hE fun χ' hχ' => by
          rcases List.mem_cons.1 hχ' with rfl | hχ'
          · exact h
          · exact hΓ χ' hχ'
  | @laxIntro Γ φ _ ih =>
      intro m X hX hE hΓ
      have h := ih m X hX hE hΓ
      cases m with
      | true => exact .inl ⟨rfl, X, hX, Finset.Subset.refl X, h⟩
      | false => exact .inr ⟨rfl, h⟩
  | @laxElim Γ φ ψ _ _ ih₁ ih₂ =>
      intro m X hX hE hΓ
      rcases ih₁ m X hX hE hΓ with ⟨rfl, Y, hY, hXY, hφ⟩ | ⟨rfl, hφ⟩
      · have h := ih₂ true Y hY (fun h => Bool.noConfusion h) fun χ hχ => by
          rcases List.mem_cons.1 hχ with rfl | hχ
          · exact hφ
          · exact Tr.mono hF χ hXY hY (fun _ => rfl) (hΓ χ hχ)
        rcases h with ⟨_, Z, hZ, hYZ, hψ⟩ | ⟨h, _⟩
        · exact .inl ⟨rfl, Z, hZ, hXY.trans hYZ, hψ⟩
        · exact Bool.noConfusion h
      · exact ih₂ false X hX hE fun χ hχ => by
          rcases List.mem_cons.1 hχ with rfl | hχ
          · exact hφ
          · exact hΓ χ hχ

/-- An instance of a schema is an axiom of `CirD`. -/
theorem inst_cax {s : Schema} {χ : PLLFormula} (h : InstOf s χ) : CAx χ := by
  cases h with
  | noFail => exact .noFail
  | orDist φ ψ => exact .orDist φ ψ
  | split φ ψ hA => exact .split φ ψ hA
  | linear hα hβ hD => exact .linear hα hβ hD
  | delay hα hβ hD => exact .delay hα hβ hD
  | wait hA hC hD => exact .wait hA hC hD
  | bounded hα hC => exact .bounded hα hC

theorem orFree_std {C : PLLFormula} (h : OrFree C) : OrFree (std C) :=
  ⟨⟨⟨h, trivial⟩, trivial⟩, h⟩

theorem orFree_byCases {X Y D : PLLFormula} (hX : OrFree X) (hY : OrFree Y) (hD : OrFree D) :
    OrFree (byCases' X Y D) :=
  ⟨⟨hX, hD⟩, ⟨hY, hD⟩, hD⟩

/-- `◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ` is true at every world of every frame. -/
theorem tr_orDist (𝒞 ℰ : Finset (Finset String)) (φ ψ : PLLFormula) (m : Bool)
    (X : Finset String) :
    Tr 𝒞 ℰ (.ifThen (.somehow (.or φ ψ)) (.or (.somehow φ) (.somehow ψ))) m X := by
  refine ⟨fun Y _ _ h => ?_, fun _ Y _ _ h => ?_⟩
  · rcases h with ⟨_, Z, hZ, hYZ, h | h⟩ | ⟨h, _⟩
    · exact .inl (.inl ⟨rfl, Z, hZ, hYZ, h⟩)
    · exact .inr (.inl ⟨rfl, Z, hZ, hYZ, h⟩)
    · exact Bool.noConfusion h
  · rcases h with ⟨h, _⟩ | ⟨_, h | h⟩
    · exact Bool.noConfusion h
    · exact .inl (.inr ⟨rfl, h⟩)
    · exact .inr (.inr ⟨rfl, h⟩)

/-- Every instance of a schema other than *split* is true at every world of
every frame: the `∨`-free ones because they are valid, *orDist* by
`tr_orDist`. -/
theorem trueIn_inst {s : Schema} {χ : PLLFormula} (hs : s ≠ .split) (h : InstOf s χ)
    {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) : TrueIn 𝒞 ℰ χ := by
  have key : OrFree χ → TrueIn 𝒞 ℰ χ := fun hχ =>
    trueIn_of_force hχ (cax_sound (inst_cax h) _) hF
  cases h with
  | noFail => exact key ⟨trivial, trivial⟩
  | orDist φ ψ =>
      exact ⟨fun X _ => tr_orDist 𝒞 ℰ φ ψ true X, fun X _ => tr_orDist 𝒞 ℰ φ ψ false X⟩
  | split φ ψ hA => exact absurd rfl hs
  | linear hα hβ hD => exact key (orFree_byCases ⟨hα.1, hβ.1⟩ ⟨hβ.1, hα.1⟩ hD)
  | delay hα hβ hD => exact key (orFree_byCases ⟨hα.1, hβ.1⟩ ⟨⟨hα.1, hβ.1⟩, hα.1⟩ hD)
  | wait hA hC hD => exact key ⟨hA, orFree_byCases hA (orFree_std hC) hD⟩
  | bounded hα hC => exact key ⟨⟨orFree_std hC, hα.1⟩, hα.1⟩

/-- What is derivable without *split* is true at every world of every frame. -/
theorem trueIn_of_derivableWithout_split {φ : PLLFormula} (h : DerivableWithout .split φ)
    {𝒞 ℰ : Finset (Finset String)} (hF : IsFrame 𝒞 ℰ) : TrueIn 𝒞 ℰ φ := by
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := h
  have hΔ' : ∀ χ ∈ Δ, TrueIn 𝒞 ℰ χ := fun χ hχ =>
    (hΔ χ hχ).elim fun _ hs' => trueIn_inst hs'.1 hs'.2 hF
  exact ⟨fun X hX => tr_sound hF p true X hX (fun h => Bool.noConfusion h)
      fun χ hχ => (hΔ' χ hχ).1 X hX,
    fun X hX => tr_sound hF p false X (hF.2 hX) (fun _ => hX) fun χ hχ => (hΔ' χ hχ).2 X hX⟩

/-! ## 2. *split* -/

/-- The states `∅ ⊆ {s} ⊆ {s, t}`. -/
def 𝒞s : Finset (Finset String) := {∅, {"s"}, {"s", "t"}}

/-- Waiting is possible in `∅` and in `{s}`. -/
def ℰs : Finset (Finset String) := {∅, {"s"}}

/-- `(std s ↠ s ∨ std t) ↠ (std s ↠ s) ∨ (std s ↠ std t)`. -/
def χsplit : PLLFormula :=
  .ifThen (.ifThen (std (.prop "s")) (.or (.prop "s") (std (.prop "t"))))
    (.or (.ifThen (std (.prop "s")) (.prop "s")) (.ifThen (std (.prop "s")) (std (.prop "t"))))

theorem isFrame_s : IsFrame 𝒞s ℰs := by decide

/-- The instance is false at the waiting world `∅`. -/
theorem not_tr_χsplit : ¬ Tr 𝒞s ℰs χsplit false ∅ := by decide

/-- ***split* is independent** of the other six schemas. -/
theorem independent_split : Independent .split :=
  ⟨χsplit, .split _ _ (orFree_std trivial), fun h =>
    not_tr_χsplit ((trueIn_of_derivableWithout_split h isFrame_s).2 ∅ (by decide))⟩

/-! ## 3. *linear* -/

/-- The five nonempty up-sets of the order `r < m₁, m₂ < t`: `t` is `{t}`,
`a` is `{m₁, t}`, `b` is `{m₂, t}`, `m` is `{m₁, m₂, t}`, and `r` is the set
of all four points. -/
inductive W5 where
  | t | a | b | m | r
  deriving DecidableEq

/-- `U.le V`: `V ⊆ U`. -/
def W5.le : W5 → W5 → Bool
  | .r, _ => true
  | _, .t => true
  | .m, .m => true
  | .m, .a => true
  | .m, .b => true
  | .a, .a => true
  | .b, .b => true
  | _, _ => false

/-- `U.inf V`: `U ∪ V`. -/
def W5.inf : W5 → W5 → W5
  | .t, v => v
  | v, .t => v
  | .r, _ => .r
  | _, .r => .r
  | .a, .a => .a
  | .b, .b => .b
  | _, _ => .m

theorem W5.le_refl (w : W5) : w.le w = true := by cases w <;> rfl

theorem W5.le_trans {w v u : W5} : w.le v = true → v.le u = true → w.le u = true := by
  cases w <;> cases v <;> cases u <;> decide

theorem W5.le_top (w : W5) : w.le .t = true := by cases w <;> rfl

theorem W5.inf_le_left (v₁ v₂ : W5) : (v₁.inf v₂).le v₁ = true := by
  cases v₁ <;> cases v₂ <;> rfl

theorem W5.inf_le_right (v₁ v₂ : W5) : (v₁.inf v₂).le v₂ = true := by
  cases v₁ <;> cases v₂ <;> rfl

theorem W5.le_inf {u v₁ v₂ : W5} : u.le v₁ = true → u.le v₂ = true →
    u.le (v₁.inf v₂) = true := by
  cases u <;> cases v₁ <;> cases v₂ <;> decide

/-- A set of worlds `{V | V ⊆ U}` that contains `{m₁, t}` and `{m₂, t}`
contains their union. -/
theorem W5.le_union (g : W5) : g.le .a = true → g.le .b = true → g.le .m = true := by
  cases g <;> decide

/-- An atom holds at the up-sets inside `gen x`: `p` at `m₁` and `t`, `q` at
`m₂` and `t`, `s` at `m₁`, `m₂` and `t`, every other atom at all four
points. -/
def gen (x : String) : W5 :=
  if x = "p" then .a else if x = "q" then .b else if x = "s" then .m else .r

/-- The model: `Rᵢ U V` is `V ⊆ U`; `Rₘ` goes from `U` to `U` and to `{t}`;
no world is fallible. -/
abbrev M5 : ConstraintModel where
  W := W5
  Ri w v := w.le v = true
  Rm w v := v = w ∨ v = .t
  F := ∅
  V x := {w | (gen x).le w = true}
  refl_i := W5.le_refl
  trans_i := W5.le_trans
  refl_m _ := .inl rfl
  trans_m := by
    rintro w v u (rfl | rfl) (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inr rfl
  sub_mi := by
    rintro w v (rfl | rfl)
    · exact W5.le_refl _
    · exact W5.le_top _
  hered_F _ h := h
  hered_V h hw := W5.le_trans hw h
  full_F h := h.elim

/-- `◯χ` holds at a world iff `χ` holds at `{t}`. -/
theorem force_somehow_iff (w : W5) (χ : PLLFormula) :
    M5.force w (.somehow χ) ↔ M5.force .t χ := by
  constructor
  · intro h
    obtain ⟨u, rfl | rfl, h⟩ := h .t (W5.le_top w)
    · exact h
    · exact h
  · exact fun h v _ => ⟨.t, .inr rfl, h⟩

/-- `¬χ` holds at a world iff `χ` does not hold at `{t}`. -/
theorem force_not_iff (w : W5) (χ : PLLFormula) :
    M5.force w (notPLL χ) ↔ ¬ M5.force .t χ := by
  constructor
  · exact fun h hχ => Set.notMem_empty _ (h .t (W5.le_top w) hχ)
  · exact fun h v _ hχ => (h (M5.force_hered (W5.le_top v) hχ)).elim

/-- `¬¬C ↠ ◯C` holds at every world. -/
theorem force_std (w : W5) (C : PLLFormula) : M5.force w (std C) := by
  intro v _ h
  refine (force_somehow_iff v C).2 ?_
  by_contra hC
  exact (force_not_iff v (notPLL C)).1 h ((force_not_iff .t C).2 hC)

/-- An `∨`-free formula that holds at `{m₁, t}` and at `{m₂, t}` holds at
their union. -/
theorem force_join (χ : PLLFormula) : OrFree χ →
    M5.force .a χ → M5.force .b χ → M5.force .m χ := by
  induction χ with
  | prop x => exact fun _ ha hb => W5.le_union (gen x) ha hb
  | falsePLL => exact fun _ ha _ => (Set.notMem_empty _ ha).elim
  | and φ ψ ihφ ihψ => exact fun hA ha hb => ⟨ihφ hA.1 ha.1 hb.1, ihψ hA.2 ha.2 hb.2⟩
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA ha hb v hv hφ
      cases v with
      | t => exact ha .t rfl hφ
      | a => exact ha .a rfl hφ
      | b => exact hb .b rfl hφ
      | m =>
          exact ihψ hA.2 (ha .a rfl (M5.force_hered (w := .m) (v := .a) rfl hφ))
            (hb .b rfl (M5.force_hered (w := .m) (v := .b) rfl hφ))
      | r => exact absurd (hv : W5.le .m .r = true) (by decide)
  | somehow φ _ =>
      exact fun _ ha _ => (force_somehow_iff .m φ).2 ((force_somehow_iff .a φ).1 ha)

/-- An `∨`-free formula that holds at two worlds holds at their union. -/
theorem force_inf {A : PLLFormula} (hA : OrFree A) (v₁ v₂ : W5) :
    M5.force v₁ A → M5.force v₂ A → M5.force (v₁.inf v₂) A := by
  intro f₁ f₂
  cases v₁ <;> cases v₂ <;>
    first
      | exact f₁
      | exact f₂
      | exact force_join A hA f₁ f₂
      | exact force_join A hA f₂ f₁

/-- `(A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ)` holds at every world, for `∨`-free `A`. -/
theorem force_split {A : PLLFormula} (φ ψ : PLLFormula) (hA : OrFree A) (w : W5) :
    M5.force w (.ifThen (.ifThen A (.or φ ψ)) (.or (.ifThen A φ) (.ifThen A ψ))) := by
  intro u _ h
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.1 hcon
  obtain ⟨v₁, hv₁, hA₁, hφ⟩ : ∃ v, M5.Ri u v ∧ M5.force v A ∧ ¬ M5.force v φ := by
    by_contra hno
    exact h₁ fun v hv hAv => by
      by_contra hφ
      exact hno ⟨v, hv, hAv, hφ⟩
  obtain ⟨v₂, hv₂, hA₂, hψ⟩ : ∃ v, M5.Ri u v ∧ M5.force v A ∧ ¬ M5.force v ψ := by
    by_contra hno
    exact h₂ fun v hv hAv => by
      by_contra hψ
      exact hno ⟨v, hv, hAv, hψ⟩
  rcases h (v₁.inf v₂) (W5.le_inf hv₁ hv₂) (force_inf hA v₁ v₂ hA₁ hA₂) with h | h
  · exact hφ (M5.force_hered (W5.inf_le_left v₁ v₂) h)
  · exact hψ (M5.force_hered (W5.inf_le_right v₁ v₂) h)

/-- Every instance of a schema other than *linear* is forced at every world
of `M5`. -/
theorem force_inst {s : Schema} {χ : PLLFormula} (hs : s ≠ .linear) (h : InstOf s χ) :
    ∀ w : W5, M5.force w χ := by
  cases h with
  | noFail =>
      exact fun w => (force_not_iff w _).2 fun h =>
        Set.notMem_empty _ ((force_somehow_iff .t .falsePLL).1 h)
  | orDist φ ψ =>
      intro w v _ h
      exact Or.imp (force_somehow_iff v φ).2 (force_somehow_iff v ψ).2
        ((force_somehow_iff v (.or φ ψ)).1 h)
  | split φ ψ hA => exact force_split φ ψ hA
  | linear hα hβ hD => exact absurd rfl hs
  | @delay α β D hα hβ hD =>
      intro w v₁ _ h₁ v₂ h₁₂ h₂
      by_cases hc : M5.force v₂ (.ifThen (.somehow α) (.somehow β))
      · exact h₁ v₂ h₁₂ hc
      · refine h₂ v₂ (W5.le_refl v₂) fun u _ _ => (force_somehow_iff u α).2 ?_
        by_contra hα'
        exact hc fun u _ hu => absurd ((force_somehow_iff u α).1 hu) hα'
  | @wait A C D hA hC hD =>
      exact fun w v₀ _ _ v₁ _ _ v₂ _ h₂ => h₂ v₂ (W5.le_refl v₂) (force_std v₂ C)
  | @bounded α C hα hC => exact fun w v _ h => h v (W5.le_refl v) (force_std v C)

/-- What is derivable without *linear* is forced at every world of `M5`. -/
theorem force_of_derivableWithout_linear {φ : PLLFormula} (h : DerivableWithout .linear φ)
    (w : W5) : M5.force w φ := by
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := h
  exact soundness p M5 w fun χ hχ => (hΔ χ hχ).elim fun _ hs' => force_inst hs'.1 hs'.2 w

/-- `[p ↠ q | q ↠ p] s`. -/
def χlin : PLLFormula :=
  byCases' (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p")) (.prop "s")

/-- The instance is not forced at the world of all four points. -/
theorem not_force_χlin : ¬ M5.force .r χlin := by
  intro h
  have h₁ : M5.force .r (.ifThen (.ifThen (.prop "p") (.prop "q")) (.prop "s")) := by
    intro v _ hv
    cases v with
    | t => exact (by decide : (gen "s").le .t = true)
    | a => exact (by decide : (gen "s").le .a = true)
    | b => exact (by decide : (gen "s").le .b = true)
    | m => exact (by decide : (gen "s").le .m = true)
    | r =>
        have hq : (gen "q").le .a = true := hv .a rfl (by decide : (gen "p").le .a = true)
        exact absurd hq (by decide)
  have h₂ : M5.force .r (.ifThen (.ifThen (.prop "q") (.prop "p")) (.prop "s")) := by
    intro v _ hv
    cases v with
    | t => exact (by decide : (gen "s").le .t = true)
    | a => exact (by decide : (gen "s").le .a = true)
    | b => exact (by decide : (gen "s").le .b = true)
    | m => exact (by decide : (gen "s").le .m = true)
    | r =>
        have hp : (gen "p").le .b = true := hv .b rfl (by decide : (gen "q").le .b = true)
        exact absurd hp (by decide)
  have hs : (gen "s").le .r = true := h .r rfl h₁ .r rfl h₂
  exact absurd hs (by decide)

/-- ***linear* is independent** of the other six schemas. -/
theorem independent_linear : Independent .linear :=
  ⟨χlin, .linear ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial, fun h =>
    not_force_χlin (force_of_derivableWithout_linear h .r)⟩

end PLLND.PST.IndepModels

#axioms_within PLLND.PST.IndepModels.independent_split [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.IndepModels.independent_linear [propext, Classical.choice, Quot.sound]
