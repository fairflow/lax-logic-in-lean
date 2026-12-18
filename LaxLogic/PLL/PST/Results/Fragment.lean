import LaxLogic.PLL.PST.Statements

/-!
# PST: the `◯`-free fragment (task C of the campaign's stage 2)

The `◯`-free part of the logic of all circuits is axiomatised over
intuitionistic propositional logic by `◯`-free instances of *split* and
*linear* (`IAx`), and by Mendler's two schemes (`MAx`).

* `conservative`: for `◯`-free `Γ` and `φ`, `CirD Γ φ → IpcD IAx Γ φ`.
* `fragmentComplete : FragmentComplete`.
* `fragmentCompleteFor : PSTComplete → FragmentCompleteFor`.
* `mendlerConjecture : PSTCompleteInjective → MendlerLinSound → MendlerConjecture`.

Beyond the brief (section 8):

* `lin_iax`: every instance of Mendler's second scheme is derivable in IPC from
  `IAx`; so `max_iff_iax : IpcD MAx Γ φ ↔ IpcD IAx Γ φ`.
* `mendlerConjecture_of_complete : PSTCompleteInjective → MendlerConjecture`:
  the hypothesis `MendlerLinSound` is not needed.
* `fragmentComplete_max`: for `◯`-free `φ`, `IpcD MAx ∅ φ ↔ UnboundedValid φ`,
  with no hypothesis.

The proof of `conservative` is by an interpretation `T` of the whole language
in its `◯`-free part (the operator's design, brief 2-1, task C):

    T p = p     T ⊥ = ⊥     T commutes with ∧, ∨, ↠
    T (◯φ) = orList ((nf (T φ)).map fun α => ¬¬α)

with `nf` the normal form of `CircuitComplete.lean`.  Sections:

1. derived rules for IPC with axiom instances (`ID Ax Γ φ`, which is `IpcD`);
2. the normal form in the fragment (`nf_equivI`, `nf_single`);
3. `orList`, `T`, and what `T` does to `◯`-free and to `∨`-free formulas;
4. the two lax rules under `T` (`T_laxIntro`, `T_laxElim`);
5. the images of the seven schemas (`T_cax`);
6. the induction (`T_sound`) and conservativity (`conservative`);
7. soundness of the schemes, and the three goals;
8. Mendler's second scheme from `IAx` (`lin_iax`), and what follows.

`conservative`, `lin_iax` and what is built from them alone are syntactic and
do not use `Classical.choice`; it enters the goals only with the soundness and
completeness of `CirD` (`cirD_sound`, `cirD_iff`).

Notation of the comments: `¬A` is `A ↠ ⊥`; `[X | Y] D` is `byCases' X Y D`.
-/

open PLLFormula

namespace PLLND.PST.Fragment
open PLLND.Circuits

/-! ## 1. Derivations in IPC from a set and instances of schemes -/

/-- Weakening, exchange and contraction for `IPLND`. -/
theorem ipl_rename {Γ : List PLLFormula} {φ : PLLFormula} (p : IPLND Γ φ) :
    ∀ Γ' : List PLLFormula, (∀ ψ ∈ Γ, ψ ∈ Γ') → IPLND Γ' φ := by
  have cons : ∀ {Γ Γ' : List PLLFormula} {χ : PLLFormula}, (∀ ψ ∈ Γ, ψ ∈ Γ') →
      ∀ ψ ∈ χ :: Γ, ψ ∈ χ :: Γ' := fun H ψ h =>
    List.mem_cons.2 ((List.mem_cons.1 h).imp_right (H ψ))
  induction p with
  | iden h => exact fun _ H => .iden (H _ h)
  | falsoElim φ _ ih => exact fun _ H => .falsoElim φ (ih _ H)
  | impIntro _ ih => exact fun _ H => .impIntro (ih _ (cons H))
  | impElim _ _ ih₁ ih₂ => exact fun _ H => .impElim (ih₁ _ H) (ih₂ _ H)
  | andIntro _ _ ih₁ ih₂ => exact fun _ H => .andIntro (ih₁ _ H) (ih₂ _ H)
  | andElim1 _ ih => exact fun _ H => .andElim1 (ih _ H)
  | andElim2 _ ih => exact fun _ H => .andElim2 (ih _ H)
  | orIntro1 _ ih => exact fun _ H => .orIntro1 (ih _ H)
  | orIntro2 _ ih => exact fun _ H => .orIntro2 (ih _ H)
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      exact fun _ H => .orElim (ih₀ _ H) (ih₁ _ (cons H)) (ih₂ _ (cons H))

/-- Derivable in IPC from `Γ` and instances of `Ax`.  This is `IpcD` of
`Statements.lean`, under a name of this namespace, so that the derived rules
below can be written with a dot. -/
def ID (Ax : PLLFormula → Prop) (Γ : Set PLLFormula) (φ : PLLFormula) : Prop := IpcD Ax Γ φ

/-- `¬¬α`. -/
abbrev dn (α : PLLFormula) : PLLFormula := notPLL (notPLL α)

/-- `insert A Γ ⊆ insert A Γ'`.  (Mathlib's `Set.insert_subset_insert` is proved by
`grind` and depends on `Classical.choice`; with this one, and `nf_ne'` below,
`conservative` does not.) -/
theorem insert_mono {A : PLLFormula} {Γ Γ' : Set PLLFormula} (h : Γ ⊆ Γ') :
    insert A Γ ⊆ insert A Γ' :=
  fun _ hx => Or.imp_right (fun hm => h hm) hx

namespace ID
variable {Ax : PLLFormula → Prop} {Γ Γ' : Set PLLFormula} {A B C χ φ : PLLFormula}

theorem mono (h : Γ ⊆ Γ') : ID Ax Γ φ → ID Ax Γ' φ
  | ⟨Δ, hΔ, p⟩ => ⟨Δ, fun _ hχ => (hΔ _ hχ).imp_left fun hm => h hm, p⟩

theorem hyp (h : φ ∈ Γ) : ID Ax Γ φ :=
  ⟨[φ], fun _ hχ => .inl (List.mem_singleton.1 hχ ▸ h), .iden (List.mem_singleton.2 rfl)⟩

theorem ax (h : Ax φ) : ID Ax Γ φ :=
  ⟨[φ], fun _ hχ => .inr (List.mem_singleton.1 hχ ▸ h), .iden (List.mem_singleton.2 rfl)⟩

theorem mp : ID Ax Γ (.ifThen A B) → ID Ax Γ A → ID Ax Γ B
  | ⟨Δ, hΔ, p⟩, ⟨Δ', hΔ', q⟩ => ⟨Δ ++ Δ', fun χ hχ =>
      (List.mem_append.1 hχ).elim (hΔ χ) (hΔ' χ),
      .impElim (ipl_rename p _ fun _ h => List.mem_append_left _ h)
        (ipl_rename q _ fun _ h => List.mem_append_right _ h)⟩

theorem ded : ID Ax (insert A Γ) B → ID Ax Γ (.ifThen A B)
  | ⟨Δ, hΔ, p⟩ => by
      refine ⟨Δ.filter (· ≠ A), fun χ hχ => ?_, .impIntro (ipl_rename p _ fun χ hχ => ?_)⟩
      · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hχ
        exact (hΔ χ h₁).imp_left fun h => h.resolve_left (of_decide_eq_true h₂)
      · by_cases h : χ = A
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hχ, decide_eq_true h⟩)

theorem cut (h : ID Ax Γ A) (h' : ID Ax (insert A Γ) B) : ID Ax Γ B := (ded h').mp h

/-- Any IPC derivation from derivable premisses. -/
theorem nd : ∀ {Δ : List PLLFormula} {φ : PLLFormula}, IPLND Δ φ →
    (∀ χ ∈ Δ, ID Ax Γ χ) → ID Ax Γ φ
  | [], _, p, _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, p⟩
  | χ :: _, _, p, h => (nd (.impIntro p) fun _ hχ => h _ (List.mem_cons_of_mem _ hχ)).mp
      (h χ (List.mem_cons_self ..))

theorem nd₁ (p : IPLND [A] φ) (h : ID Ax Γ A) : ID Ax Γ φ :=
  nd p fun _ hχ => List.mem_singleton.1 hχ ▸ h

theorem nd₂ (p : IPLND [A, B] φ) (h : ID Ax Γ A) (h' : ID Ax Γ B) : ID Ax Γ φ :=
  nd p fun χ hχ => by
    rcases List.mem_cons.1 hχ with rfl | hχ
    · exact h
    · exact List.mem_singleton.1 hχ ▸ h'

theorem and_intro (h : ID Ax Γ A) (h' : ID Ax Γ B) : ID Ax Γ (.and A B) :=
  nd₂ (.andIntro (.iden (by simp)) (.iden (by simp))) h h'
theorem and_left (h : ID Ax Γ (.and A B)) : ID Ax Γ A :=
  nd₁ (.andElim1 (ψ := B) (.iden (by simp))) h
theorem and_right (h : ID Ax Γ (.and A B)) : ID Ax Γ B :=
  nd₁ (.andElim2 (φ := A) (.iden (by simp))) h
theorem exfalso (h : ID Ax Γ .falsePLL) : ID Ax Γ A := nd₁ (.falsoElim _ (.iden (by simp))) h
theorem self : ID Ax (insert A Γ) A := hyp (Set.mem_insert _ _)
theorem wk (h : ID Ax Γ B) : ID Ax (insert A Γ) B := mono (Set.subset_insert _ _) h
theorem or_left (h : ID Ax Γ A) : ID Ax Γ (.or A B) := nd₁ (.orIntro1 (.iden (by simp))) h
theorem or_right (h : ID Ax Γ B) : ID Ax Γ (.or A B) := nd₁ (.orIntro2 (.iden (by simp))) h

theorem or_elim (h : ID Ax Γ (.or A B)) (h₁ : ID Ax (insert A Γ) χ)
    (h₂ : ID Ax (insert B Γ) χ) : ID Ax Γ χ := by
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

/-- Change of schemes: if every instance of `Ax` is derivable from `Ax'`. -/
theorem ofAx {Ax' : PLLFormula → Prop} (hAx : ∀ χ, Ax χ → ID Ax' ∅ χ) :
    ID Ax Γ φ → ID Ax' Γ φ
  | ⟨_, hΔ, p⟩ => nd p fun χ hχ => (hΔ χ hχ).elim hyp fun h =>
      (hAx χ h).mono (Set.empty_subset _)

/-! ### Double negation -/

/-- `A ⊢ ¬¬A`. -/
theorem dni (h : ID Ax Γ A) : ID Ax Γ (dn A) := ded (self.mp h.wk)

/-- `¬¬A, A ↠ ¬¬B ⊢ ¬¬B`. -/
theorem dn_bind (h₁ : ID Ax Γ (dn A)) (h₂ : ID Ax Γ (.ifThen A (dn B))) : ID Ax Γ (dn B) :=
  ded (h₁.wk.mp (ded ((h₂.wk.wk.mp self).mp self.wk)))

/-- `A ↠ B ⊢ ¬¬A ↠ ¬¬B`. -/
theorem dn_map (h : ID Ax Γ (.ifThen A B)) : ID Ax Γ (.ifThen (dn A) (dn B)) :=
  ded (dn_bind self (ded (dni (h.wk.wk.mp self))))

/-- `A ↠ ¬A ⊢ ¬A`. -/
theorem neg_of_imp_neg (h : ID Ax Γ (.ifThen A (notPLL A))) : ID Ax Γ (notPLL A) :=
  ded ((h.wk.mp self).mp self)

/-- `¬A ↠ A ⊢ ¬¬A`. -/
theorem dn_of_neg_imp (h : ID Ax Γ (.ifThen (notPLL A) A)) : ID Ax Γ (dn A) :=
  ded (self.mp (h.wk.mp self))

/-- `¬A ⊢ ¬¬A ↠ B`. -/
theorem dn_imp_of_neg (h : ID Ax Γ (notPLL A)) : ID Ax Γ (.ifThen (dn A) B) :=
  ded (exfalso (self.mp h.wk))

/-- `A ⊢ B ↠ A`. -/
theorem imp_const (h : ID Ax Γ A) : ID Ax Γ (.ifThen B A) := ded h.wk

/-! ### Finite disjunctions -/

theorem bigOr_intro : ∀ {l : List PLLFormula}, A ∈ l → ID Ax Γ A → ID Ax Γ (bigOr l)
  | _ :: _, h, h' => (List.mem_cons.1 h).elim (fun e => e ▸ or_left h')
      fun h => or_right (bigOr_intro h h')

theorem bigOr_elim : ∀ {l : List PLLFormula} {Γ : Set PLLFormula}, ID Ax Γ (bigOr l) →
    (∀ A ∈ l, ID Ax (insert A Γ) χ) → ID Ax Γ χ
  | [], _, h, _ => exfalso h
  | A :: l, _, h, h' => or_elim h (h' A (List.mem_cons_self ..))
      (bigOr_elim (l := l) self fun B hB => mono
        (insert_mono (Set.subset_insert _ _)) (h' B (List.mem_cons_of_mem _ hB)))

end ID

theorem bigOr_isIPL : ∀ {l : List PLLFormula}, (∀ B ∈ l, isIPL B) → isIPL (bigOr l)
  | [], _ => trivial
  | B :: _, h => ⟨h B (List.mem_cons_self ..),
      bigOr_isIPL fun C hC => h C (List.mem_cons_of_mem _ hC)⟩

namespace ID
variable {Γ : Set PLLFormula} {A χ : PLLFormula}

/-- `A ↠ β₁ ∨ … ∨ βₙ` gives some `A ↠ βᵢ`, for flat `A` and `◯`-free `βᵢ`: the
scheme *split* of `IAx`, used once for each disjunct. -/
theorem split_bigOr (hA : Flat A) {l : List PLLFormula} (hl : ∀ B ∈ l, isIPL B) (hne : l ≠ [])
    (h : ID IAx Γ (.ifThen A (bigOr l))) (h' : ∀ B ∈ l, ID IAx (insert (.ifThen A B) Γ) χ) :
    ID IAx Γ χ := by
  have main : ∀ (l : List PLLFormula), (∀ B ∈ l, isIPL B) → ∀ (Γ : Set PLLFormula),
      ID IAx Γ (.ifThen A (bigOr l)) →
      (∀ B ∈ l, ID IAx (insert (.ifThen A B) Γ) χ) →
      ID IAx (insert (.ifThen A .falsePLL) Γ) χ → ID IAx Γ χ := by
    intro l
    induction l with
    | nil => exact fun _ Γ h _ h₀ => cut h h₀
    | cons B l ih =>
        intro hl Γ h h' h₀
        have hB : isIPL B := hl B (List.mem_cons_self ..)
        have hl' : ∀ C ∈ l, isIPL C := fun C hC => hl C (List.mem_cons_of_mem _ hC)
        refine or_elim ((ax (IAx.split hA hB (bigOr_isIPL hl'))).mp h)
          (h' B (List.mem_cons_self ..)) ?_
        exact ih hl' _ self (fun C hC => mono (insert_mono (Set.subset_insert _ _))
          (h' C (List.mem_cons_of_mem _ hC)))
          (mono (insert_mono (Set.subset_insert _ _)) h₀)
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ hne
  refine main l hl Γ h h' (cut (A := .ifThen A B) (ded (exfalso (self.wk.mp self))) ?_)
  exact mono (insert_mono (Set.subset_insert _ _)) (h' B hB)

end ID

/-! ## 2. The normal form in the fragment -/

theorem choices_isIPL {βs : List PLLFormula} (hβ : ∀ β ∈ βs, isIPL β) :
    ∀ αs : List PLLFormula, (∀ α ∈ αs, isIPL α) → ∀ γ ∈ choices αs βs, isIPL γ
  | [], _, γ, h => by rw [List.mem_singleton.1 h]; exact ⟨trivial, trivial⟩
  | α :: αs, hα, γ, h => by
      obtain ⟨β, hβ', γ', hγ', rfl⟩ := mem_choices.1 h
      exact ⟨⟨hα α (List.mem_cons_self ..), hβ β hβ'⟩,
        choices_isIPL hβ αs (fun α h => hα α (List.mem_cons_of_mem _ h)) γ' hγ'⟩

/-- The normal form of a `◯`-free formula is `◯`-free. -/
theorem nf_isIPL : ∀ φ, isIPL φ → ∀ α ∈ nf φ, isIPL α
  | .prop _, _, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .falsePLL, _, _, h => by rw [List.mem_singleton.1 h]; trivial
  | .and φ ψ, hi, _, h => by
      obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 h
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 h
      exact ⟨nf_isIPL φ hi.1 α hα, nf_isIPL ψ hi.2 β hβ⟩
  | .or φ ψ, hi, α, h => (List.mem_append.1 h).elim (nf_isIPL φ hi.1 α) (nf_isIPL ψ hi.2 α)
  | .ifThen φ ψ, hi, γ, h => choices_isIPL (nf_isIPL ψ hi.2) _ (nf_isIPL φ hi.1) γ h
  | .somehow _, hi, _, _ => hi.elim

/-- The members of the normal form of a `◯`-free formula are flat. -/
theorem nf_flat {φ : PLLFormula} (hφ : isIPL φ) {α : PLLFormula} (hα : α ∈ nf φ) : Flat α :=
  ⟨nf_orFree φ α hα, nf_isIPL φ hφ α hα⟩

theorem choices_ne {βs : List PLLFormula} (hβ : βs ≠ []) :
    ∀ αs : List PLLFormula, choices αs βs ≠ []
  | [] => List.cons_ne_nil _ _
  | α :: αs => by
      obtain ⟨β, hβ'⟩ := List.exists_mem_of_ne_nil _ hβ
      obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil _ (choices_ne hβ αs)
      exact List.ne_nil_of_mem (mem_choices.2 ⟨β, hβ', γ, hγ, rfl⟩)

/-- The normal form is not empty: `nf_ne` of `CircuitComplete.lean`, proved here
without `Exists.choose_spec`, so without `Classical.choice`. -/
theorem nf_ne' : ∀ φ : PLLFormula, nf φ ≠ []
  | .prop _ => List.cons_ne_nil _ _
  | .falsePLL => List.cons_ne_nil _ _
  | .and φ ψ => by
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (nf_ne' φ)
      obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (nf_ne' ψ)
      exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)
  | .or φ ψ => by
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (nf_ne' φ)
      exact List.ne_nil_of_mem (List.mem_append_left _ hα)
  | .ifThen φ ψ => choices_ne (nf_ne' ψ) (nf φ)
  | .somehow φ => by
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ (nf_ne' φ)
      exact List.ne_nil_of_mem (List.mem_map.2 ⟨α, hα, rfl⟩)

/-- Choosing a disjunct for every `α`. -/
theorem choices_elimI {βs : List PLLFormula} (hβ : ∀ β ∈ βs, isIPL β) (hne : βs ≠ [])
    {χ : PLLFormula} :
    ∀ (αs : List PLLFormula) {Γ : Set PLLFormula}, (∀ α ∈ αs, Flat α) →
      (∀ α ∈ αs, ID IAx Γ (.ifThen α (bigOr βs))) →
      (∀ γ ∈ choices αs βs, ID IAx (insert γ Γ) χ) → ID IAx Γ χ
  | [], _, _, _, h => .cut (.ded .self) (h _ (List.mem_singleton.2 rfl))
  | α :: αs, Γ, hα, hΓ, h => by
      refine ID.split_bigOr (hα α (List.mem_cons_self ..)) hβ hne (hΓ α (List.mem_cons_self ..))
        fun β hβ' => ?_
      refine choices_elimI hβ hne αs (fun α h => hα α (List.mem_cons_of_mem _ h))
        (fun α h => (hΓ α (List.mem_cons_of_mem _ h)).wk) fun γ hγ => ?_
      refine .cut (A := .and (.ifThen α β) γ) (.and_intro ID.self.wk .self) ?_
      exact (h _ (mem_choices.2 ⟨β, hβ', γ, hγ, rfl⟩)).mono
        (insert_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))

theorem choices_applyI {Ax : PLLFormula → Prop} {βs : List PLLFormula} :
    ∀ (αs : List PLLFormula), ∀ γ ∈ choices αs βs,
      ∀ α ∈ αs, ∃ β ∈ βs, ∀ Γ, ID Ax Γ γ → ID Ax Γ (.ifThen α β)
  | α' :: αs, _, h, α, hα => by
      obtain ⟨β, hβ, γ', hγ', rfl⟩ := mem_choices.1 h
      rcases List.mem_cons.1 hα with rfl | hα
      · exact ⟨β, hβ, fun _ h => h.and_left⟩
      · obtain ⟨β', hβ', h'⟩ := choices_applyI αs γ' hγ' α hα
        exact ⟨β', hβ', fun Γ h => h' Γ h.and_right⟩

/-- **The normal form in the fragment.**  A `◯`-free `φ` and the disjunction of
its normal form derive each other in IPC with `IAx`. -/
theorem nf_equivI (φ : PLLFormula) : isIPL φ → ∀ Γ : Set PLLFormula,
    (ID IAx Γ φ → ID IAx Γ (bigOr (nf φ))) ∧ ∀ α ∈ nf φ, ID IAx Γ α → ID IAx Γ φ := by
  induction φ with
  | prop p => exact fun _ Γ => ⟨fun h => h.or_left, fun α hα h => List.mem_singleton.1 hα ▸ h⟩
  | falsePLL => exact fun _ Γ => ⟨fun h => h.or_left, fun α hα h => List.mem_singleton.1 hα ▸ h⟩
  | and φ ψ ihφ ihψ =>
      intro hi Γ
      have ihφ := ihφ hi.1
      have ihψ := ihψ hi.2
      constructor
      · intro h
        refine ((ihφ Γ).1 h.and_left).bigOr_elim fun α hα => ?_
        refine ((ihψ _).1 h.and_right.wk).bigOr_elim fun β hβ => ?_
        exact .bigOr_intro (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩)
          (.and_intro ID.self.wk .self)
      · intro γ hγ h
        obtain ⟨α, hα, hγ⟩ := List.mem_flatMap.1 hγ
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
        exact .and_intro ((ihφ Γ).2 α hα h.and_left) ((ihψ Γ).2 β hβ h.and_right)
  | or φ ψ ihφ ihψ =>
      intro hi Γ
      have ihφ := ihφ hi.1
      have ihψ := ihψ hi.2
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
      intro hi Γ
      have ihφ := ihφ hi.1
      have ihψ := ihψ hi.2
      constructor
      · intro h
        refine choices_elimI (nf_isIPL ψ hi.2) (nf_ne' ψ) (nf φ) (fun α hα => nf_flat hi.1 hα)
          (fun α hα => .ded ((ihψ _).1 (h.wk.mp ((ihφ _).2 α hα .self)))) fun γ hγ => ?_
        exact .bigOr_intro hγ .self
      · intro γ hγ h
        refine .ded (((ihφ _).1 .self).bigOr_elim fun α hα => ?_)
        obtain ⟨β, hβ, h'⟩ := choices_applyI _ γ hγ α hα
        exact (ihψ _).2 β hβ ((h' _ h.wk.wk).mp .self)
  | somehow φ ih => exact fun hi => hi.elim

/-- The normal form of an `∨`-free formula has one member. -/
theorem nf_single : ∀ φ : PLLFormula, OrFree φ → ∃ a, nf φ = [a]
  | .prop p, _ => ⟨.prop p, rfl⟩
  | .falsePLL, _ => ⟨.falsePLL, rfl⟩
  | .and φ ψ, h => by
      obtain ⟨a, ha⟩ := nf_single φ h.1
      obtain ⟨b, hb⟩ := nf_single ψ h.2
      exact ⟨.and a b, congrArg₂
        (fun l₁ l₂ : List PLLFormula => l₁.flatMap fun α => l₂.map fun β => PLLFormula.and α β)
        ha hb⟩
  | .or _ _, h => h.elim
  | .ifThen φ ψ, h => by
      obtain ⟨a, ha⟩ := nf_single φ h.1
      obtain ⟨b, hb⟩ := nf_single ψ h.2
      exact ⟨.and (.ifThen a b) (.ifThen .falsePLL .falsePLL), congrArg₂ choices ha hb⟩
  | .somehow φ, h => by
      obtain ⟨a, ha⟩ := nf_single φ h
      exact ⟨.somehow a, congrArg (List.map PLLFormula.somehow) ha⟩

/-! ## 3. The interpretation `T` -/

/-- `β₁ ∨ (β₂ ∨ … ∨ βₙ)`: `⊥` for the empty list, and no `∨` for a list of one
member (so that `T` takes `∨`-free formulas to flat ones). -/
def orList : List PLLFormula → PLLFormula
  | [] => .falsePLL
  | [x] => x
  | x :: y :: l => .or x (orList (y :: l))

theorem orList_isIPL : ∀ l : List PLLFormula, (∀ B ∈ l, isIPL B) → isIPL (orList l)
  | [], _ => trivial
  | [x], h => h x (List.mem_singleton.2 rfl)
  | x :: y :: l, h => ⟨h x (List.mem_cons_self ..),
      orList_isIPL (y :: l) fun C hC => h C (List.mem_cons_of_mem _ hC)⟩

namespace ID
variable {Ax : PLLFormula → Prop} {Γ : Set PLLFormula} {A χ : PLLFormula}

theorem toOrList : ∀ (l : List PLLFormula) {Γ : Set PLLFormula},
    ID Ax Γ (bigOr l) → ID Ax Γ (orList l)
  | [], _, h => h
  | [_], _, h => or_elim h self (exfalso self)
  | _ :: y :: l, _, h => or_elim h (or_left self) (or_right (toOrList (y :: l) self))

theorem ofOrList : ∀ (l : List PLLFormula) {Γ : Set PLLFormula},
    ID Ax Γ (orList l) → ID Ax Γ (bigOr l)
  | [], _, h => h
  | [_], _, h => or_left h
  | _ :: y :: l, _, h => or_elim h (or_left self) (or_right (ofOrList (y :: l) self))

theorem orList_intro {l : List PLLFormula} (h : A ∈ l) (h' : ID Ax Γ A) : ID Ax Γ (orList l) :=
  toOrList l (bigOr_intro h h')

theorem orList_elim {l : List PLLFormula} (h : ID Ax Γ (orList l))
    (h' : ∀ A ∈ l, ID Ax (insert A Γ) χ) : ID Ax Γ χ :=
  bigOr_elim (ofOrList l h) h'

end ID

/-- **The interpretation** of the whole language in its `◯`-free part: `◯φ` is
read as the disjunction of the double negations of the members of the normal
form of the reading of `φ`. -/
def T : PLLFormula → PLLFormula
  | .prop a => .prop a
  | .falsePLL => .falsePLL
  | .and φ ψ => .and (T φ) (T ψ)
  | .or φ ψ => .or (T φ) (T ψ)
  | .ifThen φ ψ => .ifThen (T φ) (T ψ)
  | .somehow φ => orList ((nf (T φ)).map dn)

/-- `T φ` is `◯`-free. -/
theorem T_isIPL : ∀ φ : PLLFormula, isIPL (T φ)
  | .prop _ => trivial
  | .falsePLL => trivial
  | .and φ ψ => ⟨T_isIPL φ, T_isIPL ψ⟩
  | .or φ ψ => ⟨T_isIPL φ, T_isIPL ψ⟩
  | .ifThen φ ψ => ⟨T_isIPL φ, T_isIPL ψ⟩
  | .somehow φ => orList_isIPL _ fun B hB => by
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hB
      exact ⟨⟨nf_isIPL _ (T_isIPL φ) α hα, trivial⟩, trivial⟩

/-- `T` is the identity on `◯`-free formulas. -/
theorem T_eq_self : ∀ φ : PLLFormula, isIPL φ → T φ = φ
  | .prop _, _ => rfl
  | .falsePLL, _ => rfl
  | .and φ ψ, h => congrArg₂ PLLFormula.and (T_eq_self φ h.1) (T_eq_self ψ h.2)
  | .or φ ψ, h => congrArg₂ PLLFormula.or (T_eq_self φ h.1) (T_eq_self ψ h.2)
  | .ifThen φ ψ, h => congrArg₂ PLLFormula.ifThen (T_eq_self φ h.1) (T_eq_self ψ h.2)
  | .somehow _, h => h.elim

/-- When the normal form of `T φ` is the one formula `c`, `T (◯φ)` is `¬¬c`. -/
theorem T_somehow_of {φ c : PLLFormula} (hc : nf (T φ) = [c]) : T (.somehow φ) = dn c :=
  congrArg (fun l : List PLLFormula => orList (l.map dn)) hc

/-- `T` takes `∨`-free formulas to `∨`-free formulas. -/
theorem T_orFree : ∀ φ : PLLFormula, OrFree φ → OrFree (T φ)
  | .prop _, _ => trivial
  | .falsePLL, _ => trivial
  | .and φ ψ, h => ⟨T_orFree φ h.1, T_orFree ψ h.2⟩
  | .or _ _, h => h.elim
  | .ifThen φ ψ, h => ⟨T_orFree φ h.1, T_orFree ψ h.2⟩
  | .somehow φ, h => by
      obtain ⟨c, hc⟩ := nf_single (T φ) (T_orFree φ h)
      have hmem : c ∈ nf (T φ) := by simp [hc]
      rw [T_somehow_of hc]
      exact ⟨⟨nf_orFree _ c hmem, trivial⟩, trivial⟩

/-- `T` takes `∨`-free formulas to flat ones. -/
theorem T_flat (φ : PLLFormula) (h : OrFree φ) : Flat (T φ) := ⟨T_orFree φ h, T_isIPL φ⟩

/-! ## 4. The lax rules under `T` -/

/-- `laxIntro`: `T φ ⊢ T (◯φ)`. -/
theorem T_laxIntro {φ : PLLFormula} {Γ : Set PLLFormula} (h : ID IAx Γ (T φ)) :
    ID IAx Γ (T (.somehow φ)) := by
  refine ((nf_equivI (T φ) (T_isIPL φ) Γ).1 h).bigOr_elim fun α hα => ?_
  exact ID.orList_intro (l := (nf (T φ)).map dn) (List.mem_map.2 ⟨α, hα, rfl⟩) (ID.dni .self)

/-- `laxElim`: from `T (◯φ)` and `T φ ⊢ T (◯ψ)`, `T (◯ψ)`.  For each member `α` of
the normal form of `T φ`: `α ⊢ T φ`, so `α ↠ T (◯ψ)`; `α` is flat, so *split*
gives a member `β` of the normal form of `T ψ` with `α ↠ ¬¬β`; and
`¬¬α, α ↠ ¬¬β ⊢ ¬¬β`. -/
theorem T_laxElim {φ ψ : PLLFormula} {Γ : Set PLLFormula} (h₁ : ID IAx Γ (T (.somehow φ)))
    (h₂ : ID IAx (insert (T φ) Γ) (T (.somehow ψ))) : ID IAx Γ (T (.somehow ψ)) := by
  have hφ := T_isIPL φ
  have hψ := T_isIPL ψ
  refine ID.orList_elim (l := (nf (T φ)).map dn) h₁ fun A hA => ?_
  obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hA
  have h₃ : ID IAx Γ (.ifThen α (orList ((nf (T ψ)).map dn))) :=
    .ded (ID.cut ((nf_equivI (T φ) hφ _).2 α hα .self)
      (h₂.mono (insert_mono (Set.subset_insert _ _))))
  have hl : ∀ B ∈ (nf (T ψ)).map dn, isIPL B := fun B hB => by
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hB
    exact ⟨⟨nf_isIPL _ hψ β hβ, trivial⟩, trivial⟩
  have hne : (nf (T ψ)).map dn ≠ [] := fun h => nf_ne' (T ψ) (List.map_eq_nil_iff.1 h)
  refine ID.split_bigOr (nf_flat hφ hα) hl hne
    (.ded (ID.ofOrList _ (h₃.wk.wk.mp .self))) fun B hB => ?_
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hB
  exact ID.orList_intro (l := (nf (T ψ)).map dn) (List.mem_map.2 ⟨β, hβ, rfl⟩)
    (ID.dn_bind ID.self.wk .self)

/-! ## 5. The images of the seven schemas -/

/-- *orDist*: `nf (φ ∨ ψ) = nf φ ++ nf ψ`. -/
theorem T_orDist (φ ψ : PLLFormula) (Γ : Set PLLFormula) :
    ID IAx Γ (T (.ifThen (.somehow (.or φ ψ)) (.or (.somehow φ) (.somehow ψ)))) := by
  show ID IAx Γ (.ifThen (orList ((nf (T φ) ++ nf (T ψ)).map dn))
    (.or (orList ((nf (T φ)).map dn)) (orList ((nf (T ψ)).map dn))))
  refine .ded (ID.orList_elim .self fun A hA => ?_)
  obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hA
  rcases List.mem_append.1 hα with h | h
  · exact .or_left (.orList_intro (List.mem_map.2 ⟨α, h, rfl⟩) .self)
  · exact .or_right (.orList_intro (List.mem_map.2 ⟨α, h, rfl⟩) .self)

/-- The image of `std C`, for `∨`-free `C`, is derivable: it is `¬¬(T C) ↠ ¬¬c`
with `c` the one member of the normal form of `T C`. -/
theorem T_std {C : PLLFormula} (hC : OrFree C) (Γ : Set PLLFormula) : ID IAx Γ (T (std C)) := by
  obtain ⟨c, hc⟩ := nf_single (T C) (T_orFree C hC)
  have e : T (std C) = .ifThen (dn (T C)) (dn c) :=
    congrArg (PLLFormula.ifThen (dn (T C))) (T_somehow_of hc)
  rw [e]
  have himp : ID IAx Γ (.ifThen (T C) c) := by
    refine .ded ?_
    have h := (nf_equivI (T C) (T_isIPL C) (insert (T C) Γ)).1 .self
    rw [hc] at h
    exact h.or_elim .self (.exfalso .self)
  exact himp.dn_map

/-- The image of *delay*, when the images of `◯α` and `◯β` are `¬¬a` and `¬¬b`:
from the instance `[a ↠ ¬a | ¬a ↠ a] D` of *linear*. -/
theorem delay_image {a D : PLLFormula} (b : PLLFormula) (ha : Flat a) (hD : Flat D)
    (Γ : Set PLLFormula) :
    ID IAx Γ (byCases' (.ifThen (dn a) (dn b)) (.ifThen (.ifThen (dn a) (dn b)) (dn a)) D) := by
  have hna : Flat (notPLL a) := ⟨⟨ha.1, trivial⟩, ha.2, trivial⟩
  refine .ded (.ded ?_)
  refine ((ID.ax (IAx.linear ha hna hD)).mp (.ded ?_)).mp (.ded ?_)
  · exact ID.self.wk.wk.mp (ID.dn_imp_of_neg (ID.neg_of_imp_neg .self))
  · exact ID.self.wk.mp (ID.imp_const (ID.dn_of_neg_imp .self))

theorem T_delay {α β D : PLLFormula} (hα : Flat α) (hβ : Flat β) (hD : OrFree D)
    (Γ : Set PLLFormula) :
    ID IAx Γ (T (byCases' (.ifThen (.somehow α) (.somehow β))
      (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)) D)) := by
  obtain ⟨a, ha⟩ := nf_single (T α) (T_orFree α hα.1)
  obtain ⟨b, hb⟩ := nf_single (T β) (T_orFree β hβ.1)
  have hmem : a ∈ nf (T α) := by simp [ha]
  show ID IAx Γ (byCases' (.ifThen (T (.somehow α)) (T (.somehow β)))
      (.ifThen (.ifThen (T (.somehow α)) (T (.somehow β))) (T (.somehow α))) (T D))
  rw [T_somehow_of ha, T_somehow_of hb]
  exact delay_image b (nf_flat (T_isIPL α) hmem) (T_flat D hD) Γ

/-- **The image of every instance of a schema is derivable** in IPC with `IAx`. -/
theorem T_cax {χ : PLLFormula} (h : CAx χ) (Γ : Set PLLFormula) : ID IAx Γ (T χ) := by
  cases h with
  | noFail =>
      show ID IAx Γ (notPLL (dn .falsePLL))
      exact .ded (ID.self.mp (.ded .self))
  | orDist φ ψ => exact T_orDist φ ψ Γ
  | @split A φ ψ hA =>
      show ID IAx Γ (.ifThen (.ifThen (T A) (.or (T φ) (T ψ)))
        (.or (.ifThen (T A) (T φ)) (.ifThen (T A) (T ψ))))
      exact .ax (.split (T_flat A hA) (T_isIPL φ) (T_isIPL ψ))
  | @linear α β D hα hβ hD =>
      show ID IAx Γ (byCases' (.ifThen (T α) (T β)) (.ifThen (T β) (T α)) (T D))
      exact .ax (.linear (T_flat α hα.1) (T_flat β hβ.1) (T_flat D hD))
  | @delay α β D hα hβ hD => exact T_delay hα hβ hD Γ
  | @wait A C D hA hC hD =>
      show ID IAx Γ (.ifThen (T (.somehow A)) (byCases' (T A) (T (std C)) (T D)))
      exact .ded (.ded (.ded (ID.self.mp (T_std hC _))))
  | @bounded α C hα hC =>
      show ID IAx Γ (.ifThen (.ifThen (T (std C)) (T α)) (T α))
      exact .ded (ID.self.mp (T_std hC _))

/-! ## 6. The induction, and conservativity -/

/-- A PLL derivation, read through `T`, is a derivation in IPC with `IAx`. -/
theorem T_sound {Δ : List PLLFormula} {φ : PLLFormula} (p : LaxND Δ φ) :
    ∀ Γ : Set PLLFormula, (∀ χ ∈ Δ, ID IAx Γ (T χ)) → ID IAx Γ (T φ) := by
  have ext : ∀ {Δ : List PLLFormula} {Γ : Set PLLFormula} (A : PLLFormula),
      (∀ χ ∈ Δ, ID IAx Γ (T χ)) → ∀ χ ∈ A :: Δ, ID IAx (insert (T A) Γ) (T χ) := by
    intro Δ Γ A H χ hχ
    rcases List.mem_cons.1 hχ with rfl | hχ
    · exact .self
    · exact (H χ hχ).wk
  induction p with
  | iden h => exact fun Γ H => H _ h
  | falsoElim φ _ ih => exact fun Γ H => (ih Γ H).exfalso
  | impIntro _ ih => exact fun Γ H => .ded (ih _ (ext _ H))
  | impElim _ _ ih₁ ih₂ => exact fun Γ H => (ih₁ Γ H).mp (ih₂ Γ H)
  | andIntro _ _ ih₁ ih₂ => exact fun Γ H => (ih₁ Γ H).and_intro (ih₂ Γ H)
  | andElim1 _ ih => exact fun Γ H => (ih Γ H).and_left
  | andElim2 _ ih => exact fun Γ H => (ih Γ H).and_right
  | orIntro1 _ ih => exact fun Γ H => (ih Γ H).or_left
  | orIntro2 _ ih => exact fun Γ H => (ih Γ H).or_right
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      exact fun Γ H => (ih₀ Γ H).or_elim (ih₁ _ (ext _ H)) (ih₂ _ (ext _ H))
  | laxIntro _ ih => exact fun Γ H => T_laxIntro (ih Γ H)
  | laxElim _ _ ih₁ ih₂ => exact fun Γ H => T_laxElim (ih₁ Γ H) (ih₂ _ (ext _ H))

/-- **Conservativity.**  For `◯`-free `Γ` and `φ`, what PLL with the seven
schemas derives, IPC derives with the `◯`-free instances of *split* and
*linear*. -/
theorem conservative {Γ : Set PLLFormula} {φ : PLLFormula} (hΓ : ∀ χ ∈ Γ, isIPL χ)
    (hφ : isIPL φ) : CirD Γ φ → IpcD IAx Γ φ := by
  rintro ⟨Δ, hΔ, ⟨p⟩⟩
  have h : ID IAx Γ (T φ) := T_sound p Γ fun χ hχ => (hΔ χ hχ).elim
    (fun hm => by rw [T_eq_self χ (hΓ χ hm)]; exact .hyp hm) fun hc => T_cax hc Γ
  rw [T_eq_self φ hφ] at h
  exact h

/-! ## 7. Soundness of the schemes, and the three goals -/

/-- An instance of `IAx` is an instance of `CAx`. -/
theorem iax_cax {χ : PLLFormula} : IAx χ → CAx χ
  | .split hA _ _ => .split _ _ hA.1
  | .linear hα hβ hD => .linear hα hβ hD.1

/-- An IPC derivation from schemes that `CirD` derives is a `CirD` derivation. -/
theorem toCirD {Ax : PLLFormula → Prop} (hAx : ∀ χ, Ax χ → CirD ∅ χ) {Γ : Set PLLFormula}
    {φ : PLLFormula} : IpcD Ax Γ φ → CirD Γ φ := by
  rintro ⟨Δ, hΔ, p⟩
  obtain ⟨q⟩ := ipl_to_lax p
  exact CirD.nd q fun χ hχ => (hΔ χ hχ).elim CirD.hyp fun h =>
    (hAx χ h).mono (Set.empty_subset _)

theorem iax_cirD {χ : PLLFormula} (h : IAx χ) : CirD ∅ χ := CirD.ax (iax_cax h)

/-- Mendler's schemes are derivable in `CirD`, given that *lin* is valid. -/
theorem max_cirD (h₂ : MendlerLinSound) {χ : PLLFormula} : MAx χ → CirD ∅ χ
  | .kp hγ _ _ => CirD.ax (.split _ _ hγ.1)
  | .lin hγ _ _ => (cirD_iff _).2 (h₂ _ _ _ hγ)

/-- An instance of `IAx` is derivable in IPC from Mendler's schemes: *split* is
*kp*, and `[α ↠ β | β ↠ α] D` follows from *lin* at `γ := D`. -/
theorem iax_max {χ : PLLFormula} : IAx χ → ID MAx ∅ χ
  | .split hA hφ hψ => .ax (.kp hA hφ hψ)
  | .linear hα hβ hD =>
      .ded (.ded ((ID.ax (MAx.lin hD hα.2 hβ.2)).mp (.and_intro ID.self.wk .self)))

/-- What a reading says of its atoms is `◯`-free. -/
theorem theory_isIPL {S : Type} (lit : Reading S) : ∀ χ ∈ Excl lit ∪ Same lit, isIPL χ := by
  rintro χ (⟨p, q, _, _, rfl⟩ | ⟨p, q, _, rfl⟩)
  · exact ⟨⟨trivial, trivial⟩, trivial⟩
  · exact ⟨trivial, trivial⟩

/-- **The `◯`-free valid formulas** are those derivable in IPC from `◯`-free
instances of *split* and *linear*. -/
theorem fragmentComplete : FragmentComplete := fun φ hφ =>
  ⟨fun h => cirD_sound (toCirD (fun _ => iax_cirD) h),
   fun h => conservative (fun _ h => (Set.notMem_empty _ h).elim) hφ ((cirD_iff φ).2 h)⟩

/-- The same under a reading, given that PST is axiomatised. -/
theorem fragmentCompleteFor (h : PSTComplete) : FragmentCompleteFor := fun S lit φ hφ =>
  ⟨fun hd => (h S lit φ).1 (toCirD (fun _ => iax_cirD) hd),
   fun hv => conservative (theory_isIPL lit) hφ ((h S lit φ).2 hv)⟩

/-- **Mendler's conjecture**, given that PST is axiomatised for an injective
reading and that his second scheme is valid.  (The second hypothesis can be
dropped: `mendlerConjecture_of_complete`, section 8.) -/
theorem mendlerConjecture (h₁ : PSTCompleteInjective) (h₂ : MendlerLinSound) :
    MendlerConjecture := fun S lit hinj φ hφ =>
  ⟨fun hd => (h₁ S lit hinj φ).1 (toCirD (fun _ => max_cirD h₂) hd),
   fun hv => ID.ofAx (fun _ => iax_max)
     (conservative (fun χ hχ => theory_isIPL lit χ (.inl hχ)) hφ ((h₁ S lit hinj φ).2 hv))⟩

/-! ## 8. Beyond the brief: Mendler's second scheme is derivable from `IAx`

So `MendlerConjecture` follows from `PSTCompleteInjective` alone
(`mendlerConjecture_of_complete`): the hypothesis `MendlerLinSound` of
`mendlerConjecture` is not needed. -/

/-- Conservativity with its converse: on `◯`-free `Γ` and `φ`, `CirD` and IPC with
`IAx` derive the same. -/
theorem conservative_iff {Γ : Set PLLFormula} {φ : PLLFormula} (hΓ : ∀ χ ∈ Γ, isIPL χ)
    (hφ : isIPL φ) : CirD Γ φ ↔ IpcD IAx Γ φ :=
  ⟨conservative hΓ hφ, toCirD fun _ => iax_cirD⟩

namespace ID

/-- One formula against a list.  For flat `α`, `γ` and flat `β₁, …, βₙ`: to derive
`γ` it is enough to derive it from each `α ↠ βᵢ`, and wherever every `βᵢ ↠ α` is
derivable.  By *linear*, once for each `βᵢ`. -/
theorem lin_one {α γ : PLLFormula} (hα : Flat α) (hγ : Flat γ) :
    ∀ (bs : List PLLFormula), (∀ β ∈ bs, Flat β) → ∀ Γ : Set PLLFormula,
      (∀ β ∈ bs, ID IAx (insert (.ifThen α β) Γ) γ) →
      (∀ Γ' : Set PLLFormula, Γ ⊆ Γ' → (∀ β ∈ bs, ID IAx Γ' (.ifThen β α)) → ID IAx Γ' γ) →
      ID IAx Γ γ
  | [], _, Γ, _, h₂ => h₂ Γ (fun _ h => h) fun _ h => (List.not_mem_nil h).elim
  | β :: bs, hbs, Γ, h₁, h₂ => by
      have hβ : Flat β := hbs β (List.mem_cons_self ..)
      refine ((ax (IAx.linear hα hβ hγ)).mp (ded (h₁ β (List.mem_cons_self ..)))).mp (ded ?_)
      refine lin_one hα hγ bs (fun β' h => hbs β' (List.mem_cons_of_mem _ h)) _
        (fun β' h => mono (insert_mono (Set.subset_insert _ _))
          (h₁ β' (List.mem_cons_of_mem _ h)))
        fun Γ' hΓ' hall => h₂ Γ' ((Set.subset_insert _ _).trans hΓ') fun β' h => ?_
      rcases List.mem_cons.1 h with rfl | h
      · exact hyp (hΓ' (Set.mem_insert _ _))
      · exact hall β' h

/-- Two lists.  For flat `γ` and lists `as`, `bs` of flat formulas: to derive `γ`
it is enough to derive it wherever every member of `as` implies a member of
`bs`, and wherever a member of `as` is implied by every member of `bs`. -/
theorem lin_lists {γ : PLLFormula} (hγ : Flat γ) {bs : List PLLFormula}
    (hbs : ∀ β ∈ bs, Flat β) :
    ∀ (as : List PLLFormula), (∀ α ∈ as, Flat α) → ∀ Γ : Set PLLFormula,
      (∀ Γ' : Set PLLFormula, Γ ⊆ Γ' →
        (∀ α ∈ as, ∃ β ∈ bs, ID IAx Γ' (.ifThen α β)) → ID IAx Γ' γ) →
      (∀ Γ' : Set PLLFormula, Γ ⊆ Γ' →
        (∃ α ∈ as, ∀ β ∈ bs, ID IAx Γ' (.ifThen β α)) → ID IAx Γ' γ) →
      ID IAx Γ γ
  | [], _, Γ, h₁, _ => h₁ Γ (fun _ h => h) fun _ h => (List.not_mem_nil h).elim
  | α :: as, has, Γ, h₁, h₂ => by
      have hα : Flat α := has α (List.mem_cons_self ..)
      refine lin_one hα hγ bs hbs Γ (fun β hβ => ?_)
        fun Γ' hΓ' hall => h₂ Γ' hΓ' ⟨α, (List.mem_cons_self ..), hall⟩
      refine lin_lists hγ hbs as (fun α' h => has α' (List.mem_cons_of_mem _ h)) _
        (fun Γ' hΓ' hall => h₁ Γ' ((Set.subset_insert _ _).trans hΓ') fun α' h => ?_)
        fun Γ' hΓ' ⟨α', hα', hall⟩ =>
          h₂ Γ' ((Set.subset_insert _ _).trans hΓ') ⟨α', List.mem_cons_of_mem _ hα', hall⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨β, hβ, hyp (hΓ' (Set.mem_insert _ _))⟩
      · exact hall α' h

end ID

/-- **Mendler's second scheme is derivable** in IPC from `IAx`, for flat `γ` and
`◯`-free `φ`, `ψ`: the members of the normal forms of `φ` and `ψ` are flat, and
*linear* compares them pair by pair. -/
theorem lin_iax {γ φ ψ : PLLFormula} (hγ : Flat γ) (hφ : isIPL φ) (hψ : isIPL ψ)
    (Γ : Set PLLFormula) :
    ID IAx Γ (.ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ) := by
  refine .ded (ID.lin_lists hγ (fun β hβ => nf_flat hψ hβ) (nf φ) (fun α hα => nf_flat hφ hα) _
    (fun Γ' hΓ' h => ?_) fun Γ' hΓ' h => ?_)
  · -- every member of `nf φ` implies a member of `nf ψ`, so `φ ↠ ψ`
    have hH : ID IAx Γ' (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) :=
      .hyp (hΓ' (Set.mem_insert _ _))
    refine hH.and_left.mp (.ded ?_)
    refine ((nf_equivI φ hφ _).1 .self).bigOr_elim fun α hα => ?_
    obtain ⟨β, hβ, hαβ⟩ := h α hα
    exact (nf_equivI ψ hψ _).2 β hβ (hαβ.wk.wk.mp .self)
  · -- a member of `nf φ` is implied by every member of `nf ψ`, so `ψ ↠ φ`
    obtain ⟨α, hα, hall⟩ := h
    have hH : ID IAx Γ' (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) :=
      .hyp (hΓ' (Set.mem_insert _ _))
    refine hH.and_right.mp (.ded ?_)
    refine ((nf_equivI ψ hψ _).1 .self).bigOr_elim fun β hβ => ?_
    exact (nf_equivI φ hφ _).2 α hα ((hall β hβ).wk.wk.mp .self)

/-- An instance of Mendler's schemes is derivable in IPC from `IAx`. -/
theorem max_iax {χ : PLLFormula} : MAx χ → ID IAx ∅ χ
  | .kp hγ hφ hψ => .ax (.split hγ hφ hψ)
  | .lin hγ hφ hψ => lin_iax hγ hφ hψ ∅

/-- Mendler's two schemes and `IAx` derive the same over IPC, from any
hypotheses. -/
theorem max_iff_iax {Γ : Set PLLFormula} {φ : PLLFormula} : IpcD MAx Γ φ ↔ IpcD IAx Γ φ :=
  ⟨ID.ofAx fun _ => max_iax, ID.ofAx fun _ => iax_max⟩

/-- Mendler's second scheme is valid for `◯`-free `φ`, `ψ` and flat `γ`: the part
of `MendlerLinSound` that `MAx` uses, by the soundness of `CirD`. -/
theorem lin_valid {γ φ ψ : PLLFormula} (hγ : Flat γ) (hφ : isIPL φ) (hψ : isIPL ψ) :
    UnboundedValid (.ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ) :=
  cirD_sound (toCirD (fun _ => iax_cirD) (lin_iax hγ hφ hψ ∅))

/-- **Mendler's conjecture from the axiomatisation of PST alone**: nothing is
assumed of his second scheme. -/
theorem mendlerConjecture_of_complete (h₁ : PSTCompleteInjective) : MendlerConjecture :=
  fun S lit hinj φ hφ =>
  ⟨fun hd => (h₁ S lit hinj φ).1 (toCirD (fun _ => iax_cirD) (max_iff_iax.1 hd)),
   fun hv => max_iff_iax.2
     (conservative (fun χ hχ => theory_isIPL lit χ (.inl hχ)) hφ ((h₁ S lit hinj φ).2 hv))⟩

/-- `fragmentComplete` in Mendler's schemes, with no hypothesis: the `◯`-free
valid formulas are those derivable in IPC from his two schemes. -/
theorem fragmentComplete_max (φ : PLLFormula) (hφ : isIPL φ) :
    IpcD MAx ∅ φ ↔ UnboundedValid φ :=
  max_iff_iax.trans (fragmentComplete φ hφ)

/-- `fragmentCompleteFor` in Mendler's schemes. -/
theorem fragmentCompleteFor_max (h : PSTComplete) {S : Type} (lit : Reading S) (φ : PLLFormula)
    (hφ : isIPL φ) : IpcD MAx (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ :=
  max_iff_iax.trans (fragmentCompleteFor h S lit φ hφ)

end PLLND.PST.Fragment

-- The three goals of the brief.
#axioms_within PLLND.PST.Fragment.fragmentComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Fragment.fragmentCompleteFor [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Fragment.mendlerConjecture [propext, Classical.choice, Quot.sound]
-- Proved without the soundness and completeness of `CirD`: no `Classical.choice`.
#axioms_within PLLND.PST.Fragment.nf_equivI [propext, Quot.sound]
#axioms_within PLLND.PST.Fragment.conservative [propext, Quot.sound]
#axioms_within PLLND.PST.Fragment.max_iff_iax [propext, Quot.sound]
#axioms_within PLLND.PST.Fragment.mendlerConjecture_of_complete [propext, Quot.sound]
