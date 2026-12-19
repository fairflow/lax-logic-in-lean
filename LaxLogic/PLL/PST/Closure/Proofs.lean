import LaxLogic.PLL.PST.Closure.Statements
import LaxLogic.PLL.PST.Results.Fragment
import LaxLogic.PLL.PST.Results.Basic
import LaxLogic.PLL.PST.Results.Examples

/-!
# PST, stage 5, task 9: the closure and the core under substitution (proofs)

The goals L1 to L7 (C1 to C7 in brief-5-9) of `Closure/Statements.lean`:

* `closureIffLC : ClosureIffLC`: `Closure φ ↔ LC (nn φ)`;
* `closureIffLCFrag : ClosureIffLCFrag`: for `◯`-free `φ`, `Closure φ ↔ LC φ`;
* `closureOfAxioms : ClosureOfAxioms`: `Derives {A | CAx A} φ ↔ Closure φ`;
* `closureSomehow : ClosureSomehow`: `◯φ ↠ ¬¬φ` and `¬¬φ ↠ ◯φ` are in the closure;
* `coreSubValid : CoreSubValid`: a `◯`-free formula of ML is valid;
* `coreWitness : CoreWitness`: `[p ↠ q | q ↠ p] r` is valid and not in ML;
* `closureWitness : ClosureWitness`: `(p ↠ q) ∨ (q ↠ p)` is in the closure and
  not valid.

The operator's design (brief 5-9).  Sections:

1. `PLD Ax Γ φ`: PLL from `Γ` and instances of `Ax`, with its derived rules
   (those of `CirD`, for any set of axioms).  `Derives 𝒜 φ` is `PLD (SInst 𝒜) ∅ φ`.
2. `nn` maps PLL to IPC (`nn_ipl`); `nn` is the identity on `◯`-free formulas.
3. The `nn`-image of every substitution instance of a schema of St is in LC
   (`lc_cax`); so is that of every instance of a valid formula (`lc_of_valid`).
4. The closure contains Dummett's schema (`closure_dummett`), hence LC; in it
   `◯ψ` is `¬¬ψ` (`closure_somehow`, `closure_std`), so `φ` and `nn φ` are
   equivalent there (`closure_nn`).
5. The goals.

Notation of the comments: `¬A` is `A ↠ ⊥`, `dn A` is `¬¬A`, `std C` is
`¬¬C ↠ ◯C`, `[X | Y] D` is `byCases' X Y D`.
-/

open PLLFormula

namespace PLLND.PST.SubstClosure
open PLLND.Circuits PLLND.PST
open PLLND.PST.Fragment (ID dn ipl_rename)

/-! ## 1. Derivations in PLL from a set and instances of axioms -/

/-- Derivable in PLL from `Γ` and instances of `Ax`.  `CirD Γ` is `PLD CAx Γ`. -/
def PLD (Ax : PLLFormula → Prop) (Γ : Set PLLFormula) (φ : PLLFormula) : Prop :=
  ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, χ ∈ Γ ∨ Ax χ) ∧ Nonempty (LaxND Δ φ)

/-- The substitution instances of members of `𝒜`. -/
def SInst (𝒜 : Set PLLFormula) (χ : PLLFormula) : Prop :=
  ∃ A ∈ 𝒜, ∃ σ : String → PLLFormula, χ = subst σ A

namespace PLD
variable {Ax : PLLFormula → Prop} {Γ Γ' : Set PLLFormula} {A B C χ φ : PLLFormula}

theorem mono (h : Γ ⊆ Γ') : PLD Ax Γ φ → PLD Ax Γ' φ
  | ⟨Δ, hΔ, p⟩ => ⟨Δ, fun _ hχ => (hΔ _ hχ).imp_left fun hm => h hm, p⟩

theorem hyp (h : φ ∈ Γ) : PLD Ax Γ φ :=
  ⟨[φ], fun _ hχ => .inl (List.mem_singleton.1 hχ ▸ h), ⟨.iden (List.mem_singleton.2 rfl)⟩⟩

theorem ax (h : Ax φ) : PLD Ax Γ φ :=
  ⟨[φ], fun _ hχ => .inr (List.mem_singleton.1 hχ ▸ h), ⟨.iden (List.mem_singleton.2 rfl)⟩⟩

theorem mp : PLD Ax Γ (.ifThen A B) → PLD Ax Γ A → PLD Ax Γ B
  | ⟨Δ, hΔ, ⟨p⟩⟩, ⟨Δ', hΔ', ⟨q⟩⟩ => ⟨Δ ++ Δ', fun χ hχ =>
      (List.mem_append.1 hχ).elim (hΔ χ) (hΔ' χ),
      ⟨.impElim (p.rename fun _ h => List.mem_append_left _ h)
        (q.rename fun _ h => List.mem_append_right _ h)⟩⟩

theorem ded : PLD Ax (insert A Γ) B → PLD Ax Γ (.ifThen A B)
  | ⟨Δ, hΔ, ⟨p⟩⟩ => by
      refine ⟨Δ.filter (· ≠ A), fun χ hχ => ?_, ⟨.impIntro (p.rename fun χ hχ => ?_)⟩⟩
      · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hχ
        exact (hΔ χ h₁).imp_left fun h => h.resolve_left (of_decide_eq_true h₂)
      · by_cases h : χ = A
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hχ, decide_eq_true h⟩)

/-- Any PLL derivation from derivable premisses. -/
theorem nd : ∀ {Δ : List PLLFormula} {φ : PLLFormula}, LaxND Δ φ →
    (∀ χ ∈ Δ, PLD Ax Γ χ) → PLD Ax Γ φ
  | [], _, p, _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, ⟨p⟩⟩
  | χ :: _, _, p, h => (nd (.impIntro p) fun _ hχ => h _ (List.mem_cons_of_mem _ hχ)).mp
      (h χ (List.mem_cons_self ..))

theorem nd₁ (p : LaxND [A] φ) (h : PLD Ax Γ A) : PLD Ax Γ φ :=
  nd p fun _ hχ => List.mem_singleton.1 hχ ▸ h

theorem nd₂ (p : LaxND [A, B] φ) (h : PLD Ax Γ A) (h' : PLD Ax Γ B) : PLD Ax Γ φ :=
  nd p fun χ hχ => by
    rcases List.mem_cons.1 hχ with rfl | hχ
    · exact h
    · exact List.mem_singleton.1 hχ ▸ h'

theorem self : PLD Ax (insert A Γ) A := hyp (Set.mem_insert _ _)
theorem wk (h : PLD Ax Γ B) : PLD Ax (insert A Γ) B := mono (Set.subset_insert _ _) h

theorem and_intro (h : PLD Ax Γ A) (h' : PLD Ax Γ B) : PLD Ax Γ (.and A B) :=
  nd₂ (.andIntro (.iden (by simp)) (.iden (by simp))) h h'
theorem and_left (h : PLD Ax Γ (.and A B)) : PLD Ax Γ A :=
  nd₁ (.andElim1 (ψ := B) (.iden (by simp))) h
theorem and_right (h : PLD Ax Γ (.and A B)) : PLD Ax Γ B :=
  nd₁ (.andElim2 (φ := A) (.iden (by simp))) h
theorem or_left (h : PLD Ax Γ A) : PLD Ax Γ (.or A B) := nd₁ (.orIntro1 (.iden (by simp))) h
theorem or_right (h : PLD Ax Γ B) : PLD Ax Γ (.or A B) := nd₁ (.orIntro2 (.iden (by simp))) h

theorem or_elim (h : PLD Ax Γ (.or A B)) (h₁ : PLD Ax (insert A Γ) χ)
    (h₂ : PLD Ax (insert B Γ) χ) : PLD Ax Γ χ := by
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

/-- `A ⊢ ¬¬A`. -/
theorem dni (h : PLD Ax Γ A) : PLD Ax Γ (dn A) := ded (self.mp h.wk)

/-- `¬¬A, A ↠ ¬¬B ⊢ ¬¬B`. -/
theorem dn_bind (h₁ : PLD Ax Γ (dn A)) (h₂ : PLD Ax Γ (.ifThen A (dn B))) : PLD Ax Γ (dn B) :=
  ded (h₁.wk.mp (ded ((h₂.wk.wk.mp self).mp self.wk)))

/-- `A ↠ B ⊢ ¬¬A ↠ ¬¬B`. -/
theorem dn_map (h : PLD Ax Γ (.ifThen A B)) : PLD Ax Γ (.ifThen (dn A) (dn B)) :=
  ded (dn_bind self (ded (dni (h.wk.wk.mp self))))

end PLD

theorem derives_iff (𝒜 : Set PLLFormula) {φ : PLLFormula} :
    Derives 𝒜 φ ↔ PLD (SInst 𝒜) ∅ φ :=
  ⟨fun ⟨Δ, hΔ, p⟩ => ⟨Δ, fun χ hχ => .inr (hΔ χ hχ), p⟩,
   fun ⟨Δ, hΔ, p⟩ => ⟨Δ, fun χ hχ => (hΔ χ hχ).resolve_left (Set.notMem_empty _), p⟩⟩

/-- The axioms of the closure: substitution instances of valid formulas. -/
abbrev VInst : PLLFormula → Prop := SInst {A : PLLFormula | UnboundedValid A}

theorem closure_iff {φ : PLLFormula} : Closure φ ↔ PLD VInst ∅ φ := derives_iff _

/-! ## 2. `nn` maps PLL to IPC -/

theorem isIPL_nn : ∀ φ : PLLFormula, isIPL (nn φ)
  | .prop _ => trivial
  | .falsePLL => trivial
  | .and φ ψ => ⟨isIPL_nn φ, isIPL_nn ψ⟩
  | .or φ ψ => ⟨isIPL_nn φ, isIPL_nn ψ⟩
  | .ifThen φ ψ => ⟨isIPL_nn φ, isIPL_nn ψ⟩
  | .somehow φ => ⟨⟨isIPL_nn φ, trivial⟩, trivial⟩

theorem nn_eq_self : ∀ φ : PLLFormula, isIPL φ → nn φ = φ
  | .prop _, _ => rfl
  | .falsePLL, _ => rfl
  | .and φ ψ, h => by simp only [nn, nn_eq_self φ h.1, nn_eq_self ψ h.2]
  | .or φ ψ, h => by simp only [nn, nn_eq_self φ h.1, nn_eq_self ψ h.2]
  | .ifThen φ ψ, h => by simp only [nn, nn_eq_self φ h.1, nn_eq_self ψ h.2]
  | .somehow _, h => h.elim

/-- `◯`I becomes `φ ⊢ ¬¬φ`, `◯`E becomes `¬¬φ, (φ ⊢ ¬¬ψ) ⊢ ¬¬ψ`. -/
theorem nn_ipl {Δ : List PLLFormula} {φ : PLLFormula} (p : LaxND Δ φ) :
    IPLND (Δ.map nn) (nn φ) := by
  induction p with
  | iden h => exact .iden (List.mem_map.2 ⟨_, h, rfl⟩)
  | falsoElim φ _ ih => exact .falsoElim _ ih
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andElim1 _ ih => exact .andElim1 ih
  | andElim2 _ ih => exact .andElim2 ih
  | orIntro1 _ ih => exact .orIntro1 ih
  | orIntro2 _ ih => exact .orIntro2 ih
  | orElim _ _ _ ih₀ ih₁ ih₂ => exact .orElim ih₀ ih₁ ih₂
  | @laxIntro Γ φ _ ih =>
      have h : IPLND (notPLL (nn φ) :: Γ.map nn) (nn φ) :=
        ipl_rename ih _ fun _ h => List.mem_cons_of_mem _ h
      exact .impIntro (.impElim (.iden (List.mem_cons_self ..)) h)
  | @laxElim Γ φ ψ _ _ ih₁ ih₂ =>
      have h₁ : IPLND (notPLL (nn ψ) :: Γ.map nn) (dn (nn φ)) :=
        ipl_rename ih₁ _ fun _ h => List.mem_cons_of_mem _ h
      have h₂ : IPLND (nn φ :: notPLL (nn ψ) :: Γ.map nn) (dn (nn ψ)) :=
        ipl_rename ih₂ _ fun _ h =>
          List.mem_cons.2 ((List.mem_cons.1 h).imp_right fun h => List.mem_cons_of_mem _ h)
      exact .impIntro (.impElim h₁ (.impIntro (.impElim h₂
        (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

/-! ## 3. The `nn`-images of the schemas are in LC -/

section LC
variable {Γ : Set PLLFormula}

theorem lc_dummett {A B : PLLFormula} (hA : isIPL A) (hB : isIPL B) :
    ID LinAx Γ (dummett A B) := ID.ax (.dummett hA hB)

/-- `¬A ∨ ¬¬A`, from Dummett's schema with `B := ¬A`. -/
theorem lc_wem {A : PLLFormula} (hA : isIPL A) : ID LinAx Γ (.or (notPLL A) (dn A)) :=
  (lc_dummett (B := notPLL A) hA ⟨hA, trivial⟩).or_elim
    (ID.or_left (ID.neg_of_imp_neg ID.self))
    (ID.or_right (ID.dn_of_neg_imp ID.self))

/-- *noFail*: `¬¬¬⊥`. -/
theorem lc_noFail : ID LinAx Γ (notPLL (dn .falsePLL)) :=
  ID.ded (ID.self.mp (ID.ded ID.self))

/-- *orDist*: `¬¬(f ∨ g) ↠ ¬¬f ∨ ¬¬g`. -/
theorem lc_orDist {f g : PLLFormula} (hf : isIPL f) (hg : isIPL g) :
    ID LinAx Γ (.ifThen (dn (.or f g)) (.or (dn f) (dn g))) := by
  refine ID.ded ((lc_wem hf).or_elim ((lc_wem hg).or_elim ?_ (ID.or_right ID.self))
    (ID.or_left ID.self))
  refine ID.exfalso ((ID.hyp (φ := dn (.or f g)) (by simp)).mp (ID.ded ?_))
  refine (ID.hyp (φ := .or f g) (by simp)).or_elim ?_ ?_
  · exact (ID.hyp (φ := notPLL f) (by simp)).mp ID.self
  · exact (ID.hyp (φ := notPLL g) (by simp)).mp ID.self

/-- *split*: `(a ↠ f ∨ g) ↠ (a ↠ f) ∨ (a ↠ g)`, by cases on `(f ↠ g) ∨ (g ↠ f)`. -/
theorem lc_split {a f g : PLLFormula} (hf : isIPL f) (hg : isIPL g) :
    ID LinAx Γ (.ifThen (.ifThen a (.or f g)) (.or (.ifThen a f) (.ifThen a g))) := by
  refine ID.ded ((lc_dummett hf hg).or_elim ?_ ?_)
  · refine ID.or_right (ID.ded ?_)
    refine ((ID.hyp (φ := .ifThen a (.or f g)) (by simp)).mp ID.self).or_elim ?_ ID.self
    exact (ID.hyp (φ := .ifThen f g) (by simp)).mp ID.self
  · refine ID.or_left (ID.ded ?_)
    refine ((ID.hyp (φ := .ifThen a (.or f g)) (by simp)).mp ID.self).or_elim ID.self ?_
    exact (ID.hyp (φ := .ifThen g f) (by simp)).mp ID.self

/-- *linear*: `[a ↠ b | b ↠ a] d`. -/
theorem lc_linear {a b d : PLLFormula} (ha : isIPL a) (hb : isIPL b) :
    ID LinAx Γ (byCases' (.ifThen a b) (.ifThen b a) d) := by
  refine ID.ded (ID.ded ((lc_dummett ha hb).or_elim ?_ ?_))
  · exact (ID.hyp (φ := .ifThen (.ifThen a b) d) (by simp)).mp ID.self
  · exact (ID.hyp (φ := .ifThen (.ifThen b a) d) (by simp)).mp ID.self

/-- *delay*: `[¬¬a ↠ ¬¬b | (¬¬a ↠ ¬¬b) ↠ ¬¬a] d`, by cases on `¬a ∨ ¬¬a`. -/
theorem lc_delay {a b d : PLLFormula} (ha : isIPL a) :
    ID LinAx Γ (byCases' (.ifThen (dn a) (dn b)) (.ifThen (.ifThen (dn a) (dn b)) (dn a)) d) := by
  refine ID.ded (ID.ded ((lc_wem ha).or_elim ?_ ?_))
  · exact (ID.hyp (φ := .ifThen (.ifThen (dn a) (dn b)) d) (by simp)).mp
      (ID.dn_imp_of_neg ID.self)
  · exact (ID.hyp (φ := .ifThen (.ifThen (.ifThen (dn a) (dn b)) (dn a)) d) (by simp)).mp
      (ID.imp_const ID.self)

/-- *wait*: `¬¬a ↠ [a | ¬¬c ↠ ¬¬c] d`. -/
theorem lc_wait {a c d : PLLFormula} :
    ID LinAx Γ (.ifThen (dn a) (byCases' a (.ifThen (dn c) (dn c)) d)) :=
  ID.ded (ID.ded (ID.ded (ID.self.mp (ID.ded ID.self))))

/-- *bounded*: `((¬¬c ↠ ¬¬c) ↠ a) ↠ a`. -/
theorem lc_bounded {a c : PLLFormula} :
    ID LinAx Γ (.ifThen (.ifThen (.ifThen (dn c) (dn c)) a) a) :=
  ID.ded (ID.self.mp (ID.ded ID.self))

/-- The `nn`-image of every substitution instance of every schema is in LC. -/
theorem lc_cax {χ : PLLFormula} (h : CAx χ) (σ : String → PLLFormula) :
    ID LinAx Γ (nn (subst σ χ)) := by
  cases h with
  | noFail => exact lc_noFail
  | orDist φ ψ => exact lc_orDist (isIPL_nn _) (isIPL_nn _)
  | split φ ψ _ => exact lc_split (isIPL_nn _) (isIPL_nn _)
  | linear _ _ _ => exact lc_linear (isIPL_nn _) (isIPL_nn _)
  | delay _ _ _ => exact lc_delay (isIPL_nn _)
  | wait _ _ _ => exact lc_wait
  | bounded _ _ => exact lc_bounded

end LC

/-- The `nn`-image of every instance of a valid formula is in LC. -/
theorem lc_of_valid {A : PLLFormula} (hA : UnboundedValid A) (σ : String → PLLFormula) :
    ID LinAx ∅ (nn (subst σ A)) := by
  obtain ⟨Δ, hΔ, ⟨q⟩⟩ := (cirD_iff A).2 hA
  obtain ⟨q'⟩ := laxND_subst σ q
  refine ID.nd (nn_ipl q') fun χ hχ => ?_
  obtain ⟨χ₁, hχ₁, rfl⟩ := List.mem_map.1 hχ
  obtain ⟨χ₂, hχ₂, rfl⟩ := List.mem_map.1 hχ₁
  exact lc_cax ((hΔ χ₂ hχ₂).resolve_left (Set.notMem_empty _)) σ

/-- L1, left to right. -/
theorem lc_of_closure {φ : PLLFormula} (h : Closure φ) : LC (nn φ) := by
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := h
  show ID LinAx ∅ (nn φ)
  refine ID.nd (nn_ipl p) fun χ hχ => ?_
  obtain ⟨χ₁, hχ₁, rfl⟩ := List.mem_map.1 hχ
  obtain ⟨A, hA, σ, rfl⟩ := hΔ χ₁ hχ₁
  exact lc_of_valid hA σ

/-! ## 4. The closure contains LC, and in it `◯` is `¬¬` -/

section Closure
variable {Γ : Set PLLFormula}

theorem valid_mem {A : PLLFormula} (hA : UnboundedValid A) (σ : String → PLLFormula) :
    PLD VInst Γ (subst σ A) := PLD.ax ⟨A, hA, σ, rfl⟩

theorem valid_mem' {A : PLLFormula} (hA : UnboundedValid A) : PLD VInst Γ A := by
  have h := valid_mem (Γ := Γ) hA .prop
  rwa [subst_id] at h

/-- `[p ↠ q | q ↠ p] r` is valid: an instance of *linear*. -/
theorem linCell_valid : UnboundedValid linCell :=
  cirD_sound (CirD.ax (.linear ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial))

/-- Dummett's schema is in the closure: substitute in `linCell`. -/
theorem closure_dummett (A B : PLLFormula) : PLD VInst Γ (dummett A B) := by
  have h := valid_mem (Γ := Γ) linCell_valid
    (fun x => if x = "p" then A else if x = "q" then B else dummett A B)
  have e : subst (fun x => if x = "p" then A else if x = "q" then B else dummett A B) linCell =
      byCases' (.ifThen A B) (.ifThen B A) (dummett A B) := by
    simp [subst]
  rw [e] at h
  exact (h.mp (PLD.ded (PLD.or_left PLD.self))).mp (PLD.ded (PLD.or_right PLD.self))

/-- LC is inside the closure. -/
theorem closure_of_lc {φ : PLLFormula} (h : LC φ) : PLD VInst ∅ φ := by
  obtain ⟨Δ, hΔ, p⟩ := h
  obtain ⟨q⟩ := ipl_to_lax p
  refine PLD.nd q fun χ hχ => ?_
  rcases hΔ χ hχ with h | h
  · exact (Set.notMem_empty _ h).elim
  · cases h
    exact closure_dummett _ _

/-- `◯ψ ↠ ¬¬ψ` is in the closure: it is valid. -/
theorem closure_somehow (ψ : PLLFormula) :
    PLD VInst Γ (.ifThen (.somehow ψ) (notPLL (notPLL ψ))) :=
  valid_mem' (cirD_sound (Basic.somehowNotNot ψ))

/-- `¬¬ψ ↠ ◯ψ` is in the closure: substitute `a := std ψ`, `c := ψ` in the
valid instance `(std c ↠ a) ↠ a` of *bounded*. -/
theorem closure_std (ψ : PLLFormula) : PLD VInst Γ (std ψ) := by
  have hv : UnboundedValid (.ifThen (.ifThen (std (.prop "c")) (.prop "a")) (.prop "a")) :=
    cirD_sound (CirD.ax (.bounded ⟨trivial, trivial⟩ trivial))
  have h := valid_mem (Γ := Γ) hv (fun x => if x = "a" then std ψ else ψ)
  have e : subst (fun x => if x = "a" then std ψ else ψ)
      (.ifThen (.ifThen (std (.prop "c")) (.prop "a")) (.prop "a")) =
      .ifThen (.ifThen (std ψ) (std ψ)) (std ψ) := by
    simp [subst]
  rw [e] at h
  exact h.mp (PLD.ded PLD.self)

/-- In the closure, `φ` and `nn φ` are equivalent. -/
theorem closure_nn : ∀ φ : PLLFormula,
    PLD VInst Γ (.ifThen φ (nn φ)) ∧ PLD VInst Γ (.ifThen (nn φ) φ)
  | .prop _ => ⟨PLD.ded PLD.self, PLD.ded PLD.self⟩
  | .falsePLL => ⟨PLD.ded PLD.self, PLD.ded PLD.self⟩
  | .and φ ψ =>
      have ihφ := closure_nn φ
      have ihψ := closure_nn ψ
      ⟨.ded (.and_intro (ihφ.1.wk.mp (.and_left .self)) (ihψ.1.wk.mp (.and_right .self))),
       .ded (.and_intro (ihφ.2.wk.mp (.and_left .self)) (ihψ.2.wk.mp (.and_right .self)))⟩
  | .or φ ψ =>
      have ihφ := closure_nn φ
      have ihψ := closure_nn ψ
      ⟨.ded (PLD.self.or_elim (.or_left (ihφ.1.wk.wk.mp .self))
        (.or_right (ihψ.1.wk.wk.mp .self))),
       .ded (PLD.self.or_elim (.or_left (ihφ.2.wk.wk.mp .self))
        (.or_right (ihψ.2.wk.wk.mp .self)))⟩
  | .ifThen φ ψ =>
      have ihφ := closure_nn φ
      have ihψ := closure_nn ψ
      ⟨.ded (.ded (ihψ.1.wk.wk.mp (PLD.self.wk.mp (ihφ.2.wk.wk.mp .self)))),
       .ded (.ded (ihψ.2.wk.wk.mp (PLD.self.wk.mp (ihφ.1.wk.wk.mp .self))))⟩
  | .somehow ψ =>
      have ih := closure_nn ψ
      ⟨.ded ((PLD.dn_map ih.1).wk.mp ((closure_somehow ψ).wk.mp .self)),
       .ded ((closure_std ψ).wk.mp ((PLD.dn_map ih.2).wk.mp .self))⟩

end Closure

/-- `[X | Y] (X ∨ Y) ⊢ X ∨ Y`. -/
def dumOfCell (X Y : PLLFormula) : LaxND [byCases' X Y (.or X Y)] (.or X Y) :=
  .impElim (.impElim (.iden (List.mem_cons_self ..)) (.impIntro (.orIntro1 (.iden (List.mem_cons_self ..)))))
    (.impIntro (.orIntro2 (.iden (List.mem_cons_self ..))))

/-! ## 5. The goals -/

/-- **L1.** -/
theorem closureIffLC : ClosureIffLC := fun φ =>
  ⟨lc_of_closure, fun h => closure_iff.2 ((closure_nn φ).2.mp (closure_of_lc h))⟩

/-- **L2.** -/
theorem closureIffLCFrag : ClosureIffLCFrag := fun φ hφ => by
  have h := closureIffLC φ
  rwa [nn_eq_self φ hφ] at h

/-- **L3.** -/
theorem closureOfAxioms : ClosureOfAxioms := fun φ => by
  constructor
  · rintro ⟨Δ, hΔ, p⟩
    refine ⟨Δ, fun χ hχ => ?_, p⟩
    obtain ⟨A, hA, σ, e⟩ := hΔ χ hχ
    exact ⟨A, cirD_sound (CirD.ax hA), σ, e⟩
  · rintro ⟨Δ, hΔ, ⟨p⟩⟩
    refine (derives_iff _).2 (PLD.nd p fun χ hχ => ?_)
    obtain ⟨A, hA, σ, rfl⟩ := hΔ χ hχ
    obtain ⟨Δ', hΔ', ⟨q⟩⟩ := (cirD_iff A).2 hA
    obtain ⟨q'⟩ := laxND_subst σ q
    refine PLD.nd q' fun χ' hχ' => ?_
    obtain ⟨χ'', hχ'', rfl⟩ := List.mem_map.1 hχ'
    exact PLD.ax ⟨χ'', (hΔ' χ'' hχ'').resolve_left (Set.notMem_empty _), σ, rfl⟩

/-- **L4.** -/
theorem closureSomehow : ClosureSomehow := fun φ =>
  ⟨closure_iff.2 (closure_somehow φ), closure_iff.2 (closure_std φ)⟩

/-- **L5.** -/
theorem coreSubValid : CoreSubValid := fun φ hφ h => by
  have h' := (schemValid_iff_finiteProblem hφ).2 h .prop
  rwa [subst_id] at h'

/-- **L6.** -/
theorem coreWitness : CoreWitness := by
  refine ⟨linCell_valid, fun h => ?_⟩
  have h' := finiteProblem_subst h
    (fun x => if x = "r" then dummett (.prop "p") (.prop "q") else .prop x)
  have e : subst (fun x => if x = "r" then dummett (.prop "p") (.prop "q") else .prop x)
      linCell = byCases' (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p"))
        (dummett (.prop "p") (.prop "q")) := by
    simp [subst]
  rw [e] at h'
  have h'' := finiteProblem_mp (dumOfCell _ _) fun χ hχ => List.mem_singleton.1 hχ ▸ h'
  exact Examples.notValidLinear (coreSubValid _ ⟨⟨trivial, trivial⟩, trivial, trivial⟩ h'')

/-- **L7.** -/
theorem closureWitness : ClosureWitness :=
  ⟨closure_iff.2 (closure_dummett _ _), Examples.notValidLinear⟩

end PLLND.PST.SubstClosure

#axioms_within PLLND.PST.SubstClosure.closureIffLC [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.closureIffLCFrag [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.closureOfAxioms [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.closureSomehow [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.coreSubValid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.coreWitness [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.SubstClosure.closureWitness [propext, Classical.choice, Quot.sound]
