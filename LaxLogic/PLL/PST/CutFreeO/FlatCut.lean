import LaxLogic.PLL.PST.CutFreeO.Decide

/-!
# PST stage 5, task 2: flat cuts are admissible in `Der`, for fixed sets

    flatCut :  Flat α,  Der K K' Δ C  with  Δ ⊆ α :: Γ,  Der K K' Γ α
               ⟹  Der K K' Γ C

for every comparison set `K` and bound set `K'` (the same on both sides).
The proof is syntactic: induction on `α`, and inside it on the derivation
that uses `α`; a principal `α` is met only by `ax`, `⊥L` (then `◯R` and
*NoFail*), `∧L` and `↠L`, and there the derivation of `Γ ⇒ α` is inverted
(`inv_and`, `inv_imp`; the inversions pass *Lin*, *Delay* and *Bounded*
because the parts of a flat goal are flat).  Weakening (`wkN`) comes from the
search of `Decide.lean`.

This is not D3: D3 compares derivations with the sets of three different end
sequents.  It is the tool the route for the leaves `F ⇒ ◯D` in the notes needs.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (dnf)

namespace FlatCut

variable {K K' : List PLLFormula}

/-- **Weakening**, by the search: `Der` depends only on the members of the
context. -/
theorem wkN {Γ Γ' : List PLLFormula} {C : PLLFormula} (h : ∀ x ∈ Γ, x ∈ Γ') :
    Nonempty (Der K K' Γ C) → Nonempty (Der K K' Γ' C)
  | ⟨d⟩ => by
    obtain ⟨n, hn⟩ := Decide.derN_complete d
    exact Decide.derN_sound n (Decide.derN_wk n h hn)

theorem swap1 {a b : PLLFormula} {Γ : List PLLFormula} :
    ∀ x ∈ a :: b :: Γ, x ∈ b :: a :: Γ := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

theorem swap2 {a b c : PLLFormula} {Γ : List PLLFormula} :
    ∀ x ∈ a :: b :: c :: Γ, x ∈ b :: c :: a :: Γ := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self ..
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem cons_sub {a : PLLFormula} {Γ : List PLLFormula} : ∀ x ∈ Γ, x ∈ a :: Γ :=
  fun _ hx => List.mem_cons_of_mem _ hx

/-! ## 1. Inversion of `∧R` and `↠R` -/

theorem inv_imp' : ∀ {Γ : List PLLFormula} {C : PLLFormula}, Der K K' Γ C →
    ∀ {A B : PLLFormula}, C = .ifThen A B → Nonempty (Der K K' (A :: Γ) B)
  | _, _, .ax _, _, _, e => by cases e
  | _, _, .botL h, _, _, _ => ⟨.botL (List.mem_cons_of_mem _ h)⟩
  | _, _, .andL h d, _, _, e => by
      obtain ⟨d'⟩ := wkN swap2 (inv_imp' d e)
      exact ⟨.andL (List.mem_cons_of_mem _ h) d'⟩
  | _, _, .andR _ _, _, _, e => by cases e
  | _, _, .orL h d₁ d₂, _, _, e => by
      obtain ⟨e₁⟩ := wkN swap1 (inv_imp' d₁ e)
      obtain ⟨e₂⟩ := wkN swap1 (inv_imp' d₂ e)
      exact ⟨.orL (List.mem_cons_of_mem _ h) e₁ e₂⟩
  | _, _, .orR₁ _, _, _, e => by cases e
  | _, _, .orR₂ _, _, _, e => by cases e
  | _, _, .impR d, _, _, e => by
      cases e
      exact ⟨d⟩
  | _, _, .impL h d₁ d₂, _, _, e => by
      obtain ⟨e₁⟩ := wkN cons_sub ⟨d₁⟩
      obtain ⟨e₂⟩ := wkN swap1 (inv_imp' d₂ e)
      exact ⟨.impL (List.mem_cons_of_mem _ h) e₁ e₂⟩
  | _, _, .laxR _, _, _, e => by cases e
  | _, _, .laxL _ _, _, _, e => by cases e
  | _, _, .laxDnf _ _ _, _, _, e => by cases e
  | Γ, _, .split h hγ d, A, B, e => by
      obtain ⟨f⟩ := Decide.allNonempty (β := fun α => Der K K' (α :: A :: Γ) B) _
        fun α hα => wkN swap1 (inv_imp' (d α hα) e)
      exact ⟨.split (List.mem_cons_of_mem _ h) hγ f⟩
  | _, _, .lin hα hβ fα fβ hC d₁ d₂, _, _, e => by
      have hC' := hC
      rw [e] at hC'
      obtain ⟨e₁⟩ := wkN swap1 (inv_imp' d₁ e)
      obtain ⟨e₂⟩ := wkN swap1 (inv_imp' d₂ e)
      exact ⟨.lin hα hβ fα fβ hC'.2 e₁ e₂⟩
  | _, _, .delay hα hβ fα fβ hC d₁ d₂, _, _, e => by
      have hC' := hC
      rw [e] at hC'
      obtain ⟨e₁⟩ := wkN swap1 (inv_imp' d₁ e)
      obtain ⟨e₂⟩ := wkN swap1 (inv_imp' d₂ e)
      exact ⟨.delay hα hβ fα fβ hC'.2 e₁ e₂⟩
  | _, _, .bounded hc hc' hf d, _, _, e => by
      have hf' := hf
      rw [e] at hf'
      obtain ⟨e'⟩ := wkN swap1 (inv_imp' d e)
      exact ⟨.bounded hc hc' ⟨hf'.1.2, hf'.2.2⟩ e'⟩
  | _, _, .noFail d, _, _, _ => by
      obtain ⟨e'⟩ := wkN cons_sub ⟨d⟩
      exact ⟨.noFail e'⟩

theorem inv_imp {Γ : List PLLFormula} {A B : PLLFormula} (d : Der K K' Γ (.ifThen A B)) :
    Nonempty (Der K K' (A :: Γ) B) := inv_imp' d rfl

theorem inv_and' : ∀ {Γ : List PLLFormula} {C : PLLFormula}, Der K K' Γ C →
    ∀ {A B : PLLFormula}, C = .and A B → Nonempty (Der K K' Γ A) ∧ Nonempty (Der K K' Γ B)
  | _, _, .ax _, _, _, e => by cases e
  | _, _, .botL h, _, _, _ => ⟨⟨.botL h⟩, ⟨.botL h⟩⟩
  | _, _, .andL h d, _, _, e => by
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := inv_and' d e
      exact ⟨⟨.andL h e₁⟩, ⟨.andL h e₂⟩⟩
  | _, _, .andR d₁ d₂, _, _, e => by
      cases e
      exact ⟨⟨d₁⟩, ⟨d₂⟩⟩
  | _, _, .orL h d₁ d₂, _, _, e => by
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := inv_and' d₁ e
      obtain ⟨⟨e₃⟩, ⟨e₄⟩⟩ := inv_and' d₂ e
      exact ⟨⟨.orL h e₁ e₃⟩, ⟨.orL h e₂ e₄⟩⟩
  | _, _, .orR₁ _, _, _, e => by cases e
  | _, _, .orR₂ _, _, _, e => by cases e
  | _, _, .impR _, _, _, e => by cases e
  | _, _, .impL h d₁ d₂, _, _, e => by
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := inv_and' d₂ e
      exact ⟨⟨.impL h d₁ e₁⟩, ⟨.impL h d₁ e₂⟩⟩
  | _, _, .laxR _, _, _, e => by cases e
  | _, _, .laxL _ _, _, _, e => by cases e
  | _, _, .laxDnf _ _ _, _, _, e => by cases e
  | Γ, _, .split h hγ d, A, B, e => by
      obtain ⟨f₁⟩ := Decide.allNonempty (β := fun α => Der K K' (α :: Γ) A) _
        fun α hα => (inv_and' (d α hα) e).1
      obtain ⟨f₂⟩ := Decide.allNonempty (β := fun α => Der K K' (α :: Γ) B) _
        fun α hα => (inv_and' (d α hα) e).2
      exact ⟨⟨.split h hγ f₁⟩, ⟨.split h hγ f₂⟩⟩
  | _, _, .lin hα hβ fα fβ hC d₁ d₂, _, _, e => by
      have hC' := hC
      rw [e] at hC'
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := inv_and' d₁ e
      obtain ⟨⟨e₃⟩, ⟨e₄⟩⟩ := inv_and' d₂ e
      exact ⟨⟨.lin hα hβ fα fβ hC'.1 e₁ e₃⟩, ⟨.lin hα hβ fα fβ hC'.2 e₂ e₄⟩⟩
  | _, _, .delay hα hβ fα fβ hC d₁ d₂, _, _, e => by
      have hC' := hC
      rw [e] at hC'
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := inv_and' d₁ e
      obtain ⟨⟨e₃⟩, ⟨e₄⟩⟩ := inv_and' d₂ e
      exact ⟨⟨.delay hα hβ fα fβ hC'.1 e₁ e₃⟩, ⟨.delay hα hβ fα fβ hC'.2 e₂ e₄⟩⟩
  | _, _, .bounded hc hc' hf d, _, _, e => by
      have hf' := hf
      rw [e] at hf'
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := inv_and' d e
      exact ⟨⟨.bounded hc hc' ⟨hf'.1.1, hf'.2.1⟩ e₁⟩, ⟨.bounded hc hc' ⟨hf'.1.2, hf'.2.2⟩ e₂⟩⟩
  | _, _, .noFail d, _, _, _ => ⟨⟨.noFail d⟩, ⟨.noFail d⟩⟩

theorem inv_and {Γ : List PLLFormula} {A B : PLLFormula} (d : Der K K' Γ (.and A B)) :
    Nonempty (Der K K' Γ A) ∧ Nonempty (Der K K' Γ B) := inv_and' d rfl

/-! ## 2. The cut -/

/-- Cut on `α` is admissible (for the fixed sets). -/
abbrev CutFor (K K' : List PLLFormula) (α : PLLFormula) : Prop :=
  ∀ {Δ : List PLLFormula} {C : PLLFormula}, Der K K' Δ C → ∀ {Γ : List PLLFormula},
    (∀ x ∈ Δ, x = α ∨ x ∈ Γ) → Nonempty (Der K K' Γ α) → Nonempty (Der K K' Γ C)

theorem sub_cons {α a : PLLFormula} {Δ Γ : List PLLFormula} (h : ∀ x ∈ Δ, x = α ∨ x ∈ Γ) :
    ∀ x ∈ a :: Δ, x = α ∨ x ∈ a :: Γ := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact .inr (List.mem_cons_self ..)
  · exact (h x hx).imp_right (List.mem_cons_of_mem _)

/-- The induction on the derivation, for one `α`, given the cuts on the
parts of `α`. -/
theorem cutStep {α : PLLFormula} (hα : Flat α)
    (hand : ∀ {A B : PLLFormula}, α = .and A B → CutFor K K' A ∧ CutFor K K' B)
    (himp : ∀ {A B : PLLFormula}, α = .ifThen A B → CutFor K K' A ∧ CutFor K K' B) :
    ∀ {Δ : List PLLFormula} {C : PLLFormula}, Der K K' Δ C → ∀ {Γ : List PLLFormula},
      (∀ x ∈ Δ, x = α ∨ x ∈ Γ) → Nonempty (Der K K' Γ α) → Nonempty (Der K K' Γ C)
  | _, _, .ax h, _, hΔ, e => by
      rcases hΔ _ h with h' | h'
      · rw [h']; exact e
      · exact ⟨.ax h'⟩
  | _, _, .botL h, _, hΔ, e => by
      rcases hΔ _ h with h' | h'
      · rw [← h'] at e
        obtain ⟨e⟩ := e
        exact ⟨.noFail (.laxR e)⟩
      · exact ⟨.botL h'⟩
  | _, _, .andL (A := A) (B := B) h d, Γ, hΔ, e => by
      obtain ⟨d'⟩ := cutStep hα hand himp d (Γ := A :: B :: Γ) (sub_cons (sub_cons hΔ))
        (wkN (fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) e)
      rcases hΔ _ h with h' | h'
      · obtain ⟨cA, cB⟩ := hand h'.symm
        rw [← h'] at e
        obtain ⟨e0⟩ := e
        obtain ⟨⟨eA⟩, eB⟩ := inv_and e0
        obtain ⟨d''⟩ := cA d' (Γ := B :: Γ) (fun x hx => List.mem_cons.1 hx)
          (wkN cons_sub ⟨eA⟩)
        exact cB d'' (fun x hx => List.mem_cons.1 hx) eB
      · exact ⟨.andL h' d'⟩
  | _, _, .andR d₁ d₂, _, hΔ, e => by
      obtain ⟨e₁⟩ := cutStep hα hand himp d₁ hΔ e
      obtain ⟨e₂⟩ := cutStep hα hand himp d₂ hΔ e
      exact ⟨.andR e₁ e₂⟩
  | _, _, .orL (A := A) (B := B) h d₁ d₂, _, hΔ, e => by
      rcases hΔ _ h with h' | h'
      · rw [← h'] at hα; exact (hα.1 : False).elim
      · obtain ⟨e₁⟩ := cutStep hα hand himp d₁ (sub_cons hΔ) (wkN cons_sub e)
        obtain ⟨e₂⟩ := cutStep hα hand himp d₂ (sub_cons hΔ) (wkN cons_sub e)
        exact ⟨.orL h' e₁ e₂⟩
  | _, _, .orR₁ d, _, hΔ, e => by
      obtain ⟨e'⟩ := cutStep hα hand himp d hΔ e
      exact ⟨.orR₁ e'⟩
  | _, _, .orR₂ d, _, hΔ, e => by
      obtain ⟨e'⟩ := cutStep hα hand himp d hΔ e
      exact ⟨.orR₂ e'⟩
  | _, _, .impR d, _, hΔ, e => by
      obtain ⟨e'⟩ := cutStep hα hand himp d (sub_cons hΔ) (wkN cons_sub e)
      exact ⟨.impR e'⟩
  | _, _, .impL (A := A) (B := B) h d₁ d₂, Γ, hΔ, e => by
      obtain ⟨e₁⟩ := cutStep hα hand himp d₁ hΔ e
      obtain ⟨e₂⟩ := cutStep hα hand himp d₂ (sub_cons hΔ) (wkN cons_sub e)
      rcases hΔ _ h with h' | h'
      · obtain ⟨cA, cB⟩ := himp h'.symm
        rw [← h'] at e
        obtain ⟨e0⟩ := e
        obtain ⟨eAB⟩ := inv_imp e0
        have eB := cA eAB (fun x hx => List.mem_cons.1 hx) ⟨e₁⟩
        exact cB e₂ (fun x hx => List.mem_cons.1 hx) eB
      · exact ⟨.impL h' e₁ e₂⟩
  | _, _, .laxR d, _, hΔ, e => by
      obtain ⟨e'⟩ := cutStep hα hand himp d hΔ e
      exact ⟨.laxR e'⟩
  | _, _, .laxL h d, _, hΔ, e => by
      rcases hΔ _ h with h' | h'
      · rw [← h'] at hα; exact (hα.2 : False).elim
      · obtain ⟨e'⟩ := cutStep hα hand himp d (sub_cons hΔ) (wkN cons_sub e)
        exact ⟨.laxL h' e'⟩
  | _, _, .laxDnf hD hα' d, _, hΔ, e => by
      obtain ⟨e'⟩ := cutStep hα hand himp d hΔ e
      exact ⟨.laxDnf hD hα' e'⟩
  | _, C, .split h hγ d, Γ, hΔ, e => by
      rcases hΔ _ h with h' | h'
      · rw [← h'] at hα; exact (hγ hα.1).elim
      · obtain ⟨f⟩ := Decide.allNonempty (β := fun α => Der K K' (α :: Γ) C) _
          fun α' hα' => cutStep hα hand himp (d α' hα') (sub_cons hΔ) (wkN cons_sub e)
        exact ⟨.split h' hγ f⟩
  | _, _, .lin hα₁ hβ₁ fα fβ hC d₁ d₂, _, hΔ, e => by
      obtain ⟨e₁⟩ := cutStep hα hand himp d₁ (sub_cons hΔ) (wkN cons_sub e)
      obtain ⟨e₂⟩ := cutStep hα hand himp d₂ (sub_cons hΔ) (wkN cons_sub e)
      exact ⟨.lin hα₁ hβ₁ fα fβ hC e₁ e₂⟩
  | _, _, .delay hα₁ hβ₁ fα fβ hC d₁ d₂, _, hΔ, e => by
      obtain ⟨e₁⟩ := cutStep hα hand himp d₁ (sub_cons hΔ) (wkN cons_sub e)
      obtain ⟨e₂⟩ := cutStep hα hand himp d₂ (sub_cons hΔ) (wkN cons_sub e)
      exact ⟨.delay hα₁ hβ₁ fα fβ hC e₁ e₂⟩
  | _, _, .bounded hc hc' hf d, _, hΔ, e => by
      obtain ⟨e'⟩ := cutStep hα hand himp d (sub_cons hΔ) (wkN cons_sub e)
      exact ⟨.bounded hc hc' hf e'⟩
  | _, _, .noFail d, _, hΔ, e => by
      obtain ⟨e'⟩ := cutStep hα hand himp d hΔ e
      exact ⟨.noFail e'⟩

/-- **Flat cuts are admissible** (for fixed sets `K`, `K'`). -/
theorem flatCut : ∀ (α : PLLFormula), Flat α → CutFor K K' α
  | .prop _, hα => cutStep hα (fun e => by cases e) (fun e => by cases e)
  | .falsePLL, hα => cutStep hα (fun e => by cases e) (fun e => by cases e)
  | .and A B, hα => cutStep hα (fun e => by
        have h := PLLFormula.and.inj e
        rw [← h.1, ← h.2]
        exact ⟨flatCut A ⟨hα.1.1, hα.2.1⟩, flatCut B ⟨hα.1.2, hα.2.2⟩⟩)
      (fun e => by cases e)
  | .ifThen A B, hα => cutStep hα (fun e => by cases e) (fun e => by
        have h := PLLFormula.ifThen.inj e
        rw [← h.1, ← h.2]
        exact ⟨flatCut A ⟨hα.1.1, hα.2.1⟩, flatCut B ⟨hα.1.2, hα.2.2⟩⟩)
  | .or _ _, hα => (hα.1 : False).elim
  | .somehow _, hα => (hα.2 : False).elim

/-- The cut, in the plain form. -/
theorem flat_cut {Γ : List PLLFormula} {α C : PLLFormula} (hα : Flat α)
    (h₁ : Nonempty (Der K K' Γ α)) (h₂ : Nonempty (Der K K' (α :: Γ) C)) :
    Nonempty (Der K K' Γ C) := by
  obtain ⟨d⟩ := h₂
  exact flatCut α hα d (fun x hx => List.mem_cons.1 hx) h₁

end FlatCut

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Quot.sound]
