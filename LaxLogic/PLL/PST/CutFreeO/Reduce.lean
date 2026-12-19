import LaxLogic.PLL.PST.CutFreeO.Results
import LaxLogic.PLL.PST.CutFreeO.FlatCut

/-!
# PST stage 5, task 2: the leaves `F ⇒ ◯D` reduced to a statement about PLL

The obligation `OLeaf` (completeness of `H` at the leaves `F ⇒ ◯D`, `F`, `D`
`∨`-free) follows from `ClaimW2`, a statement about derivability in PLL:

    St ⊢ F ⇒ ◯D,   Θ decides every Lin pair and every Delay pair of K,
    Φ ⊇ { α ∈ K : St ⊢ F ⇒ α }
    ⟹  PLL ⊢ ¬◯⊥, Θ, Φ, F ⇒ ◯D

(`K` the comparison set of the end sequent; all its members are flat).
`ClaimW2` is OPEN.  The proof of the reduction (`oleaf_of_claimW2`): *Lin*
and *Delay* on every pair of `K` (`lin_all`, `delay_all`); at each leaf,
cut elimination for G3iLL and `sc_embed` give an `H`-derivation of
`Φ, Θ, Δ ⇒ ◯D`; each `α ∈ Φ` has an `H`-derivation of `Θ, Δ ⇒ α` (a flat
goal: `flat_leaf`); the flat cuts are admissible (`FlatCut.flat_cut`).

`ClaimW` of `Route.lean` (the same without `Φ`) is REFUTED; its witness
`std p ↠ q ⇒ ◯q` has `q ∈ Φ`.
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits PLLND.PST.Fragment
open PLLND.PST.CutFree (dnf sub cl₀ sub_orFree)

/-- The first *Delay* formula of a pair. -/
abbrev dl (α β : PLLFormula) : PLLFormula := .ifThen (.somehow α) (.somehow β)

/-- The second *Delay* formula of a pair. -/
abbrev dr (α β : PLLFormula) : PLLFormula := .ifThen (dl α β) (.somehow α)

/-- *Delay* on every pair of a list. -/
theorem delay_all {K K' : List PLLFormula} {C : PLLFormula} (hC : OrFree C) :
    ∀ (ps : List (PLLFormula × PLLFormula)),
      (∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K ∧ Flat p.1 ∧ Flat p.2) → ∀ Δ : List PLLFormula,
      (∀ Θ : List PLLFormula, (∀ p ∈ ps, dl p.1 p.2 ∈ Θ ∨ dr p.1 p.2 ∈ Θ) →
        Nonempty (Der K K' (Θ ++ Δ) C)) →
      Nonempty (Der K K' Δ C)
  | [], _, _, h => h [] (fun _ h => absurd h List.not_mem_nil)
  | p :: ps, hps, Δ, h => by
      obtain ⟨hα, hβ, hα', hβ'⟩ := hps p (List.mem_cons_self ..)
      have hps' := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      have side : ∀ x, (x = dl p.1 p.2 ∨ x = dr p.1 p.2) →
          Nonempty (Der K K' (x :: Δ) C) := fun x hxe =>
        delay_all hC ps hps' (x :: Δ) fun Θ hor => by
          have := h (Θ ++ [x]) (by
              intro q hq
              rcases List.mem_cons.1 hq with rfl | hq
              · rcases hxe with rfl | rfl
                · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
                · exact .inr (List.mem_append_right _ (List.mem_singleton_self _))
              · exact (hor q hq).imp (List.mem_append_left _) (List.mem_append_left _))
          rwa [List.append_assoc, List.singleton_append] at this
      obtain ⟨d₁⟩ := side (dl p.1 p.2) (.inl rfl)
      obtain ⟨d₂⟩ := side (dr p.1 p.2) (.inr rfl)
      exact ⟨.delay hα hβ hα' hβ' hC d₁ d₂⟩

/-- Cuts on a list of flat formulas, each derivable. -/
theorem cut_list {K K' Γ : List PLLFormula} {C : PLLFormula} :
    ∀ Φ : List PLLFormula, (∀ φ ∈ Φ, Flat φ ∧ Nonempty (Der K K' Γ φ)) →
      Nonempty (Der K K' (Φ ++ Γ) C) → Nonempty (Der K K' Γ C)
  | [], _, h => h
  | φ :: Φ, hΦ, h => by
      have h1 := hΦ φ (List.mem_cons_self ..)
      refine cut_list Φ (fun ψ hψ => hΦ ψ (List.mem_cons_of_mem _ hψ)) ?_
      exact FlatCut.flat_cut h1.1 (FlatCut.wkN (fun x hx => List.mem_append_right _ hx) h1.2) h

/-- `Θ` decides every *Lin* pair and every *Delay* pair of `K`. -/
def Decides (K Θ : List PLLFormula) : Prop :=
  ∀ α ∈ K, ∀ β ∈ K, (PLLFormula.ifThen α β ∈ Θ ∨ PLLFormula.ifThen β α ∈ Θ) ∧
    (dl α β ∈ Θ ∨ dr α β ∈ Θ)

/-- **ClaimW2** (OPEN): a leaf `F ⇒ ◯D` valid in St is derivable in PLL from
`¬◯⊥`, the decided comparisons `Θ` and the flat St-consequences `Φ` of `F`
in the comparison set. -/
def ClaimW2 : Prop :=
  ∀ (Γ : List PLLFormula) (C D : PLLFormula) (F Θ Φ : List PLLFormula),
    OrFree D → PLLFormula.somehow D ∈ cl₀ Γ C → (∀ f ∈ F, OrFree f ∧ f ∈ cl₀ Γ C) →
    CirD {x | x ∈ F} (.somehow D) → Decides (compSet Γ C) Θ →
    (∀ α ∈ compSet Γ C, CirD {x | x ∈ F} α → α ∈ Φ) →
    LD (nf :: (Θ ++ Φ ++ F)) (.somehow D)

/-- **The reduction**: `ClaimW2` gives the obligation for the leaves. -/
theorem oleaf_of_claimW2 (hW : ClaimW2) : OLeaf := by
  intro Γ C D hD hM F Δ hF hFΔ hv
  have I := inv_cl₀ Γ C
  have hDo : OrFree (PLLFormula.somehow D) := hD
  let ps : List (PLLFormula × PLLFormula) :=
    (compSet Γ C).flatMap fun a => (compSet Γ C).map fun b => (a, b)
  have hmem : ∀ α ∈ compSet Γ C, ∀ β ∈ compSet Γ C, (α, β) ∈ ps := fun α hα β hβ =>
    List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨β, hβ, rfl⟩⟩
  have hps : ∀ p ∈ ps, p.1 ∈ compSet Γ C ∧ p.2 ∈ compSet Γ C ∧ Flat p.1 ∧ Flat p.2 := by
    intro p hp
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    exact ⟨ha, hb, compSet_flat ha, compSet_flat hb⟩
  refine lin_all hDo ps hps Δ fun Θ₁ _ hor₁ => ?_
  refine delay_all hDo ps hps (Θ₁ ++ Δ) fun Θ₂ hor₂ => ?_
  have hdec : Decides (compSet Γ C) (Θ₂ ++ Θ₁) := fun α hα β hβ =>
    ⟨(hor₁ _ (hmem α hα β hβ)).imp (List.mem_append_right _) (List.mem_append_right _),
      (hor₂ _ (hmem α hα β hβ)).imp (List.mem_append_left _) (List.mem_append_left _)⟩
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : List PLLFormula,
      ∀ α, α ∈ Φ ↔ α ∈ compSet Γ C ∧ CirD {x | x ∈ F} α :=
    ⟨(compSet Γ C).filter fun α => decide (CirD {x | x ∈ F} α), fun α => by
      rw [List.mem_filter, decide_eq_true_iff]⟩
  obtain ⟨r⟩ := hW Γ C D F (Θ₂ ++ Θ₁) Φ hD hM hF hv hdec
    (fun α hα h => (hΦ α).2 ⟨hα, h⟩)
  obtain ⟨n, d⟩ := cutElimination.mp ⟨r⟩
  have hmain : Nonempty (Der (compSet Γ C) (boundSet Γ C) (Φ ++ (Θ₂ ++ (Θ₁ ++ Δ)))
      (.somehow D)) :=
    sc_embed d fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl rfl
      · right
        rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · rcases List.mem_append.1 hx with hx | hx
            · exact List.mem_append_right _ (List.mem_append_left _ hx)
            · exact List.mem_append_right _ (List.mem_append_right _
                (List.mem_append_left _ hx))
          · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (hFΔ _ hx)))
  refine cut_list Φ (fun φ hφ => ?_) hmain
  obtain ⟨hφK, hφv⟩ := (hΦ φ).1 hφ
  refine ⟨compSet_flat hφK, flat_leaf (fun f hf => (hF f hf).1) (compSet_flat hφK)
    (fun s hs => ?_) (fun c hc => ?_) hφv
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (hFΔ f hf)))⟩
  · obtain ⟨x, hx, hs'⟩ := List.mem_flatMap.1 hs
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx] at hs'
      exact compSet_sub hφK hs'
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      exact I.hcomp f (hF f hf).2 (hF f hf).1 s hs'
  · obtain ⟨f, hf, hs⟩ := mem_bodies.1 hc
    exact I.hbound c (I.hsub f (hF f hf).2 _ hs)
      (sub_orFree (hF f hf).1 hs : OrFree (.somehow c))

/-- **D2 from ClaimW2.** -/
theorem d2_of_claimW2 (hW : ClaimW2) : D2 := d2_of_oleaf (oleaf_of_claimW2 hW)

/-- **D3 from ClaimW2.** -/
theorem d3_of_claimW2 (hW : ClaimW2) : D3 := d3_of_oleaf (oleaf_of_claimW2 hW)

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Classical.choice, Quot.sound]
