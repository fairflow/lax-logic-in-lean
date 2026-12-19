import LaxLogic.PLL.PST.CutFreeO.Canonical
import LaxLogic.PLL.PST.CutFreeO.Decide

/-!
# PST stage 5, task 3: the goals D1₂–D5₂

The canonical frame of `Canonical.lean`, for the sets of an end sequent
`Γ ⇒ C` (`K = compSet Γ C`, `K' = boundSet Γ C`, `U = clO Γ C`,
`M = (· ∈ cl₀ Γ C)`), gives `LeafCounter`; with soundness of `CirD` for
the circuit frames (`valid_of_cirD`) it gives `LeafO` and `OLeaf`, hence
completeness (`d2₂`) and cut admissibility (`d3₂`) by the reductions of task 2
(`d2_of_oleaf`, `d3_of_oleaf`).  D1₂, D4₂, D5₂ are task 2's D1, D4, D5 (the
calculus is the same).
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (sub cl₀ mem_sub_self impChain mem_cl₀_sub)

namespace Canon

theorem hyp (Γ : List PLLFormula) (C : PLLFormula) (hbot : PLLFormula.falsePLL ∈ compSet Γ C) :
    Hyp (compSet Γ C) (boundSet Γ C) (clO Γ C) (· ∈ cl₀ Γ C) where
  uSub := fun _ h _ h' => mem_clO_sub h h'
  kU := fun _ h => clO_of_comp h
  kFlat := fun _ h => compSet_flat h
  kSub := fun _ h _ h' => compSet_sub h h'
  linU := fun _ hα _ hβ => (clO_pair hα hβ).1
  delU := fun _ hα _ hβ => (clO_pair hα hβ).2.2.2
  stdU := fun _ h => ⟨boundSet_orFree h, (clO_bound h).1⟩
  botK := hbot
  mU := fun _ h => clO_of_cl₀ h
  mSub := fun _ h _ h' => mem_cl₀_sub h h'
  mComp := fun _ h hφ _ hs => mem_compSet h hφ hs
  mBound := fun _ h hc => mem_boundSet h hc

theorem bot_sub_nn (D : PLLFormula) : PLLFormula.falsePLL ∈ sub (nn (.somehow D)) := by
  simp [nn, notPLL, sub]

end Canon

/-- **The countermodel of an underivable leaf.** -/
theorem leafCounter : LeafCounter := by
  intro Γ C D F hF hD hDM nd
  have hbot : PLLFormula.falsePLL ∈ compSet Γ C :=
    mem_compSet hDM (hD : OrFree (.somehow D)) (Canon.bot_sub_nn D)
  exact Canon.leaf_counter_abs (Canon.hyp Γ C hbot) hD hDM
    (fun f hf => ⟨(hF f hf).2, (hF f hf).1⟩) (fun d => nd.false d.some)

/-- A valid leaf (in `CirD`) is derivable. -/
theorem leaf_of_cirD {Γ : List PLLFormula} {C D : PLLFormula} {F : List PLLFormula}
    (hF : ∀ f ∈ F, OrFree f ∧ f ∈ cl₀ Γ C) (hD : OrFree D) (hDM : PLLFormula.somehow D ∈ cl₀ Γ C)
    (h : CirD {x | x ∈ F} (.somehow D)) :
    Nonempty (Der (compSet Γ C) (boundSet Γ C) F (.somehow D)) := by
  by_contra hn
  obtain ⟨𝒞, ℰ, hFr, X, hX, hFX, hDX⟩ :=
    leafCounter Γ C D F hF hD hDM (not_nonempty_iff.1 hn)
  exact hDX (Canon.tr_impChain_false hX F
    ((valid_of_cirD (C := .somehow D) (fun f hf => (hF f hf).1) hD h hFr).2 X hX) hFX)

/-- **The leaves are complete.** -/
theorem leafO : LeafO := fun _ _ _ _ hF hD hDM h =>
  leaf_of_cirD hF hD hDM ((Wait.sixSchemas _ _).1 h)

/-- The hypothesis `OLeaf` of task 2's reduction. -/
theorem oleaf : OLeaf := by
  intro Γ C D hD hDM F Δ hF hFΔ h
  exact FlatCut.wkN hFΔ (leaf_of_cirD (fun f hf => ⟨(hF f hf).1, (hF f hf).2⟩) hD hDM h)

/-- **D1₂, soundness.** -/
theorem d1₂ : D1₂ := d1

/-- **D2₂, completeness.** -/
theorem d2₂ : D2₂ := d2_of_oleaf oleaf

/-- **D3₂, cut admissibility.** -/
theorem d3₂ : D3₂ := d3_of_oleaf oleaf

/-- **D4₂, analyticity.** -/
theorem d4₂ : D4₂ := d4

/-- **D5₂, decidability.** -/
theorem d5₂ : D5₂ := Decide.d5

end PLLND.PST.CutFreeO

#axioms_within PLLND.PST.CutFreeO.d1₂ [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.CutFreeO.d2₂ [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.CutFreeO.d3₂ [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.CutFreeO.d4₂ [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.CutFreeO.d5₂ [propext, Quot.sound]
#axioms_within_file [propext, Classical.choice, Quot.sound]
