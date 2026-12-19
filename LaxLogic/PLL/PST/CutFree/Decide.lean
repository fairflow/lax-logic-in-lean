import LaxLogic.PLL.PST.CutFree.Results
import LaxLogic.PLL.PST.Run.Decide

/-!
# PST stage 5, task 1: a computable decision of the calculus, proved with choice

The function `fun Γ C => Run.validB (impChain Γ C)` decides `G` on `◯`-free
sequents (`decides`).  The proof uses `Classical.choice` (through `c2` and
the frame semantics of `CircuitComplete.lean`), so this file does **not**
prove the goal `C5`, whose claim is a choice-free proof: `C5` stays OPEN.
(With choice, the statement `C5` alone would be trivial; the content here is
that this particular computable function decides `G`.)
-/

open PLLFormula

namespace PLLND.PST.CutFree
open PLLND.Circuits PLLND.PST.Fragment

theorem impChain_isIPL : ∀ {Γ : List PLLFormula} {C : PLLFormula}, (∀ γ ∈ Γ, isIPL γ) →
    isIPL C → isIPL (impChain Γ C)
  | [], _, _, hC => hC
  | γ :: _, _, h, hC => ⟨h γ (List.mem_cons_self ..),
      impChain_isIPL (fun x hx => h x (List.mem_cons_of_mem _ hx)) hC⟩

/-- **A computable decision of `G`**, on `◯`-free sequents (proof with choice). -/
theorem decides (Γ : List PLLFormula) (C : PLLFormula) (hΓ : ∀ γ ∈ Γ, isIPL γ)
    (hC : isIPL C) : Run.validB (impChain Γ C) = true ↔ G Γ C := by
  rw [Run.fastDecision]
  constructor
  · intro hv
    have h₁ : CirD ∅ (impChain Γ C) := (cirD_iff _).2 hv
    have h₂ : ID IAx ∅ (impChain Γ C) :=
      (conservative_iff (Γ := ∅) (fun _ h => absurd h (Set.notMem_empty _))
        (impChain_isIPL hΓ hC)).1 h₁
    exact c2 Γ C hΓ hC (id_open Γ (ID.mono (Set.empty_subset _) h₂) fun _ hf => ID.hyp hf)
  · intro hG
    exact (cirD_iff _).1 (toCirD (fun _ => iax_cirD)
      (id_close Γ (ID.mono Set.subset_union_right (c1 Γ C hG))))

end PLLND.PST.CutFree

#axioms_within_file [propext, Classical.choice, Quot.sound]
