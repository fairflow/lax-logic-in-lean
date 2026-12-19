import LaxLogic.PLL.PST.Complexity.Statements
import LaxLogic.PLL.Semantics.CircuitComplete

/-!
# PST, stage 5, task 4: X1, small countermodels

2026-12-19.  Proofs of `SmallCountermodels` and `CountermodelSound`
(`Complexity/Statements.lean`).

* `card_le_of_chain`: a chain of subsets of a finite set `𝒱` has at most
  `|𝒱| + 1` members, since distinct members of a chain have distinct sizes.
* `smallCountermodels`: completeness for frames (`cirD_of_frames`) gives,
  for an `∨`-free formula that is not derivable, a frame whose states are
  subsets of its atoms in which it is false; the chain of states is bounded
  by `card_le_of_chain`.  `cirD_iff` connects derivability and validity.
* `countermodelSound`: `trueIn_of_force`.

Choice enters through the library's completeness for frames
(`cirD_of_frames`, by Zorn's lemma on theories) and its soundness for frames
(`trueIn_of_force`), and through `by_contra` here.
-/

open PLLFormula

namespace PLLND.PST.Complexity.Small
open PLLND.Circuits PLLND.PST.Complexity

/-- A chain of subsets of `𝒱` has at most `|𝒱| + 1` members. -/
theorem card_le_of_chain {𝒱 : Finset String} {𝒞 : Finset (Finset String)}
    (h𝒞 : 𝒞 ⊆ 𝒱.powerset) (hc : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ⊆ Y ∨ Y ⊆ X) :
    𝒞.card ≤ 𝒱.card + 1 := by
  have hinj : Set.InjOn Finset.card (𝒞 : Set (Finset String)) := by
    intro X hX Y hY hXY
    rcases hc X hX Y hY with h | h
    · exact Finset.eq_of_subset_of_card_le h hXY.ge
    · exact (Finset.eq_of_subset_of_card_le h hXY.le).symm
  calc 𝒞.card = (𝒞.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (𝒱.card + 1)).card := by
        refine Finset.card_le_card fun k hk => ?_
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_range.2
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 (h𝒞 hX))))
    _ = 𝒱.card + 1 := Finset.card_range _

/-- **X1.** -/
theorem smallCountermodels : SmallCountermodels := by
  intro φ hφ hV
  have hD : ¬ CirD ∅ φ := fun h => hV ((cirD_iff φ).1 h)
  have hOver : Over (atoms φ).toFinset φ := fun p hp => List.mem_toFinset.2 hp
  by_contra hcon
  refine hD (cirD_of_frames hφ hOver fun 𝒞 h𝒞 ℰ _ hF => ?_)
  by_contra hT
  exact hcon ⟨𝒞, ℰ, hF, fun X hX => Finset.mem_powerset.1 (h𝒞 hX),
    card_le_of_chain h𝒞 hF.1, hT⟩

/-- **X1, the check.** -/
theorem countermodelSound : CountermodelSound := by
  intro φ 𝒞 ℰ hφ hF hT hV
  exact hT (trueIn_of_force hφ ((unboundedValid_iff φ).1 hV _ pos Set.univ _) hF)

end PLLND.PST.Complexity.Small

#axioms_within PLLND.PST.Complexity.Small.smallCountermodels [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Complexity.Small.countermodelSound [propext, Classical.choice, Quot.sound]
#axioms_within_file [propext, Classical.choice, Quot.sound]
