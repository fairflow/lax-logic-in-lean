import LaxLogic.PLL.PST.Statements

/-!
# PST: the finite model property

The goals `CanonicalModel` and `FiniteModelProperty` of
`LaxLogic/PLL/PST/Statements.lean`.

The model `canonModel 𝒱` has as its worlds the nonempty up-sets of the points
on `𝒱`, a point being a world of a frame on `𝒱` in which no waiting world is
in the last state (`PPt`, `upModel`, `CircuitSchematicFrames.lean`); an atom
holds at a world when it is true at each point of it.

* `canon_force_iff`: a formula is forced at a world `U` iff one disjunct of
  its normal form is true at every point of `U`.  This is `IsTruth.force_iff`
  at the identity substitution, for truth with the states not renamed.
* `canon_force_of_valid`: a valid formula is forced at every world of
  `canonModel 𝒱`, whatever its atoms (`exists_derivable`: a disjunct of its
  normal form is true in all frames).
* `valid_of_canon_force`: a formula on the atoms `𝒱` that is forced at the
  world of all points is valid (`frameValid_of_proper`,
  `unboundedValid_iff_frames`).
* `valid_iff_force_allPoints`: so that one world decides.
* `canonicalModel : CanonicalModel`.
* `finiteModelProperty : FiniteModelProperty`.
-/

open PLLFormula

namespace PLLND.PST.FiniteModel
open PLLND.Circuits

/-- Truth at a point with the states not renamed is `Pt.T`. -/
theorem te_id_iff {𝒱 : Finset String} (α : PLLFormula) (k : PPt 𝒱) :
    TE (fun _ X => X) α k ↔ Pt.T α k.1 := by
  simp only [TE, Finset.image_id', Pt.T]

/-- Forcing in `canonModel 𝒱`: one disjunct of the normal form is true at every
point of the world. -/
theorem canon_force_iff (𝒱 : Finset String) (φ : PLLFormula) (U : (canonModel 𝒱).W) :
    (canonModel 𝒱).force U φ ↔ ∃ α ∈ nf φ, ∀ k ∈ U.1, Pt.T α k.1 := by
  have hT := isTruth_TE (𝒱 := 𝒱) (e := fun _ X => X) fun _ _ _ => Iff.rfl
  have h := hT.force_iff PLLFormula.prop (v := canonVal 𝒱)
    (hv := fun _ _ _ hED hD k hk => hD k (hED hk))
    (fun a U => ⟨fun h => ⟨.prop a, List.mem_singleton.2 rfl,
        fun k hk => (te_id_iff _ k).2 (h k hk)⟩,
      fun ⟨α, hα, h⟩ k hk => (te_id_iff _ k).1 (List.mem_singleton.1 hα ▸ h k hk)⟩) φ U
  rw [subst_id] at h
  exact h.trans (exists_congr fun α => and_congr_right fun _ =>
    forall_congr' fun k => imp_congr_right fun _ => te_id_iff α k)

/-- A valid formula is forced at every world of `canonModel 𝒱`, whatever its
atoms. -/
theorem canon_force_of_valid (𝒱 : Finset String) {ψ : PLLFormula} (h : UnboundedValid ψ)
    (U : (canonModel 𝒱).W) : (canonModel 𝒱).force U ψ := by
  obtain ⟨α, hα, hα', _⟩ := exists_derivable (𝒱 := (atoms ψ).toFinset)
    ((unboundedValid_iff ψ).1 h _ pos Set.univ _) fun p hp => List.mem_toFinset.2 hp
  refine (canon_force_iff 𝒱 ψ U).2 ⟨α, hα, fun k _ => ?_⟩
  have h := hα' _ _ k.1.frame
  unfold Pt.T
  cases hk : k.1.run with
  | true => exact h.1 _ k.1.mem
  | false => exact h.2 _ (k.1.wait hk)

/-- The running world of the frame with the one state `∅` and no waiting
world: a point on any `𝒱`. -/
def pt₀ (𝒱 : Finset String) : PPt 𝒱 :=
  ⟨⟨⟨{∅}, by simp⟩, ⟨∅, by simp⟩, true, ⟨∅, by simp⟩,
    ⟨by simp, by simp⟩, by simp, fun h => Bool.noConfusion h⟩,
    fun X hX => absurd hX (Finset.notMem_empty X)⟩

/-- The world of all points. -/
def allPoints (𝒱 : Finset String) : (canonModel 𝒱).W :=
  ⟨Set.univ, ⟨pt₀ 𝒱, trivial⟩, fun _ _ _ _ => trivial⟩

/-- A formula on the atoms `𝒱` that is forced at the world of all points is
valid. -/
theorem valid_of_canon_force {𝒱 : Finset String} {φ : PLLFormula} (h𝒱 : Over 𝒱 φ)
    (h : (canonModel 𝒱).force (allPoints 𝒱) φ) : UnboundedValid φ := by
  obtain ⟨α, hα, h⟩ := (canon_force_iff 𝒱 φ (allPoints 𝒱)).1 h
  refine (unboundedValid_iff_frames h𝒱).2 ⟨α, hα,
    frameValid_of_proper fun 𝒞 h𝒞 ℰ hℰ hF hp => ⟨fun X hX => ?_, fun X hX => ?_⟩⟩
  · exact h ⟨⟨⟨𝒞, h𝒞⟩, ⟨ℰ, hℰ⟩, true, ⟨X, Finset.mem_powerset.1 h𝒞 hX⟩, hF, hX,
      fun h => Bool.noConfusion h⟩, hp⟩ trivial
  · exact h ⟨⟨⟨𝒞, h𝒞⟩, ⟨ℰ, hℰ⟩, false, ⟨X, Finset.mem_powerset.1 hℰ hX⟩, hF, hF.2 hX,
      fun _ => hX⟩, hp⟩ trivial

/-- One world decides: a formula on the atoms `𝒱` is valid iff it is forced at
the world of all points of `canonModel 𝒱`. -/
theorem valid_iff_force_allPoints {𝒱 : Finset String} {φ : PLLFormula} (h𝒱 : Over 𝒱 φ) :
    UnboundedValid φ ↔ (canonModel 𝒱).force (allPoints 𝒱) φ :=
  ⟨fun h => canon_force_of_valid 𝒱 h _, valid_of_canon_force h𝒱⟩

/-- `canonModel 𝒱` is finite. -/
theorem canonModel_finite (𝒱 : Finset String) : Finite (canonModel 𝒱).W :=
  inferInstanceAs (Finite (upModel 𝒱 _ _).W)

/-- **The canonical model.**  A formula on the atoms `𝒱` is valid iff it is
forced at every world of the one finite model `canonModel 𝒱`. -/
theorem canonicalModel : CanonicalModel := fun 𝒱 _ h𝒱 =>
  ⟨fun h U => canon_force_of_valid 𝒱 h U, fun h => valid_of_canon_force h𝒱 (h (allPoints 𝒱))⟩

/-- **The finite model property.**  A formula `φ` that is not valid is not
forced at the world of all points of the finite model on the atoms of `φ`, and
that model forces every valid formula at every world. -/
theorem finiteModelProperty : FiniteModelProperty := fun φ hφ =>
  ⟨canonModel (atoms φ).toFinset, canonModel_finite _,
    fun _ hψ w => canon_force_of_valid _ hψ w,
    allPoints _, fun h => hφ (valid_of_canon_force (fun _ hp => List.mem_toFinset.2 hp) h)⟩

end PLLND.PST.FiniteModel

#axioms_within PLLND.PST.FiniteModel.canonicalModel [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.FiniteModel.finiteModelProperty [propext, Classical.choice, Quot.sound]
