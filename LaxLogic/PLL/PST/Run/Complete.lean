import LaxLogic.PLL.PST.Run.Refute
import LaxLogic.PLL.PST.Results

/-!
# PST, stage 3 (Run): what a certificate shows, and that there always is one

2026-12-18, stage 3 of the campaign `LaxLogic/PLL/PST/campaign/`.  The
statements are in `LaxLogic/PLL/PST/RunStatements.lean`.

* `refutableIff : RefutableIff` (**R2**): `Refutable φ ↔ ¬ UnboundedValid φ`.
  This is where the classical axioms of the completeness theorem enter
  (`exists_derivable`, `unboundedValid_iff_frames`).
* `refutesComplete : RefutesComplete` (**R3**): a formula that is not valid
  has a certificate.  The frame that `Refutable` gives is turned into data
  with `Finset.toList` (`family_toList`).
* `refutesNoDerivation : RefutesNoDerivation` (**R5**): a certificate shows
  that the formula has no derivation in St (`stComplete`).

Within `[propext, Classical.choice, Quot.sound]`; the pins are at the end.
-/

open PLLND PLLFormula PLLND.Circuits

namespace PLLND.PST.Run

/-! ## 1. R2 -/

/-- **R2.**  `Refutable` is the failure of validity. -/
theorem refutableIff : RefutableIff := by
  intro φ
  have h𝒱 : Over (atoms φ).toFinset φ := fun p hp => List.mem_toFinset.2 hp
  constructor
  · intro hR hV
    obtain ⟨α, hα, hT, _⟩ :=
      exists_derivable ((unboundedValid_iff φ).1 hV _ pos Set.univ _) h𝒱
    obtain ⟨𝒞, ℰ, hF, hn⟩ := hR α hα
    exact hn (hT 𝒞 ℰ hF)
  · intro hV α hα
    by_contra hcon
    refine hV ((unboundedValid_iff_frames h𝒱).2 ⟨α, hα, fun 𝒞 _ ℰ _ hF => ?_⟩)
    by_contra hT
    exact hcon ⟨𝒞, ℰ, hF, hT⟩

/-! ## 2. The check accepts a world of a frame at which the formula is false -/

theorem dec_true {p : Prop} {inst : Decidable p} (h : p) : @decide p inst = true :=
  @decide_eq_true p inst h

theorem bnot_dec {p : Prop} {inst : Decidable p} (h : ¬ p) : (!@decide p inst) = true := by
  rw [@decide_eq_false p inst h]; rfl

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem ite_bool_true {m a b : Bool} (h₁ : m = true → a = true) (h₂ : m = false → b = true) :
    (if m = true then a else b) = true := by
  cases m with
  | true => exact h₁ rfl
  | false => exact h₂ rfl

theorem Point.refutes_of {c : Point} {α : PLLFormula} (hF : IsFrame c.frameC c.frameE)
    (h₁ : c.running = true → c.world ∈ c.frameC) (h₂ : c.running = false → c.world ∈ c.frameE)
    (hn : ¬ Tr c.frameC c.frameE α c.running c.world) : c.refutes α = true := by
  unfold Point.refutes
  exact band_intro (band_intro (dec_true hF)
    (ite_bool_true (fun h => dec_true (h₁ h)) fun h => dec_true (h₂ h))) (bnot_dec hn)

/-! ## 3. A frame as data -/

theorem mem_family {l : List (List String)} {X : Finset String} :
    X ∈ family l ↔ ∃ s ∈ l, toFin s = X := by
  unfold family
  rw [@mem_toFin _ finDecEq, List.mem_map]

/-- Every set of states is the family of a list. -/
theorem family_toList (𝒞 : Finset (Finset String)) :
    family (𝒞.toList.map Finset.toList) = 𝒞 := by
  ext X
  rw [mem_family]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hs
    rw [toFin_toList]
    exact Finset.mem_toList.1 hY
  · intro hX
    exact ⟨X.toList, List.mem_map.2 ⟨X, Finset.mem_toList.2 hX, rfl⟩, toFin_toList X⟩

/-- A frame in which `α` is not true has a world, as data, that the check
accepts. -/
theorem exists_point {𝒞 ℰ : Finset (Finset String)} {α : PLLFormula} (hF : IsFrame 𝒞 ℰ)
    (hn : ¬ TrueIn 𝒞 ℰ α) : ∃ c : Point, c.refutes α = true := by
  have key : ∀ (m : Bool) (X : Finset String), (m = true → X ∈ 𝒞) → (m = false → X ∈ ℰ) →
      ¬ Tr 𝒞 ℰ α m X → ∃ c : Point, c.refutes α = true := by
    intro m X h1 h2 h3
    refine ⟨⟨𝒞.toList.map Finset.toList, ℰ.toList.map Finset.toList, m, X.toList⟩,
      Point.refutes_of ?_ ?_ ?_ ?_⟩
    · show IsFrame (family _) (family _)
      rw [family_toList, family_toList]
      exact hF
    · show m = true → toFin X.toList ∈ family _
      rw [family_toList, toFin_toList]
      exact h1
    · show m = false → toFin X.toList ∈ family _
      rw [family_toList, toFin_toList]
      exact h2
    · show ¬ Tr (family _) (family _) α m (toFin X.toList)
      rw [family_toList, family_toList, toFin_toList]
      exact h3
  by_contra hcon
  refine hn ⟨fun X hX => ?_, fun X hX => ?_⟩
  · by_contra h
    exact hcon (key true X (fun _ => hX) (fun h' => Bool.noConfusion h') h)
  · by_contra h
    exact hcon (key false X (fun h' => Bool.noConfusion h') (fun _ => hX) h)

/-- One world for each member of a list. -/
theorem exists_points : ∀ l : List PLLFormula, (∀ α ∈ l, ∃ c : Point, c.refutes α = true) →
    ∃ cs : List Point, l.length = cs.length ∧
      (l.zip cs).all (fun p => p.2.refutes p.1) = true
  | [], _ => ⟨[], rfl, rfl⟩
  | α :: l, h => by
      obtain ⟨c, hc⟩ := h α (List.mem_cons_self ..)
      obtain ⟨cs, hlen, hall⟩ := exists_points l fun β hβ => h β (List.mem_cons_of_mem _ hβ)
      refine ⟨c :: cs, congrArg Nat.succ hlen, ?_⟩
      show (c.refutes α && (l.zip cs).all fun p => p.2.refutes p.1) = true
      exact band_intro hc hall

/-! ## 4. R3 and R5 -/

/-- **R3.**  Every formula that is not valid has a certificate. -/
theorem refutesComplete : RefutesComplete := by
  intro φ hV
  have hR : Refutable φ := (refutableIff φ).2 hV
  obtain ⟨cs, hlen, hall⟩ := exists_points (nf φ) fun α hα => by
    obtain ⟨𝒞, ℰ, hF, hn⟩ := hR α hα
    exact exists_point hF hn
  refine ⟨cs, ?_⟩
  unfold refutes
  exact band_intro (dec_true hlen) hall

/-- **R5.**  A certificate shows that the formula has no derivation in St. -/
theorem refutesNoDerivation : RefutesNoDerivation := by
  intro φ cs h hD
  exact (refutableIff φ).1 (refutesSound φ cs h) ((stComplete φ).1 hD)

end PLLND.PST.Run

#axioms_within PLLND.PST.Run.refutableIff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Run.refutesComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Run.refutesNoDerivation [propext, Classical.choice, Quot.sound]
