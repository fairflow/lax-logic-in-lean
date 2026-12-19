import LaxLogic.PLL.PST.Results.Basic
import LaxLogic.PLL.PST.Results.FiniteModel
import LaxLogic.PLL.PST.Results.Exclusion
import LaxLogic.PLL.PST.Results.Fragment
import LaxLogic.PLL.PST.Results.Wait
import LaxLogic.PLL.PST.Results.IndepInterp
import LaxLogic.PLL.PST.Results.IndepModels
import LaxLogic.PLL.PST.Results.IndepDelay
import LaxLogic.PLL.PST.Results.Standard
import LaxLogic.PLL.PST.Results.Examples

/-!
# PST: the results of the campaign, each stated in full

2026-12-18.  The goals of `LaxLogic/PLL/PST/Statements.lean` are named
propositions; their proofs are in `Results/`, one file for each task.  Here
each result that is PROVED is stated again with its statement written out,
so that it can be read, and printed by the paper `PSTPaper/`, without
unfolding a name; the `example` under it checks that the statement written
out is the named goal.  The file ends with the pins.

A goal that has no theorem here is OPEN: the campaign's record
(`campaign/statements.md`) says what was tried.

Small formulas whose validity the kernel decides are in `Results/Examples.lean`
(namespace `PLLND.PST.Examples`), imported here.

Notation of the comments: `⊢_St` is `StD`, PLL with the six schemas; `CirD`,
the calculus of `CircuitLogic.lean`, has a seventh, *wait*, and derives the
same (`sixSchemas`), so `⊢_St` is written for it too.  `⊨ φ` is
`UnboundedValid φ`, `⊨_lit φ` is `ValidFor lit φ`.
-/

open PLLFormula

namespace PLLND.PST
open PLLND.Circuits

/-! ## 1. The calculus -/

/-- The axioms of the calculus are the instances of the seven schemas. -/
theorem instOfIff (χ : PLLFormula) : CAx χ ↔ ∃ s, InstOf s χ := Basic.instOfIff χ

example : InstOfIff := instOfIff

/-- The family of rules derives what the calculus derives: natural deduction
for PLL, with a rule that asserts an instance of a schema. -/
theorem cirNDIff (Γ : List PLLFormula) (φ : PLLFormula) :
    Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ := Basic.cirNDIff Γ φ

example : CirNDIff := cirNDIff

/-- **The schema *wait* is derivable**: each of its instances has a derivation
in PLL from instances of *bounded*. -/
theorem waitDerivable (A C D : PLLFormula) (hA : OrFree A) (hC : OrFree C) (hD : OrFree D) :
    ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, InstOf .bounded χ) ∧
      Nonempty (LaxND Δ (.ifThen (.somehow A) (byCases' A (std C) D))) :=
  Wait.waitDerivable _ (.wait hA hC hD)

example : WaitDerivable := fun _ h => by
  cases h with
  | wait hA hC hD => exact waitDerivable _ _ _ hA hC hD

/-- **Six schemas suffice**: the calculus without *wait* derives what the
calculus with it derives, from any hypotheses. -/
theorem sixSchemas (Γ : Set PLLFormula) (φ : PLLFormula) : StD Γ φ ↔ CirD Γ φ :=
  Wait.sixSchemas Γ φ

example : SixSchemas := sixSchemas

/-- **Soundness and completeness** of the calculus on six schemas. -/
theorem stComplete (φ : PLLFormula) : StD ∅ φ ↔ UnboundedValid φ := Wait.stComplete φ

example : StComplete := stComplete

/-- The schema *bounded* is valid for every `C`: that `C` is `∨`-free is not
needed for soundness. -/
theorem boundedSound (α C : PLLFormula) (hα : Flat α) :
    UnboundedValid (.ifThen (.ifThen (std C) α) α) := by
  intro S lit
  obtain ⟨d, hd⟩ := (circuitValid_iff (lit := lit) univ_invariant _).1
    fun (w₀ : (UM lit).W) => show (UM lit).force w₀ (.ifThen (.ifThen (std C) α) α) from
      fun w _ h => flat_of_orbits α hα w fun V x hV hx => h _ ⟨hV, hx⟩ (orb_std V x C)
  exact ⟨d, fun V => hd V trivial⟩

/-- `⊢_St ◯φ ↠ ¬¬φ`: what holds within a bound holds eventually. -/
theorem somehowNotNot (φ : PLLFormula) :
    CirD ∅ (.ifThen (.somehow φ) (notPLL (notPLL φ))) := Basic.somehowNotNot φ

example : SomehowNotNot := somehowNotNot

/-- Mendler's Proposition 4.2: with the classical principle `¬¬φ ↠ φ` the
modality is trivial, `¬¬φ ↠ φ ⊢_St ◯φ ↠ φ`. -/
theorem classicalCollapse (φ : PLLFormula) :
    CirD ({.ifThen (notPLL (notPLL φ)) φ} : Set PLLFormula) (.ifThen (.somehow φ) φ) :=
  Basic.classicalCollapse φ

example : ClassicalCollapse := classicalCollapse

/-- Mendler's Proposition 4.1(ii): if `◯φ` is valid, so is `φ`. -/
theorem somehowAdmissible (φ : PLLFormula) (h : UnboundedValid (.somehow φ)) :
    UnboundedValid φ := Basic.somehowAdmissible φ h

example : SomehowAdmissible := somehowAdmissible

/-- Mendler's second scheme is valid, for `γ` flat and any `φ`, `ψ`. -/
theorem mendlerLinSound (γ φ ψ : PLLFormula) (hγ : Flat γ) :
    UnboundedValid (.ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ) :=
  Basic.mendlerLinSound γ φ ψ hγ

example : MendlerLinSound := mendlerLinSound

/-! ## 2. One reading of the atoms: PST -/

/-- **PST is axiomatised.**  Under a reading `lit` of the atoms, the valid
formulas are those derivable from the hypotheses the reading contributes:
exclusion, `¬(p ∧ q)` for `p`, `q` on one signal with the two values, and
`p ↠ q` for `p`, `q` read alike. -/
theorem pstComplete (S : Type) (lit : Reading S) (φ : PLLFormula) :
    CirD (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ := Exclusion.pstComplete S lit φ

example : PSTComplete := pstComplete

/-- When no two atoms are read alike, as in Mendler's paper, exclusion alone
is added. -/
theorem pstCompleteInjective (S : Type) (lit : Reading S) (hlit : Function.Injective lit)
    (φ : PLLFormula) : CirD (Excl lit) φ ↔ ValidFor lit φ :=
  Exclusion.pstCompleteInjective S lit hlit φ

example : PSTCompleteInjective := pstCompleteInjective

/-- Validity under a reading is validity in every circuit under that reading:
the circuit of all executions decides. -/
theorem validForIffCircuits (S : Type) (lit : Reading S) (φ : PLLFormula) :
    ValidFor lit φ ↔ ∀ C : Set (Exec S), CircuitValid lit C φ := by
  constructor
  · exact fun h C w => (circuit_force_iff φ w).2 (h.elim fun d hd => ⟨d, fun V _ => hd _⟩)
  · intro h
    obtain ⟨d, hd⟩ := (circuitValid_iff univ_invariant φ).1 (h Set.univ)
    exact ⟨d, fun V => hd V trivial⟩

/-- **Validity under a reading reduces to validity**: only what the reading
says of the atoms of the formula matters, and that is a finite conjunction.
`Exclusion.hyps lit l` lists, for the atoms `p`, `q` of the list `l`, the
formula `¬(p ∧ q)` where `p`, `q` are on one signal with the two values, and
`p ↠ q` where they are read alike; `Exclusion.bigAnd` is the conjunction of a
list. -/
theorem validForIff (S : Type) [DecidableEq S] (lit : Reading S) (φ : PLLFormula) :
    ValidFor lit φ ↔
      UnboundedValid (.ifThen (Exclusion.bigAnd (Exclusion.hyps lit (atoms φ))) φ) :=
  Exclusion.validFor_iff lit φ

/-- The same as derivability: a formula is valid under a reading iff it is
derivable from the hypotheses of the reading on its own atoms. -/
theorem pstLocal (S : Type) [DecidableEq S] (lit : Reading S) (φ : PLLFormula) :
    ValidFor lit φ ↔ CirD ∅ (.ifThen (Exclusion.bigAnd (Exclusion.hyps lit (atoms φ))) φ) :=
  (Exclusion.validFor_iff lit φ).trans (cirD_iff _).symm

/-- Mendler's Proposition 4.1(i), for one reading: a bound of `φ ∨ ψ` is a
bound of `φ` or a bound of `ψ`. -/
theorem validForOr {S : Type} (lit : Reading S) (φ ψ : PLLFormula)
    (h : ValidFor lit (.or φ ψ)) : ValidFor lit φ ∨ ValidFor lit ψ := by
  obtain ⟨d, hd⟩ := h
  match d, hd with
  | .inl c, hd => exact .inl ⟨c, fun V => hd V⟩
  | .inr c, hd => exact .inr ⟨c, fun V => hd V⟩

/-- Mendler's Proposition 4.1(ii), for one reading: every execution is a
shift of another, so a bound of `φ` that serves after a delay serves at once. -/
theorem validForSomehow {S : Type} (lit : Reading S) (φ : PLLFormula)
    (h : ValidFor lit (.somehow φ)) : ValidFor lit φ := by
  obtain ⟨⟨t, c⟩, hd⟩ := h
  refine ⟨c, fun V => ?_⟩
  have h₁ : LSolves lit φ c (shift (fun a x => V a (x - t)) t) := hd fun a x => V a (x - t)
  have e : shift (fun a x => V a (x - t)) t = V := by
    funext a x
    show V a (x + t - t) = V a x
    rw [Nat.add_sub_cancel]
  rwa [e] at h₁

/-! ## 3. Finite models -/

/-- A formula on the atoms `𝒱` is valid iff it is forced at every world of
the one finite constraint model `canonModel 𝒱`. -/
theorem canonicalModel (𝒱 : Finset String) (φ : PLLFormula) (hφ : Over 𝒱 φ) :
    UnboundedValid φ ↔ ∀ w : (canonModel 𝒱).W, (canonModel 𝒱).force w φ :=
  FiniteModel.canonicalModel 𝒱 φ hφ

example : CanonicalModel := canonicalModel

/-- **The finite model property.**  A formula that is not valid fails at a
world of a finite constraint model in which every valid formula is forced
everywhere. -/
theorem finiteModelProperty (φ : PLLFormula) (hφ : ¬ UnboundedValid φ) :
    ∃ M : ConstraintModel, Finite M.W ∧
      (∀ ψ : PLLFormula, UnboundedValid ψ → ∀ w : M.W, M.force w ψ) ∧
      ∃ w : M.W, ¬ M.force w φ := FiniteModel.finiteModelProperty φ hφ

example : FiniteModelProperty := finiteModelProperty

/-! ## 4. The `◯`-free fragment -/

/-- **Conservativity.**  On `◯`-free hypotheses and conclusions the calculus
derives what intuitionistic propositional logic derives from the `◯`-free
instances of *split* and *linear*. -/
theorem conservative (Γ : Set PLLFormula) (φ : PLLFormula) (hΓ : ∀ χ ∈ Γ, isIPL χ)
    (hφ : isIPL φ) : CirD Γ φ ↔ IpcD IAx Γ φ := Fragment.conservative_iff hΓ hφ

/-- **The `◯`-free valid formulas are axiomatised** over intuitionistic
propositional logic by the `◯`-free instances of *split* and *linear*. -/
theorem fragmentComplete (φ : PLLFormula) (hφ : isIPL φ) :
    IpcD IAx ∅ φ ↔ UnboundedValid φ := Fragment.fragmentComplete φ hφ

example : FragmentComplete := fragmentComplete

/-- The same under a reading, with the hypotheses the reading contributes. -/
theorem fragmentCompleteFor (S : Type) (lit : Reading S) (φ : PLLFormula) (hφ : isIPL φ) :
    IpcD IAx (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ :=
  Fragment.fragmentCompleteFor pstComplete S lit φ hφ

example : FragmentCompleteFor := fragmentCompleteFor

/-- **Mendler's conjecture** (Logic J. IGPL 8(6), 2000, §4.3): the `◯`-free
fragment of PST is axiomatised over intuitionistic propositional logic by his
two schemes and exclusion. -/
theorem mendlerConjecture (S : Type) (lit : Reading S) (hlit : Function.Injective lit)
    (φ : PLLFormula) (hφ : isIPL φ) : IpcD MAx (Excl lit) φ ↔ ValidFor lit φ :=
  Fragment.mendlerConjecture_of_complete pstCompleteInjective S lit hlit φ hφ

example : MendlerConjecture := mendlerConjecture

/-- Mendler's two schemes and the `◯`-free instances of *split* and *linear*
derive the same, from any hypotheses. -/
theorem mendlerSchemes (Γ : Set PLLFormula) (φ : PLLFormula) :
    IpcD MAx Γ φ ↔ IpcD IAx Γ φ := Fragment.max_iff_iax

/-- Mendler's second scheme, for flat `γ` and `◯`-free `φ`, `ψ`, is derivable
in intuitionistic propositional logic from instances of *linear*. -/
theorem mendlerLinDerivable (γ φ ψ : PLLFormula) (hγ : Flat γ) (hφ : isIPL φ) (hψ : isIPL ψ)
    (Γ : Set PLLFormula) :
    IpcD IAx Γ (.ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ) :=
  Fragment.lin_iax hγ hφ hψ Γ

/-! ## 5. The standard part: Medvedev's logic -/

/-- The `◯`-free instances are enough: a `◯`-free formula is in Medvedev's
logic of finite problems iff all its instances by `◯`-free formulas are
valid. -/
theorem instancesIffFiniteProblem (φ : PLLFormula) (hφ : isIPL φ) :
    (∀ σ : String → PLLFormula, (∀ a, isIPL (σ a)) → UnboundedValid (subst σ φ)) ↔
      FiniteProblemValid φ := Standard.instances_iff_finiteProblem hφ

/-- **Mendler's Theorem 4.10** (Logic J. IGPL 8(6), 2000), `S(PST-I) = MV`:
under a reading that takes infinitely many atoms to pairwise different
signals, the `◯`-free formulas all of whose `◯`-free instances are valid are
those of Medvedev's logic of finite problems. -/
theorem mendlerStandard (S : Type) (lit : Reading S) (ρ : String → String)
    (hρ : Function.Injective fun q => (lit (ρ q)).1) (φ : PLLFormula) (hφ : isIPL φ) :
    (∀ σ : String → PLLFormula, (∀ a, isIPL (σ a)) → ValidFor lit (subst σ φ)) ↔
      FiniteProblemValid φ := Standard.standardFor_iff_finiteProblem hρ hφ

example : MendlerStandard := fun S lit ⟨ρ, hρ, _⟩ φ hφ => mendlerStandard S lit ρ hρ φ hφ

/-! ## 6. Independence

For each schema an instance that is not derivable in PLL from the instances
of the other schemas, *wait* among them.  -/

/-- The lemma of `IndepInterp.independent_of_interp`, for a given instance:
if `m` has the rules of `◯` and keeps formulas `∨`-free, the image under
`interp m` of every instance of the schemas other than `s` is derivable, and
the image of `χ₀` is not valid, then `χ₀` is not derivable without `s`. -/
theorem notDerivableOfInterp {s : Schema} {m : PLLFormula → PLLFormula}
    (hm : IndepInterp.LaxLike m) (hor : ∀ X, OrFree X → OrFree (m X))
    (hax : ∀ {s' : Schema} {χ : PLLFormula}, InstOf s' χ → s' ≠ s → s' ≠ .split →
      s' ≠ .linear → CirD ∅ (IndepInterp.interp m χ))
    {χ₀ : PLLFormula} (hnot : ¬ UnboundedValid (IndepInterp.interp m χ₀)) :
    ¬ DerivableWithout s χ₀ := by
  rintro ⟨Δ, hΔ, ⟨p⟩⟩
  refine hnot (cirD_sound (CirD.nd (hm.map p) fun χ' hχ' => ?_))
  obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
  obtain ⟨s', hs', hi⟩ := hΔ χ hχ
  exact IndepInterp.image_derivable hor hax hi hs'

/-- *noFail*: `¬◯⊥` is not derivable from the other schemas.  (Read `◯φ` as
`⊥ ↠ ⊥`.) -/
theorem noFailIndependent : ¬ DerivableWithout .noFail (notPLL (.somehow .falsePLL)) :=
  notDerivableOfInterp (m := IndepInterp.asTrue) IndepInterp.laxLike_asTrue
    (fun _ _ => ⟨trivial, trivial⟩) IndepInterp.asTrue_image IndepInterp.not_valid_not_true

example : Independent .noFail := ⟨_, .noFail, noFailIndependent⟩

/-- *orDist*: for two atoms `p`, `q`, the instance `◯(p ∨ q) ↠ ◯p ∨ ◯q` is not
derivable from the other schemas.  (Read `◯φ` as `¬¬φ`.) -/
theorem orDistIndependent (p q : String) (hpq : p ≠ q) :
    ¬ DerivableWithout .orDist
      (.ifThen (.somehow (.or (.prop p) (.prop q)))
        (.or (.somehow (.prop p)) (.somehow (.prop q)))) :=
  notDerivableOfInterp (m := IndepInterp.asNotNot) IndepInterp.laxLike_asNotNot
    (fun _ h => ⟨⟨h, trivial⟩, trivial⟩) IndepInterp.asNotNot_image
    (IndepInterp.not_valid_notNot_or hpq)

example : Independent .orDist :=
  ⟨_, .orDist (.prop "p") (.prop "q"), orDistIndependent "p" "q" (by decide)⟩

/-- *bounded*: for an atom `p`, the instance with `C := p` and
`α := ¬¬p ↠ p` is not derivable from the other schemas.  (Erase `◯`.) -/
theorem boundedIndependent (p : String) :
    ¬ DerivableWithout .bounded
      (.ifThen (.ifThen (std (.prop p)) (.ifThen (notPLL (notPLL (.prop p))) (.prop p)))
        (.ifThen (notPLL (notPLL (.prop p))) (.prop p))) :=
  notDerivableOfInterp (m := IndepInterp.asSelf) IndepInterp.laxLike_asSelf (fun _ h => h)
    IndepInterp.asSelf_image (IndepInterp.not_valid_bounded_image p)

example : Independent .bounded :=
  ⟨_, .bounded (α := .ifThen (notPLL (notPLL (.prop "p"))) (.prop "p")) (C := .prop "p")
      ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ trivial,
    boundedIndependent "p"⟩

/-- *split*: the instance with `A := std s`, `φ := s`, `ψ := std t` is not
derivable from the other schemas.  (It is false at the waiting world `∅` of
the frame with the states `∅ ⊂ {s} ⊂ {s, t}`, waiting in `∅` and in `{s}`.) -/
theorem splitIndependent :
    ¬ DerivableWithout .split
      (.ifThen (.ifThen (std (.prop "s")) (.or (.prop "s") (std (.prop "t"))))
        (.or (.ifThen (std (.prop "s")) (.prop "s"))
          (.ifThen (std (.prop "s")) (std (.prop "t"))))) := fun h =>
  IndepModels.not_tr_χsplit
    ((IndepModels.trueIn_of_derivableWithout_split h IndepModels.isFrame_s).2 ∅ (by decide))

example : Independent .split :=
  ⟨_, .split (A := std (.prop "s")) (.prop "s") (std (.prop "t"))
      (IndepModels.orFree_std (C := .prop "s") trivial), splitIndependent⟩

/-- *linear*: the instance `[p ↠ q | q ↠ p] s` is not derivable from the other
schemas.  (It fails in a constraint model on the five nonempty up-sets of the
order with a least point, a greatest point and two incomparable points
between them.) -/
theorem linearIndependent :
    ¬ DerivableWithout .linear
      (byCases' (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p"))
        (.prop "s")) := fun h =>
  IndepModels.not_force_χlin (IndepModels.force_of_derivableWithout_linear h .r)

example : Independent .linear :=
  ⟨_, .linear (α := .prop "p") (β := .prop "q") (D := .prop "s")
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial, linearIndependent⟩

/-- *delay* is independent: the instance `[◯p ↠ ◯q | (◯p ↠ ◯q) ↠ ◯p] ◯r` is
not derivable from the other schemas.  The model has seven points; its worlds
are the twelve nonempty up-sets of them (`Results/IndepDelay.lean`). -/
theorem delayIndependent :
    ¬ DerivableWithout .delay
      (byCases' (.ifThen (.somehow (.prop "p")) (.somehow (.prop "q")))
        (.ifThen (.ifThen (.somehow (.prop "p")) (.somehow (.prop "q")))
          (.somehow (.prop "p")))
        (.somehow (.prop "r"))) := fun h =>
  IndepDelay.not_force_χdelay
    (IndepDelay.force_of_derivableWithout_delay h (IndepDelay.Team.above .w0))

example : Independent .delay :=
  ⟨_, .delay (α := .prop "p") (β := .prop "q") (D := .somehow (.prop "r"))
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial, delayIndependent⟩

/-- *wait* is not independent: each of its instances is derivable from the
other schemas. -/
theorem waitNotIndependent : ¬ Independent .wait := Wait.not_independent_wait

/-- A schema is independent of the other six iff it is not *wait*. -/
theorem independenceClassified (s : Schema) : Independent s ↔ s ≠ .wait := by
  constructor
  · rintro h rfl
    exact waitNotIndependent h
  · intro hs
    cases s with
    | noFail => exact IndepInterp.independent_noFail
    | orDist => exact IndepInterp.independent_orDist
    | split => exact IndepModels.independent_split
    | linear => exact IndepModels.independent_linear
    | delay => exact IndepDelay.independent_delay
    | wait => exact absurd rfl hs
    | bounded => exact IndepInterp.independent_bounded

example : IndependenceClassified := independenceClassified

end PLLND.PST

#axioms_within PLLND.PST.instOfIff []
#axioms_within PLLND.PST.cirNDIff [propext]
#axioms_within PLLND.PST.somehowNotNot [propext]
#axioms_within PLLND.PST.classicalCollapse [propext]
#axioms_within PLLND.PST.somehowAdmissible [propext, Quot.sound]
#axioms_within PLLND.PST.mendlerLinSound [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.pstComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.pstCompleteInjective [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.canonicalModel [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.finiteModelProperty [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.validForIffCircuits [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.validForIff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.pstLocal [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.validForOr []
#axioms_within PLLND.PST.validForSomehow [propext, Quot.sound]
#axioms_within PLLND.PST.conservative [propext, Quot.sound]
#axioms_within PLLND.PST.fragmentComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.fragmentCompleteFor [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.mendlerConjecture [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.mendlerSchemes [propext, Quot.sound]
#axioms_within PLLND.PST.mendlerLinDerivable [propext, Quot.sound]
#axioms_within PLLND.PST.waitDerivable [propext]
#axioms_within PLLND.PST.sixSchemas [propext]
#axioms_within PLLND.PST.stComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.boundedSound [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.instancesIffFiniteProblem [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.mendlerStandard [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.noFailIndependent [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.orDistIndependent [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.boundedIndependent [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.splitIndependent [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.linearIndependent [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.delayIndependent [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.waitNotIndependent [propext]
#axioms_within PLLND.PST.independenceClassified [propext, Classical.choice, Quot.sound]
