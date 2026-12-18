import LaxLogic.PLL.PST.Results.Basic
import LaxLogic.PLL.PST.Results.FiniteModel
import LaxLogic.PLL.PST.Results.Exclusion
import LaxLogic.PLL.PST.Results.Fragment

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

Notation of the comments: `⊢_St` is `CirD` (PLL with the seven schemas), `⊨ φ`
is `UnboundedValid φ`, `⊨_lit φ` is `ValidFor lit φ`.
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

/-- The hypotheses a reading contributes on a list of atoms: `¬(p ∧ q)` for
`p`, `q` on one signal with the two values, `p ↠ q` for `p`, `q` read alike. -/
abbrev hyp {S : Type} [DecidableEq S] (lit : Reading S) (l : List String) : List PLLFormula :=
  Exclusion.hyps lit l

/-- The conjunction of a list. -/
abbrev conj (l : List PLLFormula) : PLLFormula := Exclusion.bigAnd l

/-- **Validity under a reading reduces to validity**: only what the reading
says of the atoms of the formula matters, and that is a finite conjunction. -/
theorem validForIff (S : Type) [DecidableEq S] (lit : Reading S) (φ : PLLFormula) :
    ValidFor lit φ ↔ UnboundedValid (.ifThen (conj (hyp lit (atoms φ))) φ) :=
  Exclusion.validFor_iff lit φ

/-- The same as derivability: a formula is valid under a reading iff it is
derivable from the hypotheses of the reading on its own atoms. -/
theorem pstLocal (S : Type) [DecidableEq S] (lit : Reading S) (φ : PLLFormula) :
    ValidFor lit φ ↔ CirD ∅ (.ifThen (conj (hyp lit (atoms φ))) φ) :=
  (Exclusion.validFor_iff lit φ).trans (cirD_iff _).symm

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
#axioms_within PLLND.PST.conservative [propext, Quot.sound]
#axioms_within PLLND.PST.fragmentComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.fragmentCompleteFor [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.mendlerConjecture [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.mendlerSchemes [propext, Quot.sound]
#axioms_within PLLND.PST.mendlerLinDerivable [propext, Quot.sound]
