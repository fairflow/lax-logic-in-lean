import LaxLogic.PLL.Semantics.CircuitSchematicFrames

/-!
# PST: the campaign's statements

2026-12-18.  The goals of the campaign on the logic of all circuits (M.
Mendler's Propositional Stabilisation Theory, PST, without its exclusion
axiom), each as a named proposition, with the definitions they need.  This
file was committed before any proof of them; the proofs are in
`LaxLogic/PLL/PST/Results/`, each a theorem whose type is the name here.
The record of the campaign is `LaxLogic/PLL/PST/campaign/`; `statements.md`
there has the status of each.

Nothing here is proved, and a definition of this file is trusted as it
stands: it is among what the closing page lists to read.

Notation of the comments: `↠` implication, `◯` the modality, `¬A` is
`A ↠ ⊥`.  `OrFree`: no `∨`.  `Flat`: no `∨` and no `◯`.  `isIPL`: no `◯`.

    std C       :=  ¬¬C ↠ ◯C
    [X | Y] D   :=  (X ↠ D) ↠ ((Y ↠ D) ↠ D)          (`byCases' X Y D`)
-/

open PLLFormula

namespace PLLND.PST
open PLLND.Circuits

/-! ## 1. The schemas by name, and the family of rules -/

/-- The seven schemas, by name. -/
inductive Schema where
  | noFail | orDist | split | linear | delay | wait | bounded
  deriving DecidableEq, Repr, Inhabited

/-- The instances of one schema.

    noFail     ¬◯⊥
    orDist     ◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ
    split      (A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ)              A ∨-free
    linear     [α ↠ β | β ↠ α] D                             α, β flat; D ∨-free
    delay      [◯α ↠ ◯β | (◯α ↠ ◯β) ↠ ◯α] D                  α, β flat; D ∨-free
    wait       ◯A ↠ [A | std C] D                            A, C, D ∨-free
    bounded    (std C ↠ α) ↠ α                               α flat; C ∨-free
-/
inductive InstOf : Schema → PLLFormula → Prop
  | noFail : InstOf .noFail (notPLL (.somehow .falsePLL))
  | orDist (φ ψ : PLLFormula) :
      InstOf .orDist (.ifThen (.somehow (.or φ ψ)) (.or (.somehow φ) (.somehow ψ)))
  | split {A : PLLFormula} (φ ψ : PLLFormula) (hA : OrFree A) :
      InstOf .split (.ifThen (.ifThen A (.or φ ψ)) (.or (.ifThen A φ) (.ifThen A ψ)))
  | linear {α β D : PLLFormula} (hα : Flat α) (hβ : Flat β) (hD : OrFree D) :
      InstOf .linear (byCases' (.ifThen α β) (.ifThen β α) D)
  | delay {α β D : PLLFormula} (hα : Flat α) (hβ : Flat β) (hD : OrFree D) :
      InstOf .delay (byCases' (.ifThen (.somehow α) (.somehow β))
        (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)) D)
  | wait {A C D : PLLFormula} (hA : OrFree A) (hC : OrFree C) (hD : OrFree D) :
      InstOf .wait (.ifThen (.somehow A) (byCases' A (std C) D))
  | bounded {α C : PLLFormula} (hα : Flat α) (hC : OrFree C) :
      InstOf .bounded (.ifThen (.ifThen (std C) α) α)

/-- The instances of the schemas are the axioms `CAx` of `CircuitLogic.lean`. -/
def InstOfIff : Prop := ∀ χ : PLLFormula, CAx χ ↔ ∃ s, InstOf s χ

/-- **The family the explorer follows**: the twelve rules of natural deduction
for PLL (`LaxND`), and `ax`: an instance of a schema may be asserted. -/
inductive CirND : List PLLFormula → PLLFormula → Type
  | iden {Γ : List PLLFormula} {φ : PLLFormula} (h : φ ∈ Γ) : CirND Γ φ
  | falsoElim {Γ : List PLLFormula} (φ : PLLFormula)
      (p : CirND Γ .falsePLL) : CirND Γ φ
  | impIntro {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p : CirND (φ :: Γ) ψ) : CirND Γ (.ifThen φ ψ)
  | impElim {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p₁ : CirND Γ (.ifThen φ ψ)) (p₂ : CirND Γ φ) : CirND Γ ψ
  | andIntro {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p₁ : CirND Γ φ) (p₂ : CirND Γ ψ) : CirND Γ (.and φ ψ)
  | andElim1 {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p : CirND Γ (.and φ ψ)) : CirND Γ φ
  | andElim2 {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p : CirND Γ (.and φ ψ)) : CirND Γ ψ
  | orIntro1 {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p : CirND Γ φ) : CirND Γ (.or φ ψ)
  | orIntro2 {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p : CirND Γ ψ) : CirND Γ (.or φ ψ)
  | orElim {Γ : List PLLFormula} {φ ψ χ : PLLFormula}
      (p₀ : CirND Γ (.or φ ψ))
      (p₁ : CirND (φ :: Γ) χ) (p₂ : CirND (ψ :: Γ) χ) : CirND Γ χ
  | laxIntro {Γ : List PLLFormula} {φ : PLLFormula}
      (p : CirND Γ φ) : CirND Γ (.somehow φ)
  | laxElim {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p₁ : CirND Γ (.somehow φ)) (p₂ : CirND (φ :: Γ) (.somehow ψ)) :
      CirND Γ (.somehow ψ)
  | ax {Γ : List PLLFormula} {φ : PLLFormula} (s : Schema) (h : InstOf s φ) : CirND Γ φ

/-- The family derives what `CirD` derives. -/
def CirNDIff : Prop :=
  ∀ (Γ : List PLLFormula) (φ : PLLFormula), Nonempty (CirND Γ φ) ↔ CirD {χ | χ ∈ Γ} φ

/-! ## 2. One reading of the atoms: PST -/

/-- Valid under the reading `lit`: one solution serves every execution.
Mendler's `φ ∈ PST`, when the atoms are read as his `a = 1` and `a = 0`. -/
def ValidFor {S : Type} (lit : Reading S) (φ : PLLFormula) : Prop :=
  ∃ d : LSol φ, ∀ V : Exec S, LSolves lit φ d V

/-- Exclusion: `¬(p ∧ q)`, for atoms `p`, `q` that give one signal the two
values.  Mendler's `¬(a = 1 ∧ a = 0)`. -/
def Excl {S : Type} (lit : Reading S) : Set PLLFormula :=
  {χ | ∃ p q : String, (lit p).1 = (lit q).1 ∧ (lit p).2 ≠ (lit q).2 ∧
    χ = notPLL (.and (.prop p) (.prop q))}

/-- Two names for one statement: `p ↠ q`, for atoms `p`, `q` read alike. -/
def Same {S : Type} (lit : Reading S) : Set PLLFormula :=
  {χ | ∃ p q : String, lit p = lit q ∧ χ = .ifThen (.prop p) (.prop q)}

/-- **PST is axiomatised.**  Under any reading, the valid formulas are those
derivable in PLL from the seven schemas and what the reading says of its
atoms. -/
def PSTComplete : Prop :=
  ∀ (S : Type) (lit : Reading S) (φ : PLLFormula),
    CirD (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ

/-- The same when no two atoms are read alike, as in Mendler's paper:
exclusion alone is added. -/
def PSTCompleteInjective : Prop :=
  ∀ (S : Type) (lit : Reading S), Function.Injective lit →
    ∀ φ : PLLFormula, CirD (Excl lit) φ ↔ ValidFor lit φ

/-! ## 3. The `◯`-free fragment: Mendler's conjecture -/

/-- The two `◯`-free schemas, in the form the calculus has them.

    split      (A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ)        A flat; φ, ψ ◯-free
    linear     [α ↠ β | β ↠ α] D                       α, β, D flat
-/
inductive IAx : PLLFormula → Prop
  | split {A φ ψ : PLLFormula} (hA : Flat A) (hφ : isIPL φ) (hψ : isIPL ψ) :
      IAx (.ifThen (.ifThen A (.or φ ψ)) (.or (.ifThen A φ) (.ifThen A ψ)))
  | linear {α β D : PLLFormula} (hα : Flat α) (hβ : Flat β) (hD : Flat D) :
      IAx (byCases' (.ifThen α β) (.ifThen β α) D)

/-- Mendler's two schemes (Logic J. IGPL 8(6), 2000, §4.3), `γ` flat and
`φ`, `ψ` any `◯`-free formulas.

    kp     (γ ↠ φ ∨ ψ) ↠ (γ ↠ φ) ∨ (γ ↠ ψ)
    lin    (((φ ↠ ψ) ↠ γ) ∧ ((ψ ↠ φ) ↠ γ)) ↠ γ
-/
inductive MAx : PLLFormula → Prop
  | kp {γ φ ψ : PLLFormula} (hγ : Flat γ) (hφ : isIPL φ) (hψ : isIPL ψ) :
      MAx (.ifThen (.ifThen γ (.or φ ψ)) (.or (.ifThen γ φ) (.ifThen γ ψ)))
  | lin {γ φ ψ : PLLFormula} (hγ : Flat γ) (hφ : isIPL φ) (hψ : isIPL ψ) :
      MAx (.ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ)

/-- Derivable in intuitionistic propositional logic (`IPLND`) from `Γ` and
instances of the schemes `Ax`. -/
def IpcD (Ax : PLLFormula → Prop) (Γ : Set PLLFormula) (φ : PLLFormula) : Prop :=
  ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, χ ∈ Γ ∨ Ax χ) ∧ IPLND Δ φ

/-- The `◯`-free valid formulas are those derivable in IPC from `◯`-free
instances of *split* and *linear*. -/
def FragmentComplete : Prop :=
  ∀ φ : PLLFormula, isIPL φ → (IpcD IAx ∅ φ ↔ UnboundedValid φ)

/-- The same under a reading. -/
def FragmentCompleteFor : Prop :=
  ∀ (S : Type) (lit : Reading S) (φ : PLLFormula), isIPL φ →
    (IpcD IAx (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ)

/-- Mendler's second scheme is valid for all `φ` and `ψ`, with `◯` or
without, when `γ` is flat. -/
def MendlerLinSound : Prop :=
  ∀ γ φ ψ : PLLFormula, Flat γ →
    UnboundedValid (.ifThen (.and (.ifThen (.ifThen φ ψ) γ) (.ifThen (.ifThen ψ φ) γ)) γ)

/-- **Mendler's conjecture** (§4.3): the `◯`-free fragment of PST is
axiomatised over IPC by his two schemes and exclusion. -/
def MendlerConjecture : Prop :=
  ∀ (S : Type) (lit : Reading S), Function.Injective lit →
    ∀ φ : PLLFormula, isIPL φ → (IpcD MAx (Excl lit) φ ↔ ValidFor lit φ)

/-! ## 4. The finite model property -/

/-- An atom holds at a set of points if it holds at each. -/
def canonVal (𝒱 : Finset String) : String → Set (Set (PPt 𝒱)) :=
  fun a => {U | ∀ k ∈ U, Pt.T (.prop a) k.1}

/-- The model on the nonempty up-sets of the points of the frames on `𝒱`
(`upModel`, `CircuitSchematicFrames.lean`), with that valuation.  It is
finite. -/
def canonModel (𝒱 : Finset String) : ConstraintModel :=
  upModel 𝒱 (canonVal 𝒱) fun _ _ _ hED hD k hk => hD k (hED hk)

/-- A formula on the atoms `𝒱` is valid iff it is forced at every world of
the one finite model `canonModel 𝒱`. -/
def CanonicalModel : Prop :=
  ∀ (𝒱 : Finset String) (φ : PLLFormula), Over 𝒱 φ →
    (UnboundedValid φ ↔ ∀ w : (canonModel 𝒱).W, (canonModel 𝒱).force w φ)

/-- **The finite model property.**  A formula that is not valid fails at a
world of a finite constraint model in which every valid formula is forced
everywhere. -/
def FiniteModelProperty : Prop :=
  ∀ φ : PLLFormula, ¬ UnboundedValid φ →
    ∃ M : ConstraintModel, Finite M.W ∧
      (∀ ψ : PLLFormula, UnboundedValid ψ → ∀ w : M.W, M.force w ψ) ∧
      ∃ w : M.W, ¬ M.force w φ

/-! ## 5. Mendler's Propositions 4.1(ii) and 4.2 -/

/-- If `◯φ` is valid, so is `φ` (Proposition 4.1(ii)). -/
def SomehowAdmissible : Prop :=
  ∀ φ : PLLFormula, UnboundedValid (.somehow φ) → UnboundedValid φ

/-- `◯φ ↠ ¬¬φ` is a theorem. -/
def SomehowNotNot : Prop :=
  ∀ φ : PLLFormula, CirD ∅ (.ifThen (.somehow φ) (notPLL (notPLL φ)))

/-- From `¬¬φ ↠ φ`, `◯φ ↠ φ` (Proposition 4.2: with the classical principle,
`◯` is trivial). -/
def ClassicalCollapse : Prop :=
  ∀ φ : PLLFormula,
    CirD ({.ifThen (notPLL (notPLL φ)) φ} : Set PLLFormula) (.ifThen (.somehow φ) φ)

/-! ## 6. Independence -/

/-- Derivable in PLL from instances of the schemas other than `s`. -/
def DerivableWithout (s : Schema) (φ : PLLFormula) : Prop :=
  ∃ Δ : List PLLFormula, (∀ χ ∈ Δ, ∃ s', s' ≠ s ∧ InstOf s' χ) ∧ Nonempty (LaxND Δ φ)

/-- Some instance of `s` is not derivable from the other six schemas. -/
def Independent (s : Schema) : Prop := ∃ χ, InstOf s χ ∧ ¬ DerivableWithout s χ

end PLLND.PST
