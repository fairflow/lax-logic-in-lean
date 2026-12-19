import LaxLogic.PLL.PST.StatementsSix
import LaxLogic.PLL.PST.CutFree.Statements
import ProofTools.Audit.FileBound

/-!
# A cut-free calculus for St: the statements

2026-12-19.  Stage 5, task 2 of the campaign `LaxLogic/PLL/PST/campaign/`
(brief `brief-5-2.md`).  St is PLL with the instances of the six schemas
*noFail*, *orDist*, *split*, *linear*, *delay*, *bounded* (`StD`,
`StatementsSix.lean`).  This file fixes a sequent calculus for all of St,
extending the calculus `G` of the `◯`-free fragment (`CutFree/`), and states
the goals D1 to D5 as named propositions.  Nothing here is proved.  The
design and its history are in `campaign/cutfreeo-notes.md`.

Notation of the comments: `↠` implication, `¬A` is `A ↠ ⊥`, `std C` is
`¬¬C ↠ ◯C`; `OrFree`: no `∨`; `Flat`: no `∨` and no `◯`.

## The calculus

Sequents `Γ ⇒ C`, `Γ` a list.  The rules carry two fixed lists, the
comparison set `K` (flat formulas, for *Lin* and *Delay*) and the bound set
`K'` (for *Bounded*); the calculus of the goals takes `K := compSet Γ C` and
`K' := boundSet Γ C`, computed from the end sequent.  Left rules keep their
principal formula.

    ax       p ∈ Γ                                    ⟹  Γ ⇒ p      (p an atom)
    ⊥L       ⊥ ∈ Γ                                    ⟹  Γ ⇒ C
    ∧L       A ∧ B ∈ Γ,   A, B, Γ ⇒ C                 ⟹  Γ ⇒ C
    ∧R       Γ ⇒ A,   Γ ⇒ B                           ⟹  Γ ⇒ A ∧ B
    ∨L       A ∨ B ∈ Γ,   A, Γ ⇒ C,   B, Γ ⇒ C        ⟹  Γ ⇒ C
    ∨R       Γ ⇒ A  (or Γ ⇒ B)                        ⟹  Γ ⇒ A ∨ B
    ↠R       A, Γ ⇒ B                                 ⟹  Γ ⇒ A ↠ B
    ↠L       A ↠ B ∈ Γ,   Γ ⇒ A,   B, Γ ⇒ C           ⟹  Γ ⇒ C
    ◯R       Γ ⇒ A                                    ⟹  Γ ⇒ ◯A
    ◯L       ◯A ∈ Γ,   A, Γ ⇒ ◯B                      ⟹  Γ ⇒ ◯B
    ◯∨R      D has a ∨,  α ∈ dnf D,  Γ ⇒ ◯α           ⟹  Γ ⇒ ◯D
    Split    γ ∈ Γ, γ has a ∨,
             α, Γ ⇒ C  for every α ∈ dnf γ            ⟹  Γ ⇒ C
    Lin      α, β ∈ K flat,  C OrFree,
             α ↠ β, Γ ⇒ C,   β ↠ α, Γ ⇒ C            ⟹  Γ ⇒ C
    Delay    α, β ∈ K flat,  C OrFree,
             ◯α ↠ ◯β, Γ ⇒ C,
             (◯α ↠ ◯β) ↠ ◯α, Γ ⇒ C                    ⟹  Γ ⇒ C
    Bounded  C' ∈ K' OrFree,  α flat,
             std C', Γ ⇒ α                            ⟹  Γ ⇒ α
    NoFail   Γ ⇒ ◯⊥                                   ⟹  Γ ⇒ C

The first eleven rules are G3iLL (`SCh`, `LaxLogic/PLL/Sequent/Sequent.lean`)
and the rule `◯∨R`; *Split*, *Lin*, *Delay*, *Bounded*, *NoFail* are the
schemas *split* with *orDist* (through the normal form), *linear*, *delay*,
*bounded*, *noFail*, as rules.  `dnf` is the normal form of `CutFree/`, which
moves `∨` out of `◯` (`dnf (◯(φ ∨ ψ)) = [◯φ, ◯ψ]` for `∨`-free `φ`, `ψ`);
*Split* now applies to every formula with a `∨`, with or without `◯`.
*NoFail* is `↠L` on `¬◯⊥` with its trivial right premise.  `◯∨R` is `∨R`
under `◯`: the goal `◯D` is equivalent in St to the disjunction of the `◯α`
for `α ∈ dnf D`.  There is no cut rule, and no rule for *wait*, which is
derivable from *bounded*.

## The sets

* `compSet Γ C`: the subformulas of `nn φ` (`◯` written as `¬¬`,
  `CircuitFrames.lean`) for every `∨`-free `φ` in `cl₀ Γ C` (the subformulas
  of the end sequent and of the normal forms of its subformulas with `∨`,
  `CutFree/Statements.lean`), and `¬p`, `p`, `⊥` for every atom `p` of
  `cl₀ Γ C`.  Its members are flat.
* `boundSet Γ C`: the bodies `C'` of the `∨`-free `◯C'` in `cl₀ Γ C`, and
  the members of `compSet Γ C`.
* `clO Γ C`, the closure: `cl₀ Γ C`, `◯⊥`, `⊥`, `compSet Γ C`, the formulas
  that *Lin* and *Delay* introduce for pairs of `compSet Γ C`, and `std C'`
  with its subformulas for `C' ∈ boundSet Γ C`.

## The goals

    D1  sound      H Γ C → StD {x | x ∈ Γ} C
    D2  complete   StD {x | x ∈ Γ} C → H Γ C
    D3  cut        H Γ A → H (A :: Γ) C → H Γ C
    D4  analytic   every formula of every sequent of a derivation of
                   `Γ ⇒ C` (with `compSet Γ C`, `boundSet Γ C`) is in `clO Γ C`
    D5  decision   a Boolean function deciding `H`
                   (its pin, not this statement, says choice-free)
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits
open PLLND.PST.CutFree (dnf sub subs cl₀ orFreeB flatB)

/-! ## 1. The calculus -/

/-- **The calculus**, with comparison set `K` and bound set `K'`.  Left rules
keep their principal formula. -/
inductive Der (K K' : List PLLFormula) : List PLLFormula → PLLFormula → Type
  | ax {Γ : List PLLFormula} {a : String} (h : PLLFormula.prop a ∈ Γ) : Der K K' Γ (.prop a)
  | botL {Γ : List PLLFormula} {C : PLLFormula} (h : PLLFormula.falsePLL ∈ Γ) : Der K K' Γ C
  | andL {Γ : List PLLFormula} {A B C : PLLFormula} (h : PLLFormula.and A B ∈ Γ)
      (d : Der K K' (A :: B :: Γ) C) : Der K K' Γ C
  | andR {Γ : List PLLFormula} {A B : PLLFormula}
      (d₁ : Der K K' Γ A) (d₂ : Der K K' Γ B) : Der K K' Γ (.and A B)
  | orL {Γ : List PLLFormula} {A B C : PLLFormula} (h : PLLFormula.or A B ∈ Γ)
      (d₁ : Der K K' (A :: Γ) C) (d₂ : Der K K' (B :: Γ) C) : Der K K' Γ C
  | orR₁ {Γ : List PLLFormula} {A B : PLLFormula} (d : Der K K' Γ A) : Der K K' Γ (.or A B)
  | orR₂ {Γ : List PLLFormula} {A B : PLLFormula} (d : Der K K' Γ B) : Der K K' Γ (.or A B)
  | impR {Γ : List PLLFormula} {A B : PLLFormula}
      (d : Der K K' (A :: Γ) B) : Der K K' Γ (.ifThen A B)
  | impL {Γ : List PLLFormula} {A B C : PLLFormula} (h : PLLFormula.ifThen A B ∈ Γ)
      (d₁ : Der K K' Γ A) (d₂ : Der K K' (B :: Γ) C) : Der K K' Γ C
  | laxR {Γ : List PLLFormula} {A : PLLFormula} (d : Der K K' Γ A) : Der K K' Γ (.somehow A)
  | laxL {Γ : List PLLFormula} {A B : PLLFormula} (h : PLLFormula.somehow A ∈ Γ)
      (d : Der K K' (A :: Γ) (.somehow B)) : Der K K' Γ (.somehow B)
  | laxDnf {Γ : List PLLFormula} {D α : PLLFormula} (hD : ¬ OrFree D) (hα : α ∈ dnf D)
      (d : Der K K' Γ (.somehow α)) : Der K K' Γ (.somehow D)
  | split {Γ : List PLLFormula} {γ C : PLLFormula} (h : γ ∈ Γ) (hγ : ¬ OrFree γ)
      (d : ∀ α, α ∈ dnf γ → Der K K' (α :: Γ) C) : Der K K' Γ C
  | lin {Γ : List PLLFormula} {α β C : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K)
      (hα' : Flat α) (hβ' : Flat β) (hC : OrFree C)
      (d₁ : Der K K' (.ifThen α β :: Γ) C) (d₂ : Der K K' (.ifThen β α :: Γ) C) : Der K K' Γ C
  | delay {Γ : List PLLFormula} {α β C : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K)
      (hα' : Flat α) (hβ' : Flat β) (hC : OrFree C)
      (d₁ : Der K K' (.ifThen (.somehow α) (.somehow β) :: Γ) C)
      (d₂ : Der K K' (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α) :: Γ) C) :
      Der K K' Γ C
  | bounded {Γ : List PLLFormula} {C' α : PLLFormula} (hC : C' ∈ K') (hC' : OrFree C')
      (hα : Flat α) (d : Der K K' (std C' :: Γ) α) : Der K K' Γ α
  | noFail {Γ : List PLLFormula} {C : PLLFormula}
      (d : Der K K' Γ (.somehow .falsePLL)) : Der K K' Γ C

/-- Every formula of every sequent of a derivation satisfies `P`. -/
def Der.Within {K K' : List PLLFormula} (P : PLLFormula → Prop) :
    {Γ : List PLLFormula} → {C : PLLFormula} → Der K K' Γ C → Prop
  | Γ, .prop a, .ax _ => (∀ x ∈ Γ, P x) ∧ P (.prop a)
  | Γ, C, .botL _ => (∀ x ∈ Γ, P x) ∧ P C
  | Γ, C, .andL _ d => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d.Within P
  | Γ, .and A B, .andR d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P (.and A B)) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, C, .orL _ d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, .or A B, .orR₁ d => ((∀ x ∈ Γ, P x) ∧ P (.or A B)) ∧ d.Within P
  | Γ, .or A B, .orR₂ d => ((∀ x ∈ Γ, P x) ∧ P (.or A B)) ∧ d.Within P
  | Γ, .ifThen A B, .impR d => ((∀ x ∈ Γ, P x) ∧ P (.ifThen A B)) ∧ d.Within P
  | Γ, C, .impL _ d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, .somehow A, .laxR d => ((∀ x ∈ Γ, P x) ∧ P (.somehow A)) ∧ d.Within P
  | Γ, .somehow B, .laxL _ d => ((∀ x ∈ Γ, P x) ∧ P (.somehow B)) ∧ d.Within P
  | Γ, .somehow D, .laxDnf _ _ d => ((∀ x ∈ Γ, P x) ∧ P (.somehow D)) ∧ d.Within P
  | Γ, C, .split _ _ d => ((∀ x ∈ Γ, P x) ∧ P C) ∧ ∀ α h, (d α h).Within P
  | Γ, C, .lin _ _ _ _ _ d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, C, .delay _ _ _ _ _ d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, C, .bounded _ _ _ d => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d.Within P
  | Γ, C, .noFail d => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d.Within P

/-! ## 2. The sets, and the calculus of the goals -/

/-- Atoms. -/
def isAtom : PLLFormula → Bool
  | .prop _ => true
  | _ => false

/-- The comparison set of the end sequent: the subformulas of `nn φ` for the
`∨`-free `φ` in `cl₀ Γ C`, and of `¬p` for the atoms `p` of `cl₀ Γ C`. -/
def compSet (Γ : List PLLFormula) (C : PLLFormula) : List PLLFormula :=
  ((cl₀ Γ C).filter orFreeB ++ ((cl₀ Γ C).filter isAtom).map notPLL).flatMap fun φ => sub (nn φ)

/-- The body of a `◯`-formula. -/
def body : PLLFormula → Option PLLFormula
  | .somehow C => some C
  | _ => none

/-- The bound set of the end sequent: the bodies of the `∨`-free `◯`-formulas
of `cl₀ Γ C`, and the comparison set. -/
def boundSet (Γ : List PLLFormula) (C : PLLFormula) : List PLLFormula :=
  ((cl₀ Γ C).filter orFreeB).filterMap body ++ compSet Γ C

/-- **The closure** `clO Γ C`. -/
def clO (Γ : List PLLFormula) (C : PLLFormula) : List PLLFormula :=
  cl₀ Γ C ++ [.somehow .falsePLL, .falsePLL] ++ compSet Γ C ++
    ((compSet Γ C).flatMap fun α => (compSet Γ C).flatMap fun β =>
      [.ifThen α β, .somehow α, .ifThen (.somehow α) (.somehow β),
        .ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)]) ++
    ((boundSet Γ C).flatMap fun c => [std c, notPLL (notPLL c), notPLL c, .somehow c])

/-- **The calculus of the goals**: derivable with the comparison set and the
bound set of the end sequent. -/
def H (Γ : List PLLFormula) (C : PLLFormula) : Prop :=
  Nonempty (Der (compSet Γ C) (boundSet Γ C) Γ C)

/-! ## 3. The goals -/

/-- **D1, soundness.** -/
def D1 : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula), H Γ C → StD {x | x ∈ Γ} C

/-- **D2, completeness.** -/
def D2 : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula), StD {x | x ∈ Γ} C → H Γ C

/-- **D3, cut is admissible.** -/
def D3 : Prop := ∀ (Γ : List PLLFormula) (A C : PLLFormula), H Γ A → H (A :: Γ) C → H Γ C

/-- **D4, analyticity**: every formula of every derivation of `Γ ⇒ C` is in
`clO Γ C`. -/
def D4 : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula)
  (d : Der (compSet Γ C) (boundSet Γ C) Γ C), d.Within (· ∈ clO Γ C)

/-- **D5, a decision procedure** for `H`.  That it is choice-free is a claim
about the proof of this statement, checked by its pin `[propext, Quot.sound]`. -/
def D5 : Prop := ∃ dec : List PLLFormula → PLLFormula → Bool,
  ∀ (Γ : List PLLFormula) (C : PLLFormula), dec Γ C = true ↔ H Γ C

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Quot.sound]
