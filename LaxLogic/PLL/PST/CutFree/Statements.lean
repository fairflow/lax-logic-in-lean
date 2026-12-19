import LaxLogic.PLL.PST.Statements
import ProofTools.Audit.FileBound

/-!
# A cut-free calculus for the `◯`-free fragment of St: the statements

2026-12-19.  Stage 5, task 1 of the campaign `LaxLogic/PLL/PST/campaign/`
(brief `brief-5-1.md`).  The `◯`-free fragment of St is `IpcD IAx`
(`PST/Statements.lean`): intuitionistic propositional logic with the
`◯`-free instances of *split* (antecedent flat) and *linear* (all three
formulas flat).  This file fixes a sequent calculus `G` for it and states
the goals C1 to C5 as named propositions.  Nothing here is proved; the
proofs are in `CutFree/Sound.lean`, `CutFree/Complete.lean`,
`CutFree/Results.lean`.  The design and its history are in
`campaign/cutfree-notes.md`.

Notation of the comments: `↠` implication, `¬A` is `A ↠ ⊥`, `Flat`: no `∨`
and no `◯`.

## The calculus

Sequents `Γ ⇒ C`, `Γ` a list.  The rules carry a fixed list `K`, the
*comparison set*; the calculus of the goals takes `K := linSet Γ C`, computed
from the end sequent.  Left rules keep their principal formula.

    ax     p ∈ Γ                                    ⟹  Γ ⇒ p        (p an atom)
    ⊥L     ⊥ ∈ Γ                                    ⟹  Γ ⇒ C
    ∧L     A ∧ B ∈ Γ,   A, B, Γ ⇒ C                 ⟹  Γ ⇒ C
    ∧R     Γ ⇒ A,   Γ ⇒ B                           ⟹  Γ ⇒ A ∧ B
    ∨L     A ∨ B ∈ Γ,   A, Γ ⇒ C,   B, Γ ⇒ C        ⟹  Γ ⇒ C
    ∨R     Γ ⇒ A  (or Γ ⇒ B)                        ⟹  Γ ⇒ A ∨ B
    ↠R     A, Γ ⇒ B                                 ⟹  Γ ⇒ A ↠ B
    ↠L     A ↠ B ∈ Γ,   Γ ⇒ A,   B, Γ ⇒ C           ⟹  Γ ⇒ C
    Split  γ ∈ Γ, γ has a ∨ and no ◯,
           α, Γ ⇒ C  for every α ∈ dnf γ            ⟹  Γ ⇒ C
    Lin    α, β ∈ K, α, β, C flat,
           α ↠ β, Γ ⇒ C,   β ↠ α, Γ ⇒ C            ⟹  Γ ⇒ C

`dnf γ` is the disjunctive normal form of `γ`: a list of flat formulas whose
disjunction is equivalent to `γ` in the fragment.  It is the normal form `nf`
of `CircuitComplete.lean` without its padding: a formula without `∨` is its
own normal form, and for `→` the conjunction over the antecedent's members
has no `⊤` at its end.  So the schema *split*, `A ↠ B ∨ B'` with `A`, `B`,
`B'` flat, is the instance `dnf (A ↠ B ∨ B') = [A ↠ B, A ↠ B']` of the rule
*Split*; the rules `L∨↠` and `L↠∧` of IPC are instances too
(`dnf ((A ∨ A') ↠ B) = [(A ↠ B) ∧ (A' ↠ B)]` for flat `A`, `A'`, `B`).
*Lin* is the schema *linear*, as a rule on a flat conclusion.

The rules are those of G3ip (`SC` of `LaxLogic/PLL/Sequent/Sequent.lean`
without its two rules for `◯`), and one rule for each `◯`-free schema.
There is no cut rule.

## The closure

`cl Γ C` (a list): the subformulas of the end sequent; the subformulas of
`dnf ψ` for each subformula `ψ` that has a `∨`; and `α ↠ β` for `α`, `β` in
`linSet Γ C`, the flat members of the first two parts.

## The goals

    C1  sound      G Γ C → IpcD IAx {x | x ∈ Γ} C
    C2  complete   Γ, C ◯-free → IpcD IAx {x | x ∈ Γ} C → G Γ C
    C3  cut        Γ, A, C ◯-free → G Γ A → G (A :: Γ) C → G Γ C
    C4  analytic   every formula of every sequent of a derivation of
                   `Γ ⇒ C` (with `K := linSet Γ C`) is in `cl Γ C`
    C5  decision   a Boolean function deciding `G` on ◯-free sequents
                   (its pin, not this statement, says choice-free)

C3 carries `◯`-freeness hypotheses, which the brief's line does not: the
calculus has no rule for `◯`, so it says nothing about sequents with `◯`.
-/

open PLLFormula

namespace PLLND.PST.CutFree
open PLLND.Circuits

/-! ## 1. Syntax -/

/-- No `∨`: Boolean form of `OrFree`. -/
def orFreeB : PLLFormula → Bool
  | .prop _ => true
  | .falsePLL => true
  | .and φ ψ => orFreeB φ && orFreeB ψ
  | .or _ _ => false
  | .ifThen φ ψ => orFreeB φ && orFreeB ψ
  | .somehow φ => orFreeB φ

/-- No `∨` and no `◯`: Boolean form of `Flat`. -/
def flatB : PLLFormula → Bool
  | .prop _ => true
  | .falsePLL => true
  | .and φ ψ => flatB φ && flatB ψ
  | .or _ _ => false
  | .ifThen φ ψ => flatB φ && flatB ψ
  | .somehow _ => false

/-- The subformulas of `φ`, `φ` first. -/
def sub : PLLFormula → List PLLFormula
  | .prop p => [.prop p]
  | .falsePLL => [.falsePLL]
  | .and φ ψ => .and φ ψ :: (sub φ ++ sub ψ)
  | .or φ ψ => .or φ ψ :: (sub φ ++ sub ψ)
  | .ifThen φ ψ => .ifThen φ ψ :: (sub φ ++ sub ψ)
  | .somehow φ => .somehow φ :: sub φ

/-! ## 2. The disjunctive normal form -/

/-- For lists `αs`, `βs`: all `(α₁ ↠ β_{g 1}) ∧ (… ∧ (αₙ ↠ β_{g n}))`, one for
each choice `g` of a member of `βs` for each member of `αs`.  The last
conjunct has no `⊤` after it. -/
def choicesC : List PLLFormula → List PLLFormula → List PLLFormula
  | [], _ => [.ifThen .falsePLL .falsePLL]
  | [α], βs => βs.map fun β => .ifThen α β
  | α :: α' :: αs, βs =>
      βs.flatMap fun β => (choicesC (α' :: αs) βs).map fun γ => .and (.ifThen α β) γ

/-- The disjunctive normal form: a formula without `∨` is its own normal
form; otherwise `∨` is moved outwards, through `∧`, through the consequent of
`↠` (by *split*) and out of its antecedent (as a conjunction). -/
def dnf : PLLFormula → List PLLFormula
  | .prop p => [.prop p]
  | .falsePLL => [.falsePLL]
  | .or φ ψ => dnf φ ++ dnf ψ
  | .and φ ψ =>
      if orFreeB φ && orFreeB ψ then [.and φ ψ]
      else (dnf φ).flatMap fun α => (dnf ψ).map fun β => .and α β
  | .ifThen φ ψ =>
      if orFreeB φ && orFreeB ψ then [.ifThen φ ψ]
      else choicesC (dnf φ) (dnf ψ)
  | .somehow φ => if orFreeB φ then [.somehow φ] else (dnf φ).map .somehow

/-! ## 3. The calculus -/

/-- **The calculus**, with comparison set `K`: G3ip, *Split* and *Lin*.  Left
rules keep their principal formula. -/
inductive Der (K : List PLLFormula) : List PLLFormula → PLLFormula → Type
  | ax {Γ : List PLLFormula} {a : String} (h : PLLFormula.prop a ∈ Γ) : Der K Γ (.prop a)
  | botL {Γ : List PLLFormula} {C : PLLFormula} (h : PLLFormula.falsePLL ∈ Γ) : Der K Γ C
  | andL {Γ : List PLLFormula} {A B C : PLLFormula} (h : PLLFormula.and A B ∈ Γ)
      (d : Der K (A :: B :: Γ) C) : Der K Γ C
  | andR {Γ : List PLLFormula} {A B : PLLFormula}
      (d₁ : Der K Γ A) (d₂ : Der K Γ B) : Der K Γ (.and A B)
  | orL {Γ : List PLLFormula} {A B C : PLLFormula} (h : PLLFormula.or A B ∈ Γ)
      (d₁ : Der K (A :: Γ) C) (d₂ : Der K (B :: Γ) C) : Der K Γ C
  | orR₁ {Γ : List PLLFormula} {A B : PLLFormula} (d : Der K Γ A) : Der K Γ (.or A B)
  | orR₂ {Γ : List PLLFormula} {A B : PLLFormula} (d : Der K Γ B) : Der K Γ (.or A B)
  | impR {Γ : List PLLFormula} {A B : PLLFormula}
      (d : Der K (A :: Γ) B) : Der K Γ (.ifThen A B)
  | impL {Γ : List PLLFormula} {A B C : PLLFormula} (h : PLLFormula.ifThen A B ∈ Γ)
      (d₁ : Der K Γ A) (d₂ : Der K (B :: Γ) C) : Der K Γ C
  | split {Γ : List PLLFormula} {γ C : PLLFormula} (h : γ ∈ Γ) (hγ : ¬ OrFree γ)
      (hγ' : isIPL γ) (d : ∀ α, α ∈ dnf γ → Der K (α :: Γ) C) : Der K Γ C
  | lin {Γ : List PLLFormula} {α β C : PLLFormula} (hα : α ∈ K) (hβ : β ∈ K)
      (hα' : Flat α) (hβ' : Flat β) (hC : Flat C)
      (d₁ : Der K (.ifThen α β :: Γ) C) (d₂ : Der K (.ifThen β α :: Γ) C) : Der K Γ C

/-- Every formula of every sequent of a derivation satisfies `P`. -/
def Der.Within {K : List PLLFormula} (P : PLLFormula → Prop) :
    {Γ : List PLLFormula} → {C : PLLFormula} → Der K Γ C → Prop
  | Γ, .prop a, .ax _ => (∀ x ∈ Γ, P x) ∧ P (.prop a)
  | Γ, C, .botL _ => (∀ x ∈ Γ, P x) ∧ P C
  | Γ, C, .andL _ d => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d.Within P
  | Γ, .and A B, .andR d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P (.and A B)) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, C, .orL _ d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, .or A B, .orR₁ d => ((∀ x ∈ Γ, P x) ∧ P (.or A B)) ∧ d.Within P
  | Γ, .or A B, .orR₂ d => ((∀ x ∈ Γ, P x) ∧ P (.or A B)) ∧ d.Within P
  | Γ, .ifThen A B, .impR d => ((∀ x ∈ Γ, P x) ∧ P (.ifThen A B)) ∧ d.Within P
  | Γ, C, .impL _ d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d₁.Within P ∧ d₂.Within P
  | Γ, C, .split _ _ _ d => ((∀ x ∈ Γ, P x) ∧ P C) ∧ ∀ α h, (d α h).Within P
  | Γ, C, .lin _ _ _ _ _ d₁ d₂ => ((∀ x ∈ Γ, P x) ∧ P C) ∧ d₁.Within P ∧ d₂.Within P

/-! ## 4. The closure, and the calculus of the goals -/

/-- The subformulas of the sequent. -/
def subs (Γ : List PLLFormula) (C : PLLFormula) : List PLLFormula := (C :: Γ).flatMap sub

/-- The subformulas of the sequent, and the subformulas of the normal form of
each subformula that has a `∨`. -/
def cl₀ (Γ : List PLLFormula) (C : PLLFormula) : List PLLFormula :=
  subs Γ C ++ ((subs Γ C).filter fun φ => !orFreeB φ).flatMap fun φ => (dnf φ).flatMap sub

/-- The comparison set of the end sequent: the flat members of `cl₀`. -/
def linSet (Γ : List PLLFormula) (C : PLLFormula) : List PLLFormula := (cl₀ Γ C).filter flatB

/-- **The closure** `cl Γ C`: `cl₀`, and the comparisons `α ↠ β` of members of
the comparison set. -/
def cl (Γ : List PLLFormula) (C : PLLFormula) : List PLLFormula :=
  cl₀ Γ C ++ (linSet Γ C).flatMap fun α => (linSet Γ C).map fun β => .ifThen α β

/-- **The calculus of the goals**: derivable with the comparison set of the
end sequent. -/
def G (Γ : List PLLFormula) (C : PLLFormula) : Prop := Nonempty (Der (linSet Γ C) Γ C)

/-! ## 5. The goals -/

/-- **C1, soundness.** -/
def C1 : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula), G Γ C → IpcD IAx {x | x ∈ Γ} C

/-- **C2, completeness** on `◯`-free sequents. -/
def C2 : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula),
  (∀ γ ∈ Γ, isIPL γ) → isIPL C → IpcD IAx {x | x ∈ Γ} C → G Γ C

/-- **C3, cut is admissible** on `◯`-free sequents. -/
def C3 : Prop := ∀ (Γ : List PLLFormula) (A C : PLLFormula),
  (∀ γ ∈ Γ, isIPL γ) → isIPL A → isIPL C → G Γ A → G (A :: Γ) C → G Γ C

/-- **C4, analyticity**: every formula of every derivation of `Γ ⇒ C` is in
`cl Γ C`. -/
def C4 : Prop := ∀ (Γ : List PLLFormula) (C : PLLFormula) (d : Der (linSet Γ C) Γ C),
  d.Within (· ∈ cl Γ C)

/-- **C5, a decision procedure** for `G` on `◯`-free sequents.  That it is
choice-free is a claim about the proof of this statement, checked by its pin
`[propext, Quot.sound]`. -/
def C5 : Prop := ∃ dec : List PLLFormula → PLLFormula → Bool,
  ∀ (Γ : List PLLFormula) (C : PLLFormula), (∀ γ ∈ Γ, isIPL γ) → isIPL C →
    (dec Γ C = true ↔ G Γ C)

end PLLND.PST.CutFree

#axioms_within_file [propext, Quot.sound]
