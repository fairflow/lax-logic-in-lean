import LaxLogic.PLL.PST.Statements
import ProofTools.Audit.FileBound

/-!
# PST, stage 5, task 9: the closure and the core under substitution (statements)

Statements only: nothing here is proved.  The proofs go in
`LaxLogic/PLL/PST/Closure/`.  Prompted by the reviewer's question of
2026-12-19 (recorded in `campaign/decisions.md`): the paper says that St is
finitely axiomatised and that the substitution-closed part of its
`◯`-free fragment is Medvedev's logic ML, which has no finite
axiomatisation; that reads as a contradiction unless the two ways of
getting a substitution-closed logic from St are told apart.

* the **core** of a set `T` of formulas: the formulas all of whose
  substitution instances are in `T`; the largest substitution-closed subset.
  For the valid formulas this is `SchemValid`, and its `◯`-free part is ML
  (`schemValid_iff_finiteProblem`, Theorem 8.7 of the paper).
* the **closure** of `T`: what PLL derives from substitution instances of
  members of `T`; the least logic containing `T` closed under substitution.
  It is what an axiomatisation of `T` derives when the rule of substitution
  is added (`ClosureOfAxioms`).

The claim: the closure of St is Dummett's LC with `◯` read as `¬¬`; on
`◯`-free formulas it is LC.  So

    ML  ⊊  St₀  ⊊  LC

with St₀ the `◯`-free valid formulas, ML the core and LC the closure.

Notation of the comments: `↠` implication, `¬A` is `A ↠ ⊥`, `nn` writes
`¬¬` for `◯` (`PLLND.Circuits.nn`), `[X | Y] D` is `byCases' X Y D`, that is
`(X ↠ D) ↠ (Y ↠ D) ↠ D`.

## The goals

* **C1** `ClosureIffLC`.  For every formula `φ`:

      Closure φ  ↔  LC (nn φ)

* **C2** `ClosureIffLCFrag`.  For `◯`-free `φ`:  `Closure φ ↔ LC φ`.

* **C3** `ClosureOfAxioms`.  Adding the rule of substitution to St gives the
  closure: for every `φ`,

      Derives {A | CAx A} φ  ↔  Closure φ

* **C4** `ClosureSomehow`.  In the closure `◯` is `¬¬`: for every `φ`,
  `Closure (◯φ ↠ ¬¬φ)` and `Closure (¬¬φ ↠ ◯φ)`.

* **C5** `CoreSubValid`.  ML is inside St₀: a `◯`-free formula in ML is valid.

* **C6** `CoreWitness`.  `[p ↠ q | q ↠ p] r` is valid (an instance of
  *linear*) and not in ML: St₀ ≠ ML.

* **C7** `ClosureWitness`.  `(p ↠ q) ∨ (q ↠ p)` is in the closure and is not
  valid: St₀ ≠ LC.

## Designed cells (the refutation stage, METHOD.md; reasoned, not run)

* `std p = ¬¬p ↠ ◯p`: `nn` gives `¬¬p ↠ ¬¬p`, in IPC; in the closure by
  *bounded* with `α := std p` (not flat, so not an instance of St).  St
  itself refutes it (`Examples.notValidStd`).  Consistent with C1.
* `◯⊥`: `nn` gives `¬¬⊥`, not in LC (LC is consistent); St proves `¬◯⊥`.
  Consistent with C1 (the closure is consistent).
* `p ∨ ¬p`: not in LC (two-point chain), not in the closure.  `¬p ∨ ¬¬p`:
  in LC (Dummett's schema with `A := p`, `B := ¬p`), so in the closure, though
  not valid (`Examples.notValidWEM`).  Consistent with C2.
-/

open PLLFormula

namespace PLLND.PST.SubstClosure
open PLLND.Circuits PLLND.PST

/-- Dummett's formula `(A ↠ B) ∨ (B ↠ A)`. -/
abbrev dummett (A B : PLLFormula) : PLLFormula := .or (.ifThen A B) (.ifThen B A)

/-- The axioms of LC: the `◯`-free instances of Dummett's schema. -/
inductive LinAx : PLLFormula → Prop
  | dummett {A B : PLLFormula} (hA : isIPL A) (hB : isIPL B) : LinAx (dummett A B)

/-- Derivable in Dummett's LC: in IPC from instances of Dummett's schema. -/
def LC (φ : PLLFormula) : Prop := IpcD LinAx ∅ φ

/-- The closure of the valid formulas under substitution: derivable in PLL
from substitution instances of valid formulas. -/
def Closure (φ : PLLFormula) : Prop := Derives {A | UnboundedValid A} φ

/-- C1. -/
def ClosureIffLC : Prop := ∀ φ : PLLFormula, Closure φ ↔ LC (nn φ)

/-- C2. -/
def ClosureIffLCFrag : Prop := ∀ φ : PLLFormula, isIPL φ → (Closure φ ↔ LC φ)

/-- C3. -/
def ClosureOfAxioms : Prop := ∀ φ : PLLFormula, Derives {A | CAx A} φ ↔ Closure φ

/-- C4. -/
def ClosureSomehow : Prop := ∀ φ : PLLFormula,
  Closure (.ifThen (.somehow φ) (notPLL (notPLL φ))) ∧
  Closure (.ifThen (notPLL (notPLL φ)) (.somehow φ))

/-- C5. -/
def CoreSubValid : Prop :=
  ∀ φ : PLLFormula, isIPL φ → FiniteProblemValid φ → UnboundedValid φ

/-- The instance `[p ↠ q | q ↠ p] r` of *linear*. -/
abbrev linCell : PLLFormula :=
  byCases' (.ifThen (.prop "p") (.prop "q")) (.ifThen (.prop "q") (.prop "p")) (.prop "r")

/-- C6. -/
def CoreWitness : Prop := UnboundedValid linCell ∧ ¬ FiniteProblemValid linCell

/-- C7. -/
def ClosureWitness : Prop :=
  Closure (dummett (.prop "p") (.prop "q")) ∧ ¬ UnboundedValid (dummett (.prop "p") (.prop "q"))

end PLLND.PST.SubstClosure

#axioms_within_file []
