import LaxLogic.PLL.PST.Bounds.Statements

/-!
# The section "Bounds" of the paper: clauses of the definitions, one lemma each

Version 0.5 of the paper (2026-12-19).  The definitions of
`LaxLogic/PLL/PST/Bounds/Statements.lean` that the section prints clause by
clause (Mendler's order `Le`, the bounds of the hypotheses `Holds`, the rules
of `◯` in the extractions `extract` and `bext`, the formulas `NonInf` and
`Elementary`) are by recursion on formulas and on derivations, and their
equation lemmas print with Lean's internal names.  Here each clause the paper
prints is a lemma that holds by unfolding, with its variables named, as
`LaxLogic/PLL/PST/Clauses.lean` does for the earlier sections.  Nothing here
is a result.

Written in `PSTPaper/` by the agent of the paper's version 0.5 and moved
here by the operator, so that the paper imports library modules only.
-/

open PLLFormula

namespace PLLND.PST.Bounds.Clauses
open PLLND PLLND.Circuits PLLND.PST.Bounds

/-! ## Mendler's order -/

theorem le_and (φ ψ : PLLFormula) (c c' : LSol φ) (d d' : LSol ψ) :
    Le (.and φ ψ) (c, d) (c', d') ↔ Le φ c c' ∧ Le ψ d d' := Iff.rfl

theorem le_inl (φ ψ : PLLFormula) (c c' : LSol φ) :
    Le (.or φ ψ) (Sum.inl c) (Sum.inl c') ↔ Le φ c c' := Iff.rfl

theorem le_inr (φ ψ : PLLFormula) (d d' : LSol ψ) :
    Le (.or φ ψ) (Sum.inr d) (Sum.inr d') ↔ Le ψ d d' := Iff.rfl

theorem le_inl_inr (φ ψ : PLLFormula) (c : LSol φ) (d : LSol ψ) :
    ¬ Le (.or φ ψ) (Sum.inl c) (Sum.inr d) := fun h => h

theorem le_inr_inl (φ ψ : PLLFormula) (c : LSol φ) (d : LSol ψ) :
    ¬ Le (.or φ ψ) (Sum.inr d) (Sum.inl c) := fun h => h

theorem le_imp (φ ψ : PLLFormula) (f g : LSol φ → LSol ψ) :
    Le (.ifThen φ ψ) f g ↔ ∀ c, Le ψ (f c) (g c) := Iff.rfl

theorem le_circ (φ : PLLFormula) (s t : Nat) (c d : LSol φ) :
    Le (.somehow φ) (s, c) (t, d) ↔ s ≤ t ∧ Le φ c d := Iff.rfl

/-! ## The bounds of the hypotheses -/

theorem holds_nil {S : Type} (lit : Reading S) (e : Env []) (V : Exec S) :
    Holds lit [] e V ↔ True := Iff.rfl

theorem holds_cons {S : Type} (lit : Reading S) (φ : PLLFormula) (Γ : List PLLFormula)
    (c : LSol φ) (e : Env Γ) (V : Exec S) :
    Holds lit (φ :: Γ) (c, e) V ↔ LSolves lit φ c V ∧ Holds lit Γ e V := Iff.rfl

/-! ## Extraction: the rules of `◯` -/

theorem extract_laxIntro {Γ : List PLLFormula} {φ : PLLFormula} (p : LaxND Γ φ) (e : Env Γ) :
    extract (.laxIntro p) e = (0, extract p e) := rfl

theorem extract_laxElim {Γ : List PLLFormula} {φ ψ : PLLFormula}
    (p₁ : LaxND Γ (.somehow φ)) (p₂ : LaxND (φ :: Γ) (.somehow ψ)) (e : Env Γ)
    (s t : Nat) (c : LSol φ) (d : LSol ψ)
    (h₁ : extract p₁ e = (s, c)) (h₂ : extract p₂ (c, e) = (t, d)) :
    extract (.laxElim p₁ p₂) e = (s + t, d) := by
  show ((extract p₁ e).1 + (extract p₂ ((extract p₁ e).2, e)).1,
    (extract p₂ ((extract p₁ e).2, e)).2) = (s + t, d)
  rw [h₁]
  show (s + (extract p₂ (c, e)).1, (extract p₂ (c, e)).2) = (s + t, d)
  rw [h₂]

theorem bext_join {Γ : List PLLFormula} {φ ψ : PLLFormula}
    (p₁ : BND Γ (.somehow φ)) (p₂ : BND Γ (.somehow ψ)) (e : Env Γ)
    (s t : Nat) (c : LSol φ) (d : LSol ψ)
    (h₁ : bext p₁ e = (s, c)) (h₂ : bext p₂ e = (t, d)) :
    bext (.join p₁ p₂) e = (max s t, (c, d)) := by
  show (max (bext p₁ e).1 (bext p₂ e).1, ((bext p₁ e).2, (bext p₂ e).2)) = (max s t, (c, d))
  rw [h₁, h₂]

theorem bext_race {Γ : List PLLFormula} {φ : PLLFormula}
    (p₁ p₂ : BND Γ (.somehow φ)) (e : Env Γ)
    (s t : Nat) (c d : LSol φ)
    (h₁ : bext p₁ e = (s, c)) (h₂ : bext p₂ e = (t, d)) :
    bext (.race p₁ p₂) e = if s ≤ t then (s, c) else (t, d) := by
  show (if (bext p₁ e).1 ≤ (bext p₂ e).1 then bext p₁ e else bext p₂ e) = _
  rw [h₁, h₂]
  rfl

/-! ## Non-informative and elementary formulas -/

theorem noninf_and (φ ψ : PLLFormula) : NonInf (.and φ ψ) ↔ NonInf φ ∧ NonInf ψ := Iff.rfl
theorem noninf_or (φ ψ : PLLFormula) : ¬ NonInf (.or φ ψ) := fun h => h
theorem noninf_imp (φ ψ : PLLFormula) : NonInf (.ifThen φ ψ) ↔ NonInf ψ := Iff.rfl
theorem noninf_circ (φ : PLLFormula) : ¬ NonInf (.somehow φ) := fun h => h

theorem elementary_and (φ ψ : PLLFormula) :
    Elementary (.and φ ψ) ↔ Elementary φ ∧ Elementary ψ := Iff.rfl
theorem elementary_or (φ ψ : PLLFormula) : ¬ Elementary (.or φ ψ) := fun h => h
theorem elementary_imp (φ ψ : PLLFormula) : Elementary (.ifThen φ ψ) ↔ Elementary ψ := Iff.rfl
theorem elementary_circ (φ : PLLFormula) : Elementary (.somehow φ) ↔ NonInf φ := Iff.rfl

end PLLND.PST.Bounds.Clauses

#axioms_within_file [propext]
