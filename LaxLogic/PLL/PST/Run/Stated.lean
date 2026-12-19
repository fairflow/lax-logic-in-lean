import LaxLogic.PLL.PST.Run.Complete
import LaxLogic.PLL.PST.Run.Decide

/-!
# PST, stage 3: the theorems of `Run/` with their statements written out

2026-12-18.  `refutesSound`, `refutableIff`, … are typed by the named
propositions of `RunStatements.lean` (`RefutesSound`, …), so that the
statements were fixed before the proofs.  The paper `PSTPaper/` prints a
statement from the type of a theorem, and a name prints as a name; here each
is restated with its proposition unfolded, and proved by the theorem itself.
Nothing here is a new result.
-/

namespace PLLND.PST.Run

open PLLND.Circuits

/-- What a certificate shows, as an equation of propositions. -/
theorem refutable_iff_frames (φ : PLLFormula) :
    Refutable φ ↔ ∀ α ∈ nf φ, ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ ¬ TrueIn 𝒞 ℰ α :=
  Iff.rfl

/-- R1, written out. -/
theorem refutes_sound (φ : PLLFormula) (cs : List Point) :
    refutes φ cs = true → Refutable φ :=
  refutesSound φ cs

/-- R2, written out. -/
theorem refutable_iff (φ : PLLFormula) : Refutable φ ↔ ¬ UnboundedValid φ :=
  refutableIff φ

/-- R3, written out. -/
theorem refutes_complete (φ : PLLFormula) :
    ¬ UnboundedValid φ → ∃ cs : List Point, refutes φ cs = true :=
  refutesComplete φ

/-- R5, written out. -/
theorem refutes_noDerivation (φ : PLLFormula) (cs : List Point) :
    refutes φ cs = true → ¬ StD ∅ φ :=
  refutesNoDerivation φ cs

/-- R4, written out. -/
theorem validB_iff (φ : PLLFormula) : validB φ = true ↔ UnboundedValid φ :=
  fastDecision φ

/-- R6, written out. -/
theorem one_side_answers (φ : PLLFormula) :
    (validB φ = true ∧ StD ∅ φ) ∨ ((∃ cs : List Point, refutes φ cs = true) ∧ ¬ StD ∅ φ) :=
  oneSideAnswers φ

end PLLND.PST.Run

#axioms_within PLLND.PST.Run.refutable_iff_frames [propext, Quot.sound]
#axioms_within PLLND.PST.Run.refutes_sound [propext, Quot.sound]
#axioms_within_file [propext, Classical.choice, Quot.sound]
