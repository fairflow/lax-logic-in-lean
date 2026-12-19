import LaxLogic.PLL.PST.Explore

/-!
# Worked derivations in `CirND`

2026-12-18.  Stage 1 (Adopt) of the PST campaign.  The calculus has no
source, so these are derivations of what the campaign's record asserts
(`campaign/record.md`), each cited by its place there, and written as terms
of the family `CirND` with its constructors.  Nothing here uses the
explorer: `ExploreTest.lean` takes the same judgments through it, by script,
and compares the derivation it maps out with the term written here.

A hypothesis is named by its place in the list: `.head _` is the newest,
`.tail _ (.head _)` the one before it.  `¬φ` is `notPLL φ`, that is `φ ↠ ⊥`;
`std C` is `¬¬C ↠ ◯C`, and `byCases' X Y D` is `(X ↠ D) ↠ ((Y ↠ D) ↠ D)`,
written `[X | Y] D` in the record.

Every one of the thirteen rules occurs in some derivation below.

These are derivations in the family `CirND`.  The goals of the campaign
with the same formulas (`SomehowNotNot`, `ClassicalCollapse`) are stated for
`CirD`, and are not proved by this file: what joins the two is the goal
`CirNDIff`.
-/

open PLLFormula

namespace PLLND
namespace PST
namespace Examples

open PLLND.Circuits

/-- The atom `p`. -/
abbrev p : PLLFormula := .prop "p"
/-- The atom `q`. -/
abbrev q : PLLFormula := .prop "q"
/-- The atom `r`. -/
abbrev r : PLLFormula := .prop "r"

/-! ## The three laws of `◯`

`record.md` §1, question 1, and §2: the rules are the twelve of `LaxND`,
those of Fairtlough and Mendler 1997, with `ax`.  The laws of `◯` of that
paper are derived with `laxIntro` and `laxElim`. -/

/-- `◯R`: `φ ↠ ◯φ`. -/
def lawR (φ : PLLFormula) : CirND [] (φ ↠ ◯φ) :=
  .impIntro (.laxIntro (.iden (.head _)))

/-- `◯M`: `◯◯φ ↠ ◯φ`. -/
def lawM (φ : PLLFormula) : CirND [] (◯◯φ ↠ ◯φ) :=
  .impIntro (.laxElim (.iden (.head _)) (.iden (.head _)))

/-- `◯F`: `(φ ↠ ψ) ↠ (◯φ ↠ ◯ψ)`. -/
def lawF (φ ψ : PLLFormula) : CirND [] ((φ ↠ ψ) ↠ (◯φ ↠ ◯ψ)) :=
  .impIntro (.impIntro (.laxElim (.iden (.head _))
    (.laxIntro (.impElim (.iden (.tail _ (.tail _ (.head _)))) (.iden (.head _))))))

/-- `◯S`: `◯φ ∧ ◯ψ ↠ ◯(φ ∧ ψ)` (the brief's last example; `OSR` of
`NDCore.lean` is the same derivation in `LaxND`). -/
def lawS (φ ψ : PLLFormula) : CirND [] ((◯φ ∧ ◯ψ) ↠ ◯(φ ∧ ψ)) :=
  .impIntro (.laxElim (.andElim1 (.iden (.head _)))
    (.laxElim (.andElim2 (.iden (.tail _ (.head _))))
      (.laxIntro (.andIntro (.iden (.tail _ (.head _))) (.iden (.head _))))))

/-! ## An instance of each schema

`record.md` §2, the schemas 1 to 7.  Each is one use of the rule `ax`; the
side conditions are proved by unfolding (`OrFree` and `Flat` of an atom are
`True`). -/

/-- Schema 1, *noFail*: `¬◯⊥`. -/
def axNoFail : CirND [] (notPLL (◯⊥)) :=
  .ax .noFail .noFail

/-- Schema 2, *orDist*: `◯(p ∨ q) ↠ ◯p ∨ ◯q`. -/
def axOrDist : CirND [] (◯(p ∨ q) ↠ (◯p ∨ ◯q)) :=
  .ax .orDist (.orDist p q)

/-- Schema 3, *split*: `(p ↠ q ∨ r) ↠ (p ↠ q) ∨ (p ↠ r)`; `p` is ∨-free. -/
def axSplit : CirND [] ((p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))) :=
  .ax .split (.split q r trivial)

/-- Schema 4, *linear*: `[p ↠ q | q ↠ p] r`; `p` and `q` are flat, `r` is
∨-free. -/
def axLinear : CirND [] (((p ↠ q) ↠ r) ↠ (((q ↠ p) ↠ r) ↠ r)) :=
  .ax .linear (.linear ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial)

/-- Schema 5, *delay*: `[◯p ↠ ◯q | (◯p ↠ ◯q) ↠ ◯p] r`; `p` and `q` are flat,
`r` is ∨-free. -/
def axDelay : CirND [] (((◯p ↠ ◯q) ↠ r) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r)) :=
  .ax .delay (.delay ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial)

/-- Schema 6, *wait*: `◯p ↠ [p | std q] r`; `p`, `q` and `r` are ∨-free. -/
def axWait : CirND [] (◯p ↠ ((p ↠ r) ↠ ((std q ↠ r) ↠ r))) :=
  .ax .wait (.wait trivial trivial trivial)

/-- Schema 7, *bounded*: `(std q ↠ p) ↠ p`; `p` is flat, `q` is ∨-free. -/
def axBounded : CirND [] ((std q ↠ p) ↠ p) :=
  .ax .bounded (.bounded ⟨trivial, trivial⟩ trivial)

/-! ## With the schema *noFail*

`record.md` §9, goal 6 (`SomehowNotNot`, `ClassicalCollapse`: Mendler's
Proposition 4.2), in the family `CirND`. -/

/-- `◯φ ↠ ¬¬φ`: from `◯φ` and `¬φ`, by `laxElim`, `◯⊥`; and `¬◯⊥` is schema
1. -/
def somehowNotNot (φ : PLLFormula) : CirND [] (◯φ ↠ notPLL (notPLL φ)) :=
  .impIntro (.impIntro (.impElim (.ax .noFail .noFail)
    (.laxElim (.iden (.tail _ (.head _)))
      (.laxIntro (.impElim (.iden (.tail _ (.head _))) (.iden (.head _)))))))

/-- `¬¬φ ↠ φ ⊢ ◯φ ↠ φ`: the derivation above, under the hypothesis. -/
def classicalCollapse (φ : PLLFormula) : CirND [notPLL (notPLL φ) ↠ φ] (◯φ ↠ φ) :=
  .impIntro (.impElim (.iden (.tail _ (.head _)))
    (.impIntro (.impElim (.ax .noFail .noFail)
      (.laxElim (.iden (.tail _ (.head _)))
        (.laxIntro (.impElim (.iden (.tail _ (.head _))) (.iden (.head _))))))))

/-- `◯⊥ ↠ φ`: schema 1, then `falsoElim`. -/
def nothingFails (φ : PLLFormula) : CirND [] (◯⊥ ↠ φ) :=
  .impIntro (.falsoElim φ (.impElim (.ax .noFail .noFail) (.iden (.head _))))

/-! ## The rules of `∨`

`record.md` §2, the rules `orIntro1`, `orIntro2` and `orElim`, under
`◯`. -/

/-- `◯(φ ∨ ψ) ↠ ◯(ψ ∨ φ)`. -/
def orComm (φ ψ : PLLFormula) : CirND [] (◯(φ ∨ ψ) ↠ ◯(ψ ∨ φ)) :=
  .impIntro (.laxElim (.iden (.head _))
    (.laxIntro (.orElim (.iden (.head _)) (.orIntro2 (.iden (.head _)))
      (.orIntro1 (.iden (.head _))))))

end Examples
end PST
end PLLND

-- The bound on the axioms of this file: an upper bound.
#axioms_within_file [propext, Quot.sound]
