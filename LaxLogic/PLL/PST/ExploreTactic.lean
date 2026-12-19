import LaxLogic.PLL.PST.Explore
import ProofTools.Explore

/-!
# The tactic `pst`: the calculus `CirND`, a move at a time

2026-12-18.  Stage 1 (Adopt) of the PST campaign.  `pst` is `apply_move` of
`proof-tools`, fixed to the proof system `sys` of `Explore.lean`:

    pst m          make the move `m` at the first goal
    pst m at k     at goal `k`
    pst            offer the moves proposed here that apply; make none
    pst im         offer those whose names begin with `im`
    pst where      draw the attempt so far, the first goal marked

A goal is an attempt `Att sys true j` or a derivation `Der sys j`, shown as
its judgment `Γ ⊢ φ` in the notation of `PLLND` (`↠`, `◯`, `⊥`, `∧`, `∨`):
every connective of two places in parentheses, the outermost aside.  **The
hypotheses are shown oldest first**, as a sequent is written; in the data
the newest is the head of the list, so `⟨[b, a], c⟩` is shown `a, b ⊢ c`.

This file is code for the editor; none of it is trusted.  The node the
tactic builds carries the equation `sys.step m j = .ok ps`, which the kernel
proves by evaluating `step`.

**Atoms by name.**  A move is suggested in the notation of `PLLND`, an atom
`.prop "p"` as `p`.  So a file that uses `pst` declares its atoms under their
own names: `def p : PLLFormula := .prop "p"`.

**The moves proposed** (`candidates`).  Natural deduction has rules that
take a formula the goal does not give (`impElim`, `andElim1`, `andElim2`,
`orElim`, `laxElim`), so the moves that apply at a judgment are infinitely
many, and a query cannot list them.  What is proposed, in this order:

1. `iden`, and `ax s` for each schema `s` the goal is an instance of;
2. the introduction rule of the goal's connective;
3. what the hypotheses lead to.  An *end* of a hypothesis is the hypothesis
   itself, or an end of a conjunct or of the consequent of one (`ends`):
   what eliminations of `∧` and `↠` reach from it.  For an end `A ↠ B` with
   `B` the goal, `impElim A`; for an end `A ∧ B` with `A` the goal,
   `andElim1 B`, and with `B` the goal, `andElim2 A`; for an end `A ∨ B`,
   `orElim A B`; for an end `◯A` at a goal `◯ψ`, `laxElim A`; for an end
   `⊥` or `◯⊥` at a goal that is not `⊥`, `falsoElim`;
4. what a schema gives the goal by one `impElim`: at the goal `⊥`,
   `impElim (◯⊥)` (*noFail*); at a goal `◯A ∨ ◯B`, `impElim (◯(A ∨ B))`
   (*orDist*); at a goal `(A ↠ B) ∨ (A ↠ C)` with `A` ∨-free,
   `impElim (A ↠ (B ∨ C))` (*split*).

Any other move is written out with its formulas: `pst impElim (p ∧ q)`.  So
where a query says that no move applies, it is of the moves proposed that
none applies: `impElim`, `andElim1`, `andElim2`, `orElim` and `falsoElim`
apply at every judgment.  A move one of whose premises has the goal's
conclusion and no new hypothesis (`within`: an elimination that leads back
to its own goal) is set aside while another move applies.

**A derived tactic.**  `pst_mp A` is modus ponens from a hypothesis
`A ↠ B` at the goal `B`: the lines of the script that the tactic of the
calculus `modusPonens A` (`Explore.lean`) gives.
-/

open PLLFormula ProofTools

namespace PLLND
namespace PST

/-! ## A judgment and a move as text -/

/-- A formula inside another: a connective of two places in parentheses. -/
def showIn : PLLFormula → String
  | .prop a => a
  | .falsePLL => "⊥"
  | .and A B => "(" ++ showIn A ++ " ∧ " ++ showIn B ++ ")"
  | .or A B => "(" ++ showIn A ++ " ∨ " ++ showIn B ++ ")"
  | .ifThen A B => "(" ++ showIn A ++ " ↠ " ++ showIn B ++ ")"
  | .somehow A => "◯" ++ showIn A

/-- A formula in the notation of `PLLND`, an atom by its name, the outermost
parentheses left out. -/
def showF : PLLFormula → String
  | .and A B => showIn A ++ " ∧ " ++ showIn B
  | .or A B => showIn A ++ " ∨ " ++ showIn B
  | .ifThen A B => showIn A ++ " ↠ " ++ showIn B
  | X => showIn X

/-- A judgment: `Γ ⊢ φ`, the hypotheses oldest first. -/
def showJ (j : CirJ) : String :=
  let l := ", ".intercalate (j.hyps.reverse.map showF)
  (if l.isEmpty then "" else l ++ " ") ++ "⊢ " ++ showF j.concl

/-- A formula as an argument: in parentheses unless an atom or `⊥`. -/
def argF : PLLFormula → String
  | .prop a => a
  | .falsePLL => "⊥"
  | .somehow A => "(" ++ showIn (.somehow A) ++ ")"
  | X => showIn X

/-- A move as Lean source, with the constructors of `Move` open. -/
def Move.src : Move → String
  | .iden => "iden"
  | .falsoElim => "falsoElim"
  | .impIntro => "impIntro"
  | .impElim φ => s!"impElim {argF φ}"
  | .andIntro => "andIntro"
  | .andElim1 ψ => s!"andElim1 {argF ψ}"
  | .andElim2 φ => s!"andElim2 {argF φ}"
  | .orIntro1 => "orIntro1"
  | .orIntro2 => "orIntro2"
  | .orElim φ ψ => s!"orElim {argF φ} {argF ψ}"
  | .laxIntro => "laxIntro"
  | .laxElim φ => s!"laxElim {argF φ}"
  | .ax s => s!"ax .{s.name}"

/-! ## The moves to propose -/

/-- The seven schemas. -/
def allSchemas : List Schema := [.noFail, .orDist, .split, .linear, .delay, .wait, .bounded]

/-- **The ends of a hypothesis**: the hypothesis, and what eliminations of
`∧` and `↠` reach from it. -/
def ends : PLLFormula → List PLLFormula
  | .and A B => .and A B :: (ends A ++ ends B)
  | .ifThen A B => .ifThen A B :: ends B
  | X => [X]

/-- The eliminations that an end of a hypothesis suggests at a goal.  An end
`◯⊥` counts as `⊥` for `falsoElim`: schema *noFail* is `◯⊥ ↠ ⊥`. -/
def elims (goal : PLLFormula) : PLLFormula → List Move
  | .ifThen A B => if B = goal then [.impElim A] else []
  | .and A B =>
    (if A = goal then [Move.andElim1 B] else []) ++ (if B = goal then [Move.andElim2 A] else [])
  | .or A B => [.orElim A B]
  | .somehow A =>
    (match goal with
      | .somehow _ => [Move.laxElim A]
      | _ => []) ++
    (if A = .falsePLL ∧ goal ≠ .falsePLL then [Move.falsoElim] else [])
  | .falsePLL => if goal = .falsePLL then [] else [.falsoElim]
  | .prop _ => []

/-- The introduction rules of the goal's connective. -/
def introsOf : PLLFormula → List Move
  | .ifThen _ _ => [.impIntro]
  | .and _ _ => [.andIntro]
  | .or _ _ => [.orIntro1, .orIntro2]
  | .somehow _ => [.laxIntro]
  | _ => []

/-- What a schema gives the goal by one `impElim`: *noFail* at `⊥`, *orDist*
at `◯A ∨ ◯B`, *split* at `(A ↠ B) ∨ (A ↠ C)`. -/
def bySchema : PLLFormula → List Move
  | .falsePLL => [.impElim (.somehow .falsePLL)]
  | .or (.somehow A) (.somehow B) => [.impElim (.somehow (.or A B))]
  | .or (.ifThen A B) (.ifThen A' C) =>
    if A = A' ∧ orFreeB A = true then [.impElim (.ifThen A (.or B C))] else []
  | _ => []

/-- **The moves proposed at a judgment**: what closes it, the introduction
rule of its conclusion, what its hypotheses lead to, what a schema gives. -/
def candidates (j : CirJ) : List Move :=
  let es := (j.hyps.flatMap ends).eraseDups
  (([Move.iden] ++ allSchemas.map Move.ax ++ introsOf j.concl ++ es.flatMap (elims j.concl) ++
      bySchema j.concl).eraseDups).filter fun m => (m.rule j).ok

/-- A premise adds nothing to its conclusion: the same formula to derive,
and no hypothesis that was not there. -/
def within (p j : CirJ) : Bool :=
  p.concl == j.concl && p.hyps.all (fun A => decide (A ∈ j.hyps))

deriving instance Lean.ToExpr for PLLFormula
deriving instance Lean.ToExpr for Schema
deriving instance Lean.ToExpr for CirJ
deriving instance Lean.ToExpr for Move

instance : Explore.Explorable sys where
  candidates := candidates
  showJudg := showJ
  showMove := Move.src
  quoteJudg := inferInstanceAs (Lean.ToExpr CirJ)
  quoteMove := inferInstanceAs (Lean.ToExpr Move)
  within := within
  moveSource m := some m.src

open Lean Meta Elab

-- `pst` is `apply_move` fixed to `sys`
declare_move_tactic pst for sys

-- Hygiene is off for the macro below.  With it the names `impElim` and `iden`
-- of the quotation carry macro scopes, and `pst` does not then read them as
-- the constructors of `Move`: the line fails with "Unknown identifier".
set_option hygiene false in
/-- `pst_mp A`: **modus ponens from a hypothesis.**  At a goal `B` with
`A ↠ B` among the hypotheses: `impElim A`, then `iden` at the implication,
and at `A` too where `A` is a hypothesis; where it is not, `A` is the goal
left.  These are the lines of the script that `modusPonens A` gives. -/
macro "pst_mp " A:term : tactic =>
  `(tactic| (pst impElim $A; pst iden; first | pst iden | skip))

end PST
end PLLND
