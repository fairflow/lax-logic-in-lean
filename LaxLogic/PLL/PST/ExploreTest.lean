import LaxLogic.PLL.PST.ExploreTactic
import LaxLogic.PLL.PST.ExploreExamples
import LaxLogic.PLL.PST.Results.Basic
import ProofTools.Audit
import LeanCertify

/-!
# Tests of `CirND` as an instance of the proof explorer

2026-12-18.  Stage 1 (Adopt) of the PST campaign.  The nine kinds of test of
the method (`reference/explore.md` §10 of the skill `calculus-campaign`), in
this order:

1. each rule by `#guard` on `step`: where it applies, and where it is
   refused;
4. every refusal message of `step`, seen once;
2. the derivations of `ExploreExamples.lean` as reference derivations by the
   tactic `pst` (the calculus has no source: they are derivations of what
   `campaign/record.md` asserts);
9. each of them mapped out (`derivation`), equal by `rfl` to the term of
   `ExploreExamples.lean`;
7. a tree of moves and a script, each checked by the kernel with no tactic;
   of each, one with a wrong move and one that stops early, rejected;
5. queries and patterns;
6. a goal as the infoview shows it, and the attempt so far as `pst where`
   draws it;
3. four formulas that are not theorems (PROVED here: none has a derivation),
   each taken as far as it goes;
8. a derivation walked: by `#walk`, and as a tactic block;

then the exercises of `Play/PST.lean`, each by script with its outcome; the
tactics of the calculus; the output of `#rules` and `#slime` for the family;
the axioms.

Every message pinned below was pasted from Lean's output.  The premises in
section 1 are not: they are the table of rules (`record.md` §2), which the
`#guard`s test `step` against.

The one import from the campaign's results is `Results/Basic.lean`, for
`Basic.cirD_of_cirND` (what the family derives, `CirD` derives): section 3
needs it to say that a formula has no derivation.
-/

-- a query makes no move, which the linter would remark on at every one
set_option linter.unusedTactic false

open PLLFormula ProofTools

namespace PLLND
namespace PST
namespace ExploreTest

open PLLND.Circuits PLLND.PST.Examples

/-- The judgment `⊢ φ`. -/
abbrev thm (φ : PLLFormula) : CirJ := ⟨[], φ⟩

/-! ## 1. Each rule: where it applies, and where it is refused

The premises are those of the table of rules (`record.md` §2).  Five rules
are refused nowhere: `falsoElim`, `impElim`, `andElim1`, `andElim2` and
`orElim` ask nothing of the goal. -/

-- iden
#guard (sys.step .iden ⟨[q, p], p⟩).toOption == some []
#guard (sys.step .iden ⟨[q], p⟩).toOption.isNone
-- falsoElim
#guard (sys.step .falsoElim ⟨[q], p⟩).toOption == some [⟨[q], ⊥⟩]
-- impIntro
#guard (sys.step .impIntro ⟨[r], p ↠ q⟩).toOption == some [⟨[p, r], q⟩]
#guard (sys.step .impIntro ⟨[r], p ∧ q⟩).toOption.isNone
-- impElim φ
#guard (sys.step (.impElim p) ⟨[r], q⟩).toOption == some [⟨[r], p ↠ q⟩, ⟨[r], p⟩]
-- andIntro
#guard (sys.step .andIntro ⟨[r], p ∧ q⟩).toOption == some [⟨[r], p⟩, ⟨[r], q⟩]
#guard (sys.step .andIntro ⟨[r], p ∨ q⟩).toOption.isNone
-- andElim1 ψ, andElim2 φ
#guard (sys.step (.andElim1 q) ⟨[r], p⟩).toOption == some [⟨[r], p ∧ q⟩]
#guard (sys.step (.andElim2 p) ⟨[r], q⟩).toOption == some [⟨[r], p ∧ q⟩]
-- orIntro1, orIntro2
#guard (sys.step .orIntro1 ⟨[r], p ∨ q⟩).toOption == some [⟨[r], p⟩]
#guard (sys.step .orIntro2 ⟨[r], p ∨ q⟩).toOption == some [⟨[r], q⟩]
#guard (sys.step .orIntro1 ⟨[r], p ∧ q⟩).toOption.isNone
#guard (sys.step .orIntro2 ⟨[r], p ↠ q⟩).toOption.isNone
-- orElim φ ψ
#guard (sys.step (.orElim p q) ⟨[], r⟩).toOption == some [⟨[], p ∨ q⟩, ⟨[p], r⟩, ⟨[q], r⟩]
-- laxIntro
#guard (sys.step .laxIntro ⟨[r], ◯p⟩).toOption == some [⟨[r], p⟩]
#guard (sys.step .laxIntro ⟨[r], p⟩).toOption.isNone
-- laxElim φ
#guard (sys.step (.laxElim p) ⟨[r], ◯q⟩).toOption == some [⟨[r], ◯p⟩, ⟨[p, r], ◯q⟩]
#guard (sys.step (.laxElim p) ⟨[r], q⟩).toOption.isNone

/-! ### `ax`: an instance of each schema, and what is not one

The instances are those of `ExploreExamples.lean`.  A formula can fail to be
an instance in two ways: it is not of the schema's form, or it is and a side
condition fails. -/

/-- *split* at `A := q ∨ r`, which is not ∨-free.  It is not valid in all
circuits (`splitBad_not_valid`, in section 3; `not_substitution_closed` of
`CircuitSchematic.lean` has that not every formula of this form is valid). -/
abbrev splitBad : PLLFormula := ((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))
/-- *linear* at `α := ◯p`, which is not flat. -/
abbrev linearBad : PLLFormula := ((◯p ↠ q) ↠ r) ↠ (((q ↠ ◯p) ↠ r) ↠ r)
/-- *delay* at `D := p ∨ q`, which is not ∨-free. -/
abbrev delayBad : PLLFormula :=
  ((◯p ↠ ◯q) ↠ (p ∨ q)) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ (p ∨ q)) ↠ (p ∨ q))
/-- *wait* at `C := p ∨ q`, which is not ∨-free. -/
abbrev waitBad : PLLFormula := ◯p ↠ ((p ↠ r) ↠ ((std (p ∨ q) ↠ r) ↠ r))
/-- *bounded* at `α := std p`, which is not flat.  It is not valid:
`not_somehow_substitution`, `CircuitSchematic.lean`. -/
abbrev boundedBad : PLLFormula := (std p ↠ std p) ↠ std p

#guard (sys.step (.ax .noFail) (thm (notPLL (◯⊥)))).toOption == some []
#guard (sys.step (.ax .orDist) (thm (◯(p ∨ q) ↠ (◯p ∨ ◯q)))).toOption == some []
#guard (sys.step (.ax .split) (thm ((p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))))).toOption == some []
#guard (sys.step (.ax .linear) (thm (((p ↠ q) ↠ r) ↠ (((q ↠ p) ↠ r) ↠ r)))).toOption == some []
#guard (sys.step (.ax .delay)
  (thm (((◯p ↠ ◯q) ↠ r) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r)))).toOption == some []
#guard (sys.step (.ax .wait) (thm (◯p ↠ ((p ↠ r) ↠ ((std q ↠ r) ↠ r))))).toOption == some []
#guard (sys.step (.ax .bounded) (thm ((std q ↠ p) ↠ p))).toOption == some []
-- the hypotheses do not matter
#guard (sys.step (.ax .noFail) ⟨[p, q], notPLL (◯⊥)⟩).toOption == some []
-- an instance of one schema is not one of another
#guard (sys.step (.ax .orDist) (thm (notPLL (◯⊥)))).toOption.isNone
#guard (sys.step (.ax .linear) (thm ((std q ↠ p) ↠ p))).toOption.isNone
-- of the form, and a side condition fails
#guard (sys.step (.ax .split) (thm splitBad)).toOption.isNone
#guard (sys.step (.ax .linear) (thm linearBad)).toOption.isNone
#guard (sys.step (.ax .delay) (thm delayBad)).toOption.isNone
#guard (sys.step (.ax .wait) (thm waitBad)).toOption.isNone
#guard (sys.step (.ax .bounded) (thm boundedBad)).toOption.isNone

-- the test of a schema is the family's `InstOf` (PROVED: `inst_iff`)
example : InstOf .bounded ((std q ↠ p) ↠ p) := (inst_iff _ _).mp (by decide)
example : ¬ InstOf .bounded boundedBad := fun h => absurd ((inst_iff _ _).mpr h) (by decide)

/-! ## 4. Every refusal message of `step`, seen once -/

/-- What `step` says of a move at a judgment: that it applies, or why not. -/
def verdictOf (m : Move) (j : CirJ) : String :=
  match sys.step m j with
  | .ok _ => "applies"
  | .error e => e

/-- A judgment at which each move that can be refused is refused; for `ax`,
in the two ways. -/
def refused : List (Move × CirJ) :=
  [(.iden, ⟨[q], p⟩), (.impIntro, thm p), (.andIntro, thm p), (.orIntro1, thm p),
   (.orIntro2, thm p), (.laxIntro, thm p), (.laxElim q, thm p),
   (.ax .noFail, thm p), (.ax .orDist, thm p), (.ax .split, thm p), (.ax .linear, thm p),
   (.ax .delay, thm p), (.ax .wait, thm p), (.ax .bounded, thm p),
   (.ax .split, thm splitBad), (.ax .linear, thm linearBad), (.ax .delay, thm delayBad),
   (.ax .wait, thm waitBad), (.ax .bounded, thm boundedBad)]

/--
info: iden: the goal is not among the hypotheses
impIntro: the goal is not an implication
andIntro: the goal is not a conjunction
orIntro1: the goal is not a disjunction
orIntro2: the goal is not a disjunction
laxIntro: the goal is not of the form ◯φ
laxElim q: the goal is not of the form ◯ψ
ax .noFail: the goal is not an instance of noFail: it is not of the form ◯⊥ ↠ ⊥
ax .orDist: the goal is not an instance of orDist: it is not of the form ◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)
ax .split: the goal is not an instance of split: it is not of the form (A ↠ (φ ∨ ψ)) ↠ ((A ↠ φ) ∨ (A ↠ ψ))
ax .linear: the goal is not an instance of linear: it is not of the form ((α ↠ β) ↠ D) ↠ (((β ↠ α) ↠ D) ↠ D)
ax .delay: the goal is not an instance of delay: it is not of the form ((◯α ↠ ◯β) ↠ D) ↠ ((((◯α ↠ ◯β) ↠ ◯α) ↠ D) ↠ D)
ax .wait: the goal is not an instance of wait: it is not of the form ◯A ↠ ((A ↠ D) ↠ (((¬¬C ↠ ◯C) ↠ D) ↠ D)), where ¬X is X ↠ ⊥
ax .bounded: the goal is not an instance of bounded: it is not of the form ((¬¬C ↠ ◯C) ↠ α) ↠ α, where ¬X is X ↠ ⊥
ax .split: the goal is not an instance of split: it has the form, and the side condition fails (A ∨-free)
ax .linear: the goal is not an instance of linear: it has the form, and the side condition fails (α and β flat, that is, with no ∨ and no ◯; D ∨-free)
ax .delay: the goal is not an instance of delay: it has the form, and the side condition fails (α and β flat, that is, with no ∨ and no ◯; D ∨-free)
ax .wait: the goal is not an instance of wait: it has the form, and the side condition fails (A, C and D ∨-free)
ax .bounded: the goal is not an instance of bounded: it has the form, and the side condition fails (α flat, that is, with no ∨ and no ◯; C ∨-free)
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (refused.map fun (m, j) => s!"{m.src}: {verdictOf m j}"))

-- the five that ask nothing of the goal
#guard [Move.falsoElim, .impElim p, .andElim1 p, .andElim2 p, .orElim p q].all
  fun m => verdictOf m (thm r) == "applies"

/-! ## 2. The reference derivations, by `pst`

The judgments of `ExploreExamples.lean`, in its order, each cited there by
its place in `record.md`. -/

set_option apply_move.tryThis false

/-- `◯R`: `p ↠ ◯p`. -/
def derR : Explore.Der sys (thm (p ↠ ◯p)) := by
  pst impIntro
  pst laxIntro
  pst iden

/-- `◯M`: `◯◯p ↠ ◯p`. -/
def derM : Explore.Der sys (thm (◯◯p ↠ ◯p)) := by
  pst impIntro
  pst laxElim (◯p)
  pst iden
  pst iden

/-- `◯F`: `(p ↠ q) ↠ (◯p ↠ ◯q)`. -/
def derF : Explore.Der sys (thm ((p ↠ q) ↠ (◯p ↠ ◯q))) := by
  pst impIntro
  pst impIntro
  pst laxElim p
  pst iden
  pst laxIntro
  pst impElim p
  pst iden
  pst iden

/-- `◯S`: `(◯p ∧ ◯q) ↠ ◯(p ∧ q)`. -/
def derS : Explore.Der sys (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) := by
  pst impIntro
  pst laxElim p
  pst andElim1 (◯q)
  pst iden
  pst laxElim q
  pst andElim2 (◯p)
  pst iden
  pst laxIntro
  pst andIntro
  pst iden
  pst iden

/-- Schema 1. -/
def derNoFail : Explore.Der sys (thm (notPLL (◯⊥))) := by
  pst ax .noFail

/-- Schema 2. -/
def derOrDist : Explore.Der sys (thm (◯(p ∨ q) ↠ (◯p ∨ ◯q))) := by
  pst ax .orDist

/-- Schema 3. -/
def derSplit : Explore.Der sys (thm ((p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r)))) := by
  pst ax .split

/-- Schema 4. -/
def derLinear : Explore.Der sys (thm (((p ↠ q) ↠ r) ↠ (((q ↠ p) ↠ r) ↠ r))) := by
  pst ax .linear

/-- Schema 5. -/
def derDelay :
    Explore.Der sys (thm (((◯p ↠ ◯q) ↠ r) ↠ ((((◯p ↠ ◯q) ↠ ◯p) ↠ r) ↠ r))) := by
  pst ax .delay

/-- Schema 6. -/
def derWait : Explore.Der sys (thm (◯p ↠ ((p ↠ r) ↠ ((std q ↠ r) ↠ r)))) := by
  pst ax .wait

/-- Schema 7. -/
def derBounded : Explore.Der sys (thm ((std q ↠ p) ↠ p)) := by
  pst ax .bounded

/-- `◯p ↠ ¬¬p`, with schema 1. -/
def derNotNot : Explore.Der sys (thm (◯p ↠ notPLL (notPLL p))) := by
  pst impIntro
  pst impIntro
  pst impElim (◯⊥)
  pst ax .noFail
  pst laxElim p
  pst iden
  pst laxIntro
  pst impElim p
  pst iden
  pst iden

/-- `¬¬p ↠ p ⊢ ◯p ↠ p`. -/
def derCollapse : Explore.Der sys ⟨[notPLL (notPLL p) ↠ p], ◯p ↠ p⟩ := by
  pst impIntro
  pst impElim (notPLL (notPLL p))
  pst iden
  pst impIntro
  pst impElim (◯⊥)
  pst ax .noFail
  pst laxElim p
  pst iden
  pst laxIntro
  pst impElim p
  pst iden
  pst iden

/-- `◯⊥ ↠ p`. -/
def derNothingFails : Explore.Der sys (thm (◯⊥ ↠ p)) := by
  pst impIntro
  pst falsoElim
  pst impElim (◯⊥)
  pst ax .noFail
  pst iden

/-- `◯(p ∨ q) ↠ ◯(q ∨ p)`. -/
def derOrComm : Explore.Der sys (thm (◯(p ∨ q) ↠ ◯(q ∨ p))) := by
  pst impIntro
  pst laxElim (p ∨ q)
  pst iden
  pst laxIntro
  pst orElim p q
  pst iden
  pst orIntro2
  pst iden
  pst orIntro1
  pst iden

set_option apply_move.tryThis true

-- The lines of a proof by `pst` are the lines of its script.
#guard derF.script == [⟨0, .impIntro⟩, ⟨0, .impIntro⟩, ⟨0, .laxElim p⟩, ⟨0, .iden⟩, ⟨0, .laxIntro⟩,
  ⟨0, .impElim p⟩, ⟨0, .iden⟩, ⟨0, .iden⟩]

/-- The script of a derivation derives its judgment. -/
def scriptDerives {j : CirJ} (d : Explore.Der sys j) : Bool := Explore.derives sys j d.script

#guard scriptDerives derR && scriptDerives derM && scriptDerives derF && scriptDerives derS &&
  scriptDerives derNotNot && scriptDerives derCollapse && scriptDerives derNothingFails &&
  scriptDerives derOrComm

-- The numbers of moves.
#guard [derR.script.length, derM.script.length, derF.script.length, derS.script.length,
  derNotNot.script.length, derCollapse.script.length, derNothingFails.script.length,
  derOrComm.script.length] == [3, 4, 8, 11, 10, 12, 5, 10]

-- A derivation as text.
/--
info: ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)   by impIntro
  ◯p ∧ ◯q ⊢ ◯(p ∧ q)   by laxElim p
    ◯p ∧ ◯q ⊢ ◯p   by andElim1 (◯q)
      ◯p ∧ ◯q ⊢ ◯p ∧ ◯q   by iden
    ◯p ∧ ◯q, p ⊢ ◯(p ∧ q)   by laxElim q
      ◯p ∧ ◯q, p ⊢ ◯q   by andElim2 (◯p)
        ◯p ∧ ◯q, p ⊢ ◯p ∧ ◯q   by iden
      ◯p ∧ ◯q, p, q ⊢ ◯(p ∧ q)   by laxIntro
        ◯p ∧ ◯q, p, q ⊢ p ∧ q   by andIntro
          ◯p ∧ ◯q, p, q ⊢ p   by iden
          ◯p ∧ ◯q, p, q ⊢ q   by iden
-/
#guard_msgs in
#eval IO.println derS.render

/-! ## 9. Mapped out: the derivation in `CirND`

`derivation d` is `Der.mapOut soundND d`.  The kernel evaluates it, and the
result is the term of `ExploreExamples.lean`, written there with the
constructors of `CirND` and with no use of the explorer. -/

example : derivation derR = lawR p := rfl
example : derivation derM = lawM p := rfl
example : derivation derF = lawF p q := rfl
example : derivation derS = lawS p q := rfl
example : derivation derNoFail = axNoFail := rfl
example : derivation derOrDist = axOrDist := rfl
example : derivation derSplit = axSplit := rfl
example : derivation derLinear = axLinear := rfl
example : derivation derDelay = axDelay := rfl
example : derivation derWait = axWait := rfl
example : derivation derBounded = axBounded := rfl
example : derivation derNotNot = somehowNotNot p := rfl
example : derivation derCollapse = classicalCollapse p := rfl
example : derivation derNothingFails = nothingFails p := rfl
example : derivation derOrComm = orComm p q := rfl

-- The other way (S2, as data): the derivation of the explorer that a term of
-- `CirND` gives is the one the tactic built.
example : toDer (lawS p q) = derS := rfl
example : toDer (classicalCollapse p) = derCollapse := rfl

-- PROVED for every derivation, of either kind: the two round trips.
example : toDer (derivation derS) = derS := toDer_mapOut derS
example : derivation (toDer (lawS p q)) = lawS p q := mapOut_toDer (lawS p q)

/-! ## 7. The certificates, checked with no tactic; corrupted ones, rejected

A certificate is a tree of moves, or a script; what either certifies is the
derivation in `CirND`. -/

/-- The certifier of trees of moves, at the moves' soundness for `CirND`. -/
def treeCert := Explore.Cert.certifier soundND
/-- The certifier of scripts. -/
def scriptCert := Explore.certifier soundND

/-- The tree of moves of `derS`, written out. -/
def certS : Explore.Cert sys :=
  .mk .impIntro [.mk (.laxElim p) [.mk (.andElim1 (◯q)) [.mk .iden []],
    .mk (.laxElim q) [.mk (.andElim2 (◯p)) [.mk .iden []],
      .mk .laxIntro [.mk .andIntro [.mk .iden [], .mk .iden []]]]]]

/-- The script of `derS`, written out. -/
def scriptS : Explore.Script sys :=
  [⟨0, .impIntro⟩, ⟨0, .laxElim p⟩, ⟨0, .andElim1 (◯q)⟩, ⟨0, .iden⟩, ⟨0, .laxElim q⟩,
   ⟨0, .andElim2 (◯p)⟩, ⟨0, .iden⟩, ⟨0, .laxIntro⟩, ⟨0, .andIntro⟩, ⟨0, .iden⟩, ⟨0, .iden⟩]

-- the tree and the script of the derivation the tactic built, and the tree
-- of moves of the term of `ExploreExamples.lean`
example : derS.cert = certS := rfl
example : derS.script = scriptS := rfl
example : (lawS p q).moves = certS := rfl

-- the tree, drawn by what the library has for rose trees
/--
info: impIntro
     ↦ laxElim p
         ↦ andElim1 (◯q)
             ↦ iden
         ↦ laxElim q
             ↦ andElim2 (◯p)
                 ↦ iden
             ↦ laxIntro
                 ↦ andIntro
                     ↦ iden
                     ↦ iden
-/
#guard_msgs in
#eval IO.println (derS.cert.drawWith (fun _ => "") Move.src)

-- in the kernel, with no tactic
example : Explore.Cert.check (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) certS = true := by decide +kernel
example : Explore.derives sys (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) scriptS = true := by decide +kernel

/-- The kernel checks the tree; the result is the derivation. -/
def sByTree : CirND [] ((◯p ∧ ◯q) ↠ ◯(p ∧ q)) :=
  treeCert.verdict (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) certS

/-- The kernel runs the script; the result is the derivation. -/
def sByScript : CirND [] ((◯p ∧ ◯q) ↠ ◯(p ∧ q)) :=
  scriptCert.verdict (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) scriptS

-- Each is the term of `ExploreExamples.lean`.  For the tree, by `rfl`.  For
-- the script `rfl` runs out of the elaborator's budget (200000 heartbeats, at
-- `whnf`); a derivation is determined by its tree of moves (`CirND.moves_inj`),
-- and the kernel compares the two trees.
example : sByTree = lawS p q := rfl
example : sByScript = lawS p q := CirND.moves_inj (eq_of_beq (by decide +kernel))

/-- A wrong move (`andElim1 q` for `andElim1 (◯q)`): rejected. -/
theorem bad_tree_rejected :
    treeCert.check (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q)))
      (.mk .impIntro [.mk (.laxElim p) [.mk (.andElim1 q) [.mk .iden []],
        .mk (.laxElim q) [.mk (.andElim2 (◯p)) [.mk .iden []],
          .mk .laxIntro [.mk .andIntro [.mk .iden [], .mk .iden []]]]]]) = false := by
  decide +kernel

/-- A premise with no tree (the second of `andIntro`): rejected. -/
theorem short_tree_rejected :
    treeCert.check (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q)))
      (.mk .impIntro [.mk (.laxElim p) [.mk (.andElim1 (◯q)) [.mk .iden []],
        .mk (.laxElim q) [.mk (.andElim2 (◯p)) [.mk .iden []],
          .mk .laxIntro [.mk .andIntro [.mk .iden []]]]]]) = false := by
  decide +kernel

/-- A wrong line (the third): rejected. -/
theorem bad_script_rejected :
    scriptCert.check (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q)))
      [⟨0, .impIntro⟩, ⟨0, .laxElim p⟩, ⟨0, .andElim1 q⟩, ⟨0, .iden⟩, ⟨0, .laxElim q⟩,
       ⟨0, .andElim2 (◯p)⟩, ⟨0, .iden⟩, ⟨0, .laxIntro⟩, ⟨0, .andIntro⟩, ⟨0, .iden⟩, ⟨0, .iden⟩] =
      false := by
  decide +kernel

/-- A script that stops one line early: rejected. -/
theorem short_script_rejected :
    scriptCert.check (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) (scriptS.take 10) = false := by
  decide +kernel

-- As a `verdict` term a wrong tree does not elaborate: the gate, watched failing.
example : True := by
  fail_if_success
    have : CirND [] ((◯p ∧ ◯q) ↠ ◯(p ∧ q)) :=
      treeCert.verdict (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) (.mk .impIntro [.mk .iden []])
  trivial

-- The same certifier at the proposition that there is a derivation.
example : Nonempty (CirND [] ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) :=
  (Explore.Cert.certifier (S := sys) (T := fun j => Nonempty j.ND)
    soundND.nonempty.soundT).verdict (thm ((◯p ∧ ◯q) ↠ ◯(p ∧ q))) certS

/-! ## 5, 6. Queries, patterns, the goal as the infoview shows it, and where
the proof is

`trace_state` prints under `trace:`, and `#guard_msgs` lists it after the
`info:` messages.  A goal stated with `Der` is printed by Lean, as a term,
until the first move (the first `trace:` below). -/

/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
---
info: pst: at goal 0, 1 move whose name begins with `imp` applies; no move is made. Try these:
  [apply] pst impIntro
---
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst laxIntro
  [apply] pst laxElim p
---
info: Try this:
  [apply] pst laxElim p
---
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst laxIntro
---
info: pst: at goal 0, 1 move whose name begins with `lax` applies; no move is made. Try these:
  [apply] pst laxIntro
---
info:   ⊢ (p ↠ q) ↠ (◯p ↠ ◯q)   by impIntro
    p ↠ q ⊢ ◯p ↠ ◯q   by impIntro
      p ↠ q, ◯p ⊢ ◯q   by laxElim p
        p ↠ q, ◯p ⊢ ◯p   by iden
        p ↠ q, ◯p, p ⊢ ◯q   by laxIntro
>         ? p ↠ q, ◯p, p ⊢ q
  at 0.0.1.0: open goal 0; 1 open in all
---
info: Try this:
  [apply] pst impElim p
---
trace: ⊢ Explore.Der sys (thm ((p ↠ q) ↠ ◯p ↠ ◯q))
---
trace: ⊢ Der sys   p ↠ q, ◯p ⊢ ◯q
---
trace: ⊢ Der sys   p ↠ q, ◯p ⊢ ◯p

⊢ Der sys   p ↠ q, ◯p, p ⊢ ◯q
---
trace: ⊢ Der sys   p ↠ q, ◯p, p ⊢ p ↠ q
-/
#guard_msgs in
example : Explore.Der sys (thm ((p ↠ q) ↠ (◯p ↠ ◯q))) := by
  trace_state
  pst
  pst impIntro
  pst imp
  pst impIntro
  trace_state
  pst
  pst laxElim
  trace_state
  pst iden
  pst
  pst lax
  pst laxIntro
  pst where
  pst impElim _
  pst iden at 1
  trace_state
  pst iden

-- A pattern that several proposed moves fit: each is offered, none is made.
/--
info: pst: 2 moves of this form apply at goal 0; no move is made. Try these:
  [apply] pst laxElim q
  [apply] pst laxElim p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[◯q, ◯p], ◯(p ∧ q)⟩ := by
  pst laxElim
  leave_open

-- A pattern that no proposed move fits is an error.  (`impElim p` applies here,
-- as it does everywhere; it is not among the moves proposed.)
/--
error: pst: no candidate move of this form applies at goal 0; write its arguments out, or `pst` alone to see the moves that apply
-/
#guard_msgs in
example : Explore.Att sys true ⟨[◯q, ◯p], ◯(p ∧ q)⟩ := by
  pst impElim

-- Written out, a move that is not proposed is made.
/--
trace: ⊢ Att sys   ◯p, ◯q ⊢ p ↠ ◯(p ∧ q)

⊢ Att sys   ◯p, ◯q ⊢ p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[◯q, ◯p], ◯(p ∧ q)⟩ := by
  pst impElim p
  trace_state
  all_goals leave_open

-- A move that leads back to its own goal is set aside while another applies
-- (`within`): `orElim p q` is proposed at both judgments, and offered at the
-- first only.
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst laxIntro
  [apply] pst orElim p q
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p ∨ q], ◯r⟩ := by
  pst
  leave_open

/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst laxIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p, p ∨ q], ◯r⟩ := by
  pst
  leave_open

-- … and offered where nothing else applies.
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst orElim p q
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p, p ∨ q], r⟩ := by
  pst
  leave_open

-- An offered line is Lean source: the two offered here are then made as they
-- were written (`⊥`, `◯` and `↠` in an argument).
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst orElim (◯q) ⊥
  [apply] pst impElim ((p ↠ ⊥) ↠ ⊥)
-/
#guard_msgs in
set_option apply_move.tryThis false in
example : Explore.Att sys true ⟨[◯q ∨ ⊥, notPLL (notPLL p) ↠ p], p⟩ := by
  pst
  pst orElim (◯q) ⊥
  pst impElim ((p ↠ ⊥) ↠ ⊥) at 1
  all_goals leave_open

-- A goal that is not there.
/--
error: there is no goal 3: the open goals are 0 to 0
-/
#guard_msgs in
example : Explore.Att sys true (thm (p ↠ ◯p)) := by
  pst impIntro at 3

-- A goal that is not an attempt.
/--
error: pst: the goal is not an attempt `Att S o j` or a derivation `Der S j`
-/
#guard_msgs in
example : True := by
  pst impIntro

-- The schema of `ax` left out: filled from the schemas the goal is an instance
-- of.  (This test is the last of its section because the line it is filled to
-- takes the comment lines below it: `reference/explore.md` §6 of the skill.)
/--
info: Try this:
  [apply] pst ax .orDist
-/
#guard_msgs in
example : Explore.Der sys (thm (◯(p ∨ q) ↠ (◯p ∨ ◯q))) := by
  pst ax

/-! ## 3. Formulas that are not theorems

Four formulas that are not valid in all circuits (`UnboundedValid`), so that
none has a derivation, in the family or in the explorer (PROVED below, each
within `[propext, Classical.choice, Quot.sound]`): the family derives what
`CirD` derives (`Basic.cirD_of_cirND`, of the campaign's results) and `CirD`
is sound (`cirD_sound`).

    ◯p ↠ p                   somehowImp_not_valid, from `somehow_not_definable`
    (std p ↠ std p) ↠ std p  `not_somehow_substitution` (`boundedBad`)
    (◯p ↠ ◯q) ↠ ◯(p ↠ q)     delay_not_valid: the kernel evaluates the decision
                             procedure `decUnboundedValid`
    `splitBad`               splitBad_not_valid: the same

Natural deduction refuses little: `impElim`, `andElim1`, `andElim2`,
`orElim` and `falsoElim` apply at every judgment, so an attempt at a formula
that has no derivation does not end in a refusal.  What can be shown is the
judgment where the attempt stays, the moves proposed there, and the refusal
of the rule that would have to apply. -/

/-- **What is not valid in all circuits has no derivation in the family.** -/
theorem noDer_of_not_valid {φ : PLLFormula} (h : ¬ UnboundedValid φ) : IsEmpty (CirND [] φ) :=
  ⟨fun d => h (cirD_sound (by simpa using Basic.cirD_of_cirND d))⟩

/-- … nor in the explorer. -/
theorem noDer_explorer {φ : PLLFormula} (h : ¬ UnboundedValid φ) :
    IsEmpty (Explore.Der sys (thm φ)) :=
  ⟨fun d => (noDer_of_not_valid h).false (derivation d)⟩

/-- `◯p ↠ p` is not valid in all circuits.  In the circuit of the steps of one
signal, with `p` its final value, no ◯-free formula is forced at exactly the
worlds where `◯p` is (`somehow_not_definable`, `CircuitsLax.lean`); were
`◯p ↠ p` valid there, `p` would be one. -/
theorem somehowImp_not_valid : ¬ UnboundedValid (◯p ↠ p) := by
  intro h
  have hv := (unboundedValid_iff _).1 h Unit (fun _ => ((), true)) (Steps fun _ => true)
  refine somehow_not_definable (π := fun _ : Unit => true) (lit := fun _ => ((), true))
    (C := Steps fun _ => true) (fun _ h => h) "p" rfl (.prop "p") trivial
    fun w => ⟨fun hw => ?_, fun hw v hv' => ?_⟩
  · exact hv w w (ConstraintModel.refl_i _ w) hw
  · exact ⟨v, ConstraintModel.refl_m _ v, ConstraintModel.force_hered _ hv' hw⟩

/-- `(◯p ↠ ◯q) ↠ ◯(p ↠ q)` is not valid in all circuits: the kernel evaluates
the decision procedure.  (The unit delay refutes it at the atoms `a`, `b`:
`unitDelay_refutes`, `CircuitsLax.lean`.) -/
theorem delay_not_valid : ¬ UnboundedValid ((◯p ↠ ◯q) ↠ ◯(p ↠ q)) := by decide +kernel

/-- *split* at `A := q ∨ r` is not valid in all circuits: the same. -/
theorem splitBad_not_valid : ¬ UnboundedValid splitBad := by decide +kernel

example : IsEmpty (CirND [] (◯p ↠ p)) := noDer_of_not_valid somehowImp_not_valid
example : IsEmpty (CirND [] boundedBad) := noDer_of_not_valid not_somehow_substitution.2
example : IsEmpty (CirND [] ((◯p ↠ ◯q) ↠ ◯(p ↠ q))) := noDer_of_not_valid delay_not_valid
example : IsEmpty (CirND [] splitBad) := noDer_of_not_valid splitBad_not_valid
example : IsEmpty (Explore.Der sys (thm (◯p ↠ p))) := noDer_explorer somehowImp_not_valid

-- The gate, watched failing: a formula that is valid is not decided otherwise.
example : True := by
  fail_if_success have : ¬ UnboundedValid (p ↠ ◯p) := by decide +kernel
  trivial

-- `◯p ↠ p`.  After `impIntro` no move proposed applies: the hypothesis `◯p` is
-- of use at a goal `◯ψ` only.
/--
error: pst: no move applies at goal 0
-/
#guard_msgs in
example : Explore.Att sys true (thm (◯p ↠ p)) := by
  pst impIntro
  pst

-- The rule that would use `◯p`, refused: its side condition is the form of the goal.
/--
error: the move does not apply to goal 0: the goal is not of the form ◯ψ
-/
#guard_msgs in
example : Explore.Att sys true (thm (◯p ↠ p)) := by
  pst impIntro
  pst laxElim p

-- *bounded* at `α := std p`: not valid (`not_somehow_substitution`,
-- `CircuitSchematic.lean`).  The rule `ax` is refused by the side condition,
-- and says so.
/--
error: the move does not apply to goal 0: the goal is not an instance of bounded: it has the form, and the side condition fails (α flat, that is, with no ∨ and no ◯; C ∨-free)
-/
#guard_msgs in
example : Explore.Att sys true (thm boundedBad) := by
  pst ax .bounded

/--
error: pst: no candidate move of this form applies at goal 0; write its arguments out, or `pst` alone to see the moves that apply
-/
#guard_msgs in
example : Explore.Att sys true (thm boundedBad) := by
  pst ax

-- `(◯p ↠ ◯q) ↠ ◯(p ↠ q)` (`delay_not_valid`).  The attempt is left with one
-- goal open, `◯p ↠ ◯q ⊢ ◯p`.
set_option apply_move.tryThis false in
/-- An attempt at `(◯p ↠ ◯q) ↠ ◯(p ↠ q)`, as far as it goes. -/
def delayAtt : Explore.Att sys true (thm ((◯p ↠ ◯q) ↠ ◯(p ↠ q))) := by
  pst impIntro
  pst laxElim q
  pst impElim (◯p)
  pst iden
  pst laxIntro at 1
  pst impIntro at 1
  pst iden at 1
  leave_open

#guard delayAtt.goals == [⟨[◯p ↠ ◯q], ◯p⟩]

/--
info: ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)   by impIntro
  ◯p ↠ ◯q ⊢ ◯(p ↠ q)   by laxElim q
    ◯p ↠ ◯q ⊢ ◯q   by impElim (◯p)
      ◯p ↠ ◯q ⊢ ◯p ↠ ◯q   by iden
      ? ◯p ↠ ◯q ⊢ ◯p
    ◯p ↠ ◯q, q ⊢ ◯(p ↠ q)   by laxIntro
      ◯p ↠ ◯q, q ⊢ p ↠ q   by impIntro
        ◯p ↠ ◯q, q, p ⊢ q   by iden
-/
#guard_msgs in
#eval IO.println delayAtt.render

-- The moves proposed at the goal left: `laxIntro`, and `laxElim q` again.
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst laxIntro
  [apply] pst laxElim q
-/
#guard_msgs in
example : Explore.Att sys true ⟨[◯p ↠ ◯q], ◯p⟩ := by
  pst
  leave_open

/-- **An attempt is a derived rule of `CirND`** (the library's map out of an
attempt, at `soundND`): from a derivation of the goal left open, a
derivation of the root. -/
def delayRule (d : CirND [◯p ↠ ◯q] (◯p)) : CirND [] ((◯p ↠ ◯q) ↠ ◯(p ↠ q)) :=
  Explore.Att.mapOut soundND delayAtt ⟨d, ⟨⟩⟩

/-- So the goal the attempt leaves has no derivation: the root has none. -/
theorem delay_goal_noDer : IsEmpty (CirND [◯p ↠ ◯q] (◯p)) :=
  ⟨fun d => (noDer_of_not_valid delay_not_valid).false (delayRule d)⟩

/-! ## 8. A derivation, walked: by the command, and as a tactic block

The offer of motions is off, so that a test pins the view alone; the fourth
test of the section has it on. -/

set_option walk.offer false

-- a motion to a line: the view after each line
/--
info: > ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)   by impIntro
    0: ◯p ∧ ◯q ⊢ ◯(p ∧ q)   by laxElim p   [closed]
  at the root: 1 premise; no open goals
---
info:   ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)   by impIntro
>   ◯p ∧ ◯q ⊢ ◯(p ∧ q)   by laxElim p
      0: ◯p ∧ ◯q ⊢ ◯p   by andElim1 (◯q)   [closed]
      1: ◯p ∧ ◯q, p ⊢ ◯(p ∧ q)   by laxElim q   [closed]
  at 0: 2 premises; no open goals
---
info:   ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)   by impIntro
    ◯p ∧ ◯q ⊢ ◯(p ∧ q)   by laxElim p
>     ◯p ∧ ◯q, p ⊢ ◯(p ∧ q)   by laxElim q
        0: ◯p ∧ ◯q, p ⊢ ◯q   by andElim2 (◯p)   [closed]
        1: ◯p ∧ ◯q, p, q ⊢ ◯(p ∧ q)   by laxIntro   [closed]
  at 0.1: 2 premises; no open goals
-/
#guard_msgs in
#walk derS
  down 0
  down 1

-- to a leaf, and across the two premises of `andIntro`
/--
info:   ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)   by impIntro
    ◯p ∧ ◯q ⊢ ◯(p ∧ q)   by laxElim p
      ◯p ∧ ◯q, p ⊢ ◯(p ∧ q)   by laxElim q
        ◯p ∧ ◯q, p, q ⊢ ◯(p ∧ q)   by laxIntro
          ◯p ∧ ◯q, p, q ⊢ p ∧ q   by andIntro
>           ◯p ∧ ◯q, p, q ⊢ q   by iden
  at 0.1.1.0.1: no premises; no open goals
-/
#guard_msgs in
#walk derS down 0, down 1, down 1, down 0, down 0, right

-- an attempt, to its open goal
/--
info:   ⊢ (◯p ↠ ◯q) ↠ ◯(p ↠ q)   by impIntro
    ◯p ↠ ◯q ⊢ ◯(p ↠ q)   by laxElim q
      ◯p ↠ ◯q ⊢ ◯q   by impElim (◯p)
>       ? ◯p ↠ ◯q ⊢ ◯p
  at 0.0.1: open goal 0; 1 open in all
-/
#guard_msgs in
#walk delayAtt goal 0

-- the motions that can be made from the position reached, offered to click
set_option walk.offer true in
/--
info:   ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)   by impIntro
>   ◯p ∧ ◯q ⊢ ◯(p ∧ q)   by laxElim p
      0: ◯p ∧ ◯q ⊢ ◯p   by andElim1 (◯q)   [closed]
      1: ◯p ∧ ◯q, p ⊢ ◯(p ∧ q)   by laxElim q   [closed]
  at 0: 2 premises; no open goals
---
info: Motions from here:
  [apply] down 0
  [apply] down 1
  [apply] up
  [apply] top
-/
#guard_msgs in
#walk derS down 0

-- as a tactic block: the goal after each line is the view there
/--
trace: ⊢ Walk derS
      ⊢ (◯p ∧ ◯q) ↠ ◯(p ∧ q)   by impIntro
        ◯p ∧ ◯q ⊢ ◯(p ∧ q)   by laxElim p
    >     ◯p ∧ ◯q, p ⊢ ◯(p ∧ q)   by laxElim q
            0: ◯p ∧ ◯q, p ⊢ ◯q   by andElim2 (◯p)   [closed]
            1: ◯p ∧ ◯q, p, q ⊢ ◯(p ∧ q)   by laxIntro   [closed]
      at 0.1: 2 premises; no open goals
-/
#guard_msgs in
example : Explore.Walk derS := by
  down 0
  down 1
  trace_state
  top

/-! ## The exercises of `Play/PST.lean`, by script

Each exercise as the file has it (the statement, the first query: the moves
offered at its first step are pinned), then its derivation as a script that
`derives` accepts, or where it stops. -/

set_option apply_move.tryThis false

-- 1. `◯R`
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], p ↠ ◯p⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[], p ↠ ◯p⟩ [⟨0, .impIntro⟩, ⟨0, .laxIntro⟩, ⟨0, .iden⟩]

-- 2. `◯M`
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯◯p ↠ ◯p⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[], ◯◯p ↠ ◯p⟩
  [⟨0, .impIntro⟩, ⟨0, .laxElim (◯p)⟩, ⟨0, .iden⟩, ⟨0, .iden⟩]

-- 3. `◯F`
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[], (p ↠ q) ↠ (◯p ↠ ◯q)⟩
  [⟨0, .impIntro⟩, ⟨0, .impIntro⟩, ⟨0, .laxElim p⟩, ⟨0, .iden⟩, ⟨0, .laxIntro⟩, ⟨0, .impElim p⟩,
   ⟨0, .iden⟩, ⟨0, .iden⟩]

-- 4. `◯S`
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (◯p ∧ ◯q) ↠ ◯(p ∧ q)⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[], (◯p ∧ ◯q) ↠ ◯(p ∧ q)⟩ scriptS

-- 5. Schema *orDist*
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst ax .orDist
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯(p ∨ q) ↠ (◯p ∨ ◯q)⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[], ◯(p ∨ q) ↠ (◯p ∨ ◯q)⟩ [⟨0, .ax .orDist⟩]

-- 6. `◯p ↠ ¬¬p`
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯p ↠ ((p ↠ ⊥) ↠ ⊥)⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[], ◯p ↠ ((p ↠ ⊥) ↠ ⊥)⟩
  [⟨0, .impIntro⟩, ⟨0, .impIntro⟩, ⟨0, .impElim (◯⊥)⟩, ⟨0, .ax .noFail⟩, ⟨0, .laxElim p⟩,
   ⟨0, .iden⟩, ⟨0, .laxIntro⟩, ⟨0, .impElim p⟩, ⟨0, .iden⟩, ⟨0, .iden⟩]

-- at the goal `⊥`, what the exercise's text says is offered
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst impElim p
  [apply] pst impElim (◯⊥)
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯p ↠ ((p ↠ ⊥) ↠ ⊥)⟩ := by
  pst impIntro
  pst impIntro
  pst
  all_goals leave_open

-- 7. `¬¬p ↠ p ⊢ ◯p ↠ p`
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[((p ↠ ⊥) ↠ ⊥) ↠ p], ◯p ↠ p⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[((p ↠ ⊥) ↠ ⊥) ↠ p], ◯p ↠ p⟩
  [⟨0, .impIntro⟩, ⟨0, .impElim ((p ↠ ⊥) ↠ ⊥)⟩, ⟨0, .iden⟩, ⟨0, .impIntro⟩, ⟨0, .impElim (◯⊥)⟩,
   ⟨0, .ax .noFail⟩, ⟨0, .laxElim p⟩, ⟨0, .iden⟩, ⟨0, .laxIntro⟩, ⟨0, .impElim p⟩, ⟨0, .iden⟩,
   ⟨0, .iden⟩]

-- 8. Schema *split*
/--
info: pst: at goal 0, 2 moves apply; no move is made. Try these:
  [apply] pst ax .split
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))⟩ := by
  pst
  all_goals leave_open

#guard Explore.derives sys ⟨[], (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))⟩ [⟨0, .ax .split⟩]

-- 9. Not a theorem (`splitBad_not_valid`), and not an instance of *split*:
-- `ax .split` is not offered, and is refused.
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true
    ⟨[], ((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))⟩ := by
  pst
  all_goals leave_open

/--
error: the move does not apply to goal 0: the goal is not an instance of split: it has the form, and the side condition fails (A ∨-free)
-/
#guard_msgs in
example : Explore.Att sys true
    ⟨[], ((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))⟩ := by
  pst ax .split

-- after `impIntro`: the two introductions of `∨`, and `orElim q r`, proposed
-- from the consequent of the hypothesis
/--
info: pst: at goal 0, 3 moves apply; no move is made. Try these:
  [apply] pst orIntro1
  [apply] pst orIntro2
  [apply] pst orElim q r
-/
#guard_msgs in
example : Explore.Att sys true
    ⟨[], ((q ∨ r) ↠ (q ∨ r)) ↠ (((q ∨ r) ↠ q) ∨ ((q ∨ r) ↠ r))⟩ := by
  pst impIntro
  pst
  all_goals leave_open

-- 10. Not a theorem (`somehowImp_not_valid`): `◯p ↠ p`.  The script stops at
-- `◯p ⊢ p`, where no move is proposed (section 3 has the query's error).
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], ◯p ↠ p⟩ := by
  pst
  all_goals leave_open

#guard (Explore.run sys ⟨[], ◯p ↠ p⟩ [⟨0, .impIntro⟩]).att.goals == [⟨[◯p], p⟩]
#guard (Explore.run sys ⟨[], ◯p ↠ p⟩ [⟨0, .impIntro⟩]).failed.isNone
#guard candidates ⟨[◯p], p⟩ == []
#guard !Explore.derives sys ⟨[], ◯p ↠ p⟩ [⟨0, .impIntro⟩]

-- 11. Not a theorem (`delay_not_valid`): `(◯p ↠ ◯q) ↠ ◯(p ↠ q)`.  The script of
-- `delayAtt` leaves `◯p ↠ ◯q ⊢ ◯p`, which has no derivation (`delay_goal_noDer`).
/--
info: pst: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pst impIntro
-/
#guard_msgs in
example : Explore.Att sys true ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩ := by
  pst
  all_goals leave_open

#guard delayAtt.script == [⟨0, .impIntro⟩, ⟨0, .laxElim q⟩, ⟨0, .impElim (◯p)⟩, ⟨0, .iden⟩,
  ⟨1, .laxIntro⟩, ⟨1, .impIntro⟩, ⟨1, .iden⟩]
#guard (Explore.run sys ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩ delayAtt.script).att.goals ==
  [⟨[◯p ↠ ◯q], ◯p⟩]
#guard !Explore.derives sys ⟨[], (◯p ↠ ◯q) ↠ ◯(p ↠ q)⟩ delayAtt.script

-- The last section of the file: the derivation of exercise 1, walked, with
-- the motions offered as the file has them.
set_option walk.offer true in
/--
info: > ⊢ p ↠ ◯p   by impIntro
    0: p ⊢ ◯p   by laxIntro   [closed]
  at the root: 1 premise; no open goals
---
info: Motions from here:
  [apply] down 0
-/
#guard_msgs in
#walk derR

set_option walk.offer true in
/--
info:   ⊢ p ↠ ◯p   by impIntro
>   p ⊢ ◯p   by laxIntro
      0: p ⊢ p   by iden   [closed]
  at 0: 1 premise; no open goals
---
info: Motions from here:
  [apply] down 0
  [apply] up
  [apply] top
-/
#guard_msgs in
#walk derR down 0

example : Explore.Walk derR := by
  down 0

set_option apply_move.tryThis true

/-! ## The tactics of the calculus

`modusPonens φ` and `introAll n` (`Explore.lean`) give scripts; each is
valid (PROVED there: no script it gives has a failing line).  `pst_mp φ`
(`ExploreTactic.lean`) makes the lines of `modusPonens φ` in the editor. -/

-- modus ponens from a hypothesis: the antecedent among the hypotheses, …
#guard modusPonens p ⟨[p, p ↠ q], q⟩ == some [⟨0, .impElim p⟩, ⟨0, .iden⟩, ⟨0, .iden⟩]
#guard Explore.derives sys ⟨[p, p ↠ q], q⟩ ((modusPonens p ⟨[p, p ↠ q], q⟩).getD [])
-- … or left as the goal, …
#guard modusPonens p ⟨[p ↠ q], q⟩ == some [⟨0, .impElim p⟩, ⟨0, .iden⟩]
#guard (Explore.run sys ⟨[p ↠ q], q⟩ ((modusPonens p ⟨[p ↠ q], q⟩).getD [])).att.goals ==
  [⟨[p ↠ q], p⟩]
-- … and no script where the implication is not a hypothesis.
#guard modusPonens p ⟨[p], q⟩ == none

-- the introductions that lose nothing
#guard introAll 5 (thm ((p ↠ q) ↠ (◯p ↠ ◯q))) == some [⟨0, .impIntro⟩, ⟨0, .impIntro⟩]
#guard introAll 5 (thm (p ↠ ((q ↠ p) ∧ (r ↠ r)))) ==
  some [⟨0, .impIntro⟩, ⟨0, .andIntro⟩, ⟨0, .impIntro⟩, ⟨1, .impIntro⟩]
#guard (Explore.run sys (thm (p ↠ ((q ↠ p) ∧ (r ↠ r))))
  ((introAll 5 (thm (p ↠ ((q ↠ p) ∧ (r ↠ r))))).getD [])).att.goals ==
  [⟨[q, p], p⟩, ⟨[r, p], r⟩]
-- at most `n` deep
#guard introAll 1 (thm ((p ↠ q) ↠ (◯p ↠ ◯q))) == some [⟨0, .impIntro⟩]

-- A script a tactic of the calculus gives, made in the editor.
example : Explore.Der sys ⟨[p, p ↠ q], q⟩ := by
  apply_script (modusPonens p ⟨[p, p ↠ q], q⟩).getD []

-- `pst_mp`: the same lines.
/-- `q` from `p ↠ q` and `p`. -/
def mpDer : Explore.Der sys ⟨[p, p ↠ q], q⟩ := by
  pst_mp p

#guard some mpDer.script == modusPonens p ⟨[p, p ↠ q], q⟩

-- with the antecedent left as the goal
/--
trace: ⊢ Att sys   p ↠ q ⊢ p
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p ↠ q], q⟩ := by
  pst_mp p
  trace_state
  leave_open

-- where the implication is not a hypothesis, the second line fails
/--
error: the move does not apply to goal 0: the goal is not among the hypotheses
-/
#guard_msgs in
example : Explore.Att sys true ⟨[p], q⟩ := by
  pst_mp p

-- `◯F` again, with `pst_mp`
example : Explore.Der sys (thm ((p ↠ q) ↠ (◯p ↠ ◯q))) := by
  pst impIntro
  pst impIntro
  pst laxElim p
  pst iden
  pst laxIntro
  pst_mp p

/-! ## The family, as `#rules` and `#slime` print it

The skill has these two commands stay in the file of the family, after it.
That file is `Statements.lean`, which this stage does not change; so they
are here, pinned: a change to a constructor of `CirND` or of `InstOf` shows
as a failure of this file.  The two controls show that `#slime` passes a
family with no computed index and warns of one that has one. -/

/-- A control for `#slime`: no computed index. -/
inductive CleanControl : List Nat → Prop where
  | nil : CleanControl []
  | cons {n : Nat} {ns : List Nat} (h : CleanControl ns) : CleanControl (n :: ns)

/-- A control for `#slime`: a computed index in a conclusion. -/
inductive SlimedControl : List Nat → Prop where
  | nil : SlimedControl []
  | app {ms ns : List Nat} (h₁ : SlimedControl ms) (h₂ : SlimedControl ns) :
      SlimedControl (ms ++ ns)

/--
info: PLLND.PST.CirND — 13 rules
iden
    ───────────
    CirND Γ φ
    if   φ ∈ Γ

falsoElim
    CirND Γ ⊥
    ───────────
    CirND Γ φ
    for  φ : PLLFormula

impIntro
    CirND (φ :: Γ) ψ
    ──────────────────
    CirND Γ (φ ↠ ψ)

impElim
    CirND Γ (φ ↠ ψ)      CirND Γ φ
    ────────────────────────────────
    CirND Γ ψ

andIntro
    CirND Γ φ      CirND Γ ψ
    ──────────────────────────
    CirND Γ (φ ∧ ψ)

andElim1
    CirND Γ (φ ∧ ψ)
    ─────────────────
    CirND Γ φ

andElim2
    CirND Γ (φ ∧ ψ)
    ─────────────────
    CirND Γ ψ

orIntro1
    CirND Γ φ
    ─────────────────
    CirND Γ (φ ∨ ψ)

orIntro2
    CirND Γ ψ
    ─────────────────
    CirND Γ (φ ∨ ψ)

orElim
    CirND Γ (φ ∨ ψ)      CirND (φ :: Γ) χ      CirND (ψ :: Γ) χ
    ─────────────────────────────────────────────────────────────
    CirND Γ χ

laxIntro
    CirND Γ φ
    ────────────
    CirND Γ ◯φ

laxElim
    CirND Γ ◯φ      CirND (φ :: Γ) ◯ψ
    ───────────────────────────────────
    CirND Γ ◯ψ

ax
    ───────────
    CirND Γ φ
    for  s : Schema
    if   InstOf s φ
-/
#guard_msgs in
#rules PLLND.PST.CirND

/--
info: PLLND.PST.InstOf — 7 rules
noFail
    ──────────────────────────────────
    InstOf Schema.noFail (◯⊥).notPLL

orDist
    ───────────────────────────────────────────
    InstOf Schema.orDist (◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ)
    for  φ : PLLFormula,  ψ : PLLFormula

split
    ───────────────────────────────────────────────────────
    InstOf Schema.split ((A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ))
    for  φ : PLLFormula,  ψ : PLLFormula
    if   OrFree A

linear
    ───────────────────────────────────────────────────
    InstOf Schema.linear (byCases' (α ↠ β) (β ↠ α) D)
    if   Flat α
         Flat β
         OrFree D

delay
    ─────────────────────────────────────────────────────────────
    InstOf Schema.delay (byCases' (◯α ↠ ◯β) ((◯α ↠ ◯β) ↠ ◯α) D)
    if   Flat α
         Flat β
         OrFree D

wait
    ────────────────────────────────────────────────
    InstOf Schema.wait (◯A ↠ byCases' A (std C) D)
    if   OrFree A
         OrFree C
         OrFree D

bounded
    ─────────────────────────────────────────
    InstOf Schema.bounded ((std C ↠ α) ↠ α)
    if   Flat α
         OrFree C
-/
#guard_msgs in
#rules PLLND.PST.InstOf

/--
info: PLLND.PST.ExploreTest.CleanControl — 1 indices, 2 constructors, 0 carrying green slime

  clean: nil, cons
---
warning: PLLND.PST.ExploreTest.SlimedControl — 1 indices, 2 constructors, 1 carrying green slime

  app
    index 1  ms ++ ns
              ↳ computed by  HAppend.hAppend

  clean: nil
-/
#guard_msgs in
#slime PLLND.PST.ExploreTest.CleanControl PLLND.PST.ExploreTest.SlimedControl

/--
info: PLLND.PST.CirND — 2 indices, 13 constructors, 0 carrying green slime

  clean: iden, falsoElim, impIntro, impElim, andIntro, andElim1, andElim2, orIntro1, orIntro2, orElim, laxIntro, laxElim, ax
---
info: PLLND.PST.InstOf — 2 indices, 7 constructors, 0 carrying green slime

  clean: noFail, orDist, split, linear, delay, wait, bounded
-/
#guard_msgs in
#slime PLLND.PST.CirND PLLND.PST.InstOf

end ExploreTest
end PST
end PLLND

/-! ## The axioms -/

#axioms_within PLLND.PST.inst_iff [propext, Quot.sound]
#axioms_within PLLND.PST.soundND [propext, Quot.sound]
#axioms_within PLLND.PST.derivation [propext, Quot.sound]
#axioms_within PLLND.PST.toDer [propext, Quot.sound]
#axioms_within PLLND.PST.famToDer [propext, Quot.sound]
#axioms_within PLLND.PST.mapOut_toDer [propext, Quot.sound]
#axioms_within PLLND.PST.toDer_mapOut [propext, Quot.sound]
#axioms_within PLLND.PST.CirND.moves_inj [propext, Quot.sound]
#axioms_within PLLND.PST.modusPonens_valid [propext, Quot.sound]
#axioms_within PLLND.PST.introAll_valid [propext, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.sByTree [propext, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.sByScript [propext, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.delayRule [propext, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.bad_tree_rejected [propext, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.short_tree_rejected [propext, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.bad_script_rejected [propext, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.short_script_rejected [propext, Quot.sound]

-- Section 3: the semantics of circuits is classical (`decide +kernel` adds no
-- axiom of its own).
#axioms_within PLLND.PST.ExploreTest.noDer_of_not_valid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.noDer_explorer [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.somehowImp_not_valid
  [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.delay_not_valid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.splitBad_not_valid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.ExploreTest.delay_goal_noDer [propext, Classical.choice, Quot.sound]

/-! ## Lean certify gates (R3, R2) -/

/-- info: R3 passes: the evaluation path of PLLND.PST.ExploreTest.treeCert is structural -/
#guard_msgs in
#certify_structural PLLND.PST.ExploreTest.treeCert

/-- info: R2 passes: the property of PLLND.PST.ExploreTest.treeCert mentions no budget -/
#guard_msgs in
#certify_statement PLLND.PST.ExploreTest.treeCert

-- For the script R3 passes with a note: the path reaches `Nat.repr`, in the
-- library's message for a failing line.
/--
info: R3 passes: the evaluation path of PLLND.PST.ExploreTest.scriptCert is structural
---
info: R3 note: the evaluation path of PLLND.PST.ExploreTest.scriptCert reaches 1 @[implemented_by] constant(s); under route := kernel the kernel reduces their reference definitions, so this is not an error:
• Nat.repr [Init.Data.Repr]: @[implemented_by]: the compiled code is not the definition
    via [PLLND.PST.ExploreTest.scriptCert,
 ProofTools.Explore.run,
 ProofTools.Explore.Att.run,
 ProofTools.Explore.Att.runFrom,
 ProofTools.Explore.Cursor.runFrom,
 ProofTools.Explore.Cursor.runFrom._f,
 ProofTools.Explore.Cursor.step,
 instToStringNat,
 Nat.repr]
-/
#guard_msgs in
#certify_structural PLLND.PST.ExploreTest.scriptCert

/-- info: R2 passes: the property of PLLND.PST.ExploreTest.scriptCert mentions no budget -/
#guard_msgs in
#certify_statement PLLND.PST.ExploreTest.scriptCert
