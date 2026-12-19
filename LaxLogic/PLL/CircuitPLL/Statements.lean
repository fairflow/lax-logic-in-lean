import LaxLogic.PLL.ND.NDCore
import LaxLogic.PLL.PST.StatementsSix
import ProofTools.Audit.FileBound

/-!
# Circuit-PLL: the `◯`-free fragment in the word semantics (statements)

2026-12-19 03:53 GMT.  Stage 5, task 5 of the campaign
`LaxLogic/PLL/PST/campaign/` (brief `brief-5-5.md`).  Statements only; the
proofs are in `LaxLogic/PLL/CircuitPLL/`, the notes in
`campaign/circuitpll-notes.md`.

**The logic.**  Fairtlough and Mendler, Propositional Lax Logic, I&C 137(1),
1997, §7.1: Circuit-PLL is the theory of the constraint models `M(I)` of
timing diagrams `I`, whose worlds are the Leibniz intervals of `I`; an atom
holds at an interval iff its signal is constant 1 there.  It is a different
logic from St (`StD`): there an atom is "stable from some time on".

**The word semantics.**  In the proof of their Proposition 7.3, F&M reduce
the `◯`-free fragment of Circuit-PLL to the following semantics, and the
definitions below transcribe it.  A *word* is a non-empty finite list of
*states*, a state a finite set of atoms; `u ⊑ w` iff `u` is a non-empty
factor (contiguous sublist) of `w`; an atom `p` holds at `w` iff `p` is in
every state of `w`; `∧`, `∨` pointwise; `⊥` never;

    w ⊨ M ↠ N   iff   for every non-empty factor u of w, u ⊨ M implies u ⊨ N

and `M` is valid iff it holds at every non-empty word.  **The reduction from
timing diagrams to words (that a `◯`-free formula is valid in Circuit-PLL iff
it is valid in this semantics) is F&M's argument; it is not mechanised
here.**  `CValid` is therefore the `◯`-free fragment of Circuit-PLL only
through F&M's reduction.

The clause for `◯` in `Holds` is a placeholder (false at every word): `◯`
is outside the fragment, and every statement below that quantifies over
formulas is restricted to `isIPL` formulas.

The goals, each to end PROVED, REFUTED or OPEN:

* **E1**, soundness of IPC: `IPCSound` (the library's `IPLND`) and
  `LaxIPLSound` (`LaxND` on `isIPL` formulas).
* **E2**, F&M's `◯`-free schemes: `GdJValid` (Gabbay and de Jongh),
  `ScottValid` (Scott's axiom), `NNAtomValid` (`¬¬p ↠ p` for atoms `p`).
* **E3**, *split* is not valid: `SplitFails` at the word `[{q}, {p}, {r}]`,
  and `SplitNotValid`.
* **E4**, not closed under substitution: `NNOrFails` at the word
  `[{p}, {q}]`, and `NotSubstClosed`.
* **E5**, incomparable with the `◯`-free fragment of St: `Incomparable`.
* **E6** (stretch), decidability: `ShortRefutation B` for a bound `B`, and
  `Decides f` for a Boolean function `f`, both to be given by definitions
  that use no choice (their axioms pinned, so that neither is a function
  chosen by `Classical.choice`).

Notation of the comments: `↠` implication, `¬A` is `A ↠ ⊥` (`notPLL`).
-/

open PLLFormula

namespace PLLND.CircuitPLL

/-! ## 1. The word semantics -/

/-- A state: a finite set of atoms, given as a list (only membership is used:
order and repetition do not matter). -/
abbrev State := List String

/-- A word: a finite list of states.  Validity quantifies over non-empty
words, and the order over non-empty factors. -/
abbrev Word := List State

/-- `Holds φ w`, written `w ⊨ φ` in the comments: truth of `φ` at the word `w`.
`u <:+: w` is `List.IsInfix`: `u` is a contiguous sublist (factor) of `w`.
The clause for `◯` is a placeholder (see the module docstring). -/
def Holds : PLLFormula → Word → Prop
  | .prop a, w => ∀ s ∈ w, a ∈ s
  | .falsePLL, _ => False
  | .and M N, w => Holds M w ∧ Holds N w
  | .or M N, w => Holds M w ∨ Holds N w
  | .ifThen M N, w => ∀ u : Word, u ≠ [] → u <:+: w → Holds M u → Holds N u
  | .somehow _, _ => False

/-- Validity: truth at every non-empty word. -/
def CValid (φ : PLLFormula) : Prop := ∀ w : Word, w ≠ [] → Holds φ w

/-! ## 2. The formulas -/

/-- The Gabbay and de Jongh formula (F&M's third scheme):

    ((L ↠ M ∨ N) ↠ M ∨ N) ∧ ((M ↠ L ∨ N) ↠ L ∨ N) ∧ ((N ↠ L ∨ M) ↠ L ∨ M)
      ↠ L ∨ M ∨ N -/
def gdj (L M N : PLLFormula) : PLLFormula :=
  .ifThen
    (.and (.ifThen (.ifThen L (.or M N)) (.or M N))
      (.and (.ifThen (.ifThen M (.or L N)) (.or L N))
        (.ifThen (.ifThen N (.or L M)) (.or L M))))
    (.or L (.or M N))

/-- Scott's axiom (F&M's fourth scheme):
`((¬¬M ↠ M) ↠ M ∨ ¬M) ↠ ¬M ∨ ¬¬M`. -/
def scott (M : PLLFormula) : PLLFormula :=
  .ifThen (.ifThen (.ifThen (notPLL (notPLL M)) M) (.or M (notPLL M)))
    (.or (notPLL M) (notPLL (notPLL M)))

/-- `¬¬p ↠ p` for an atom `p` (F&M's fifth scheme). -/
def nnAtom (p : String) : PLLFormula :=
  .ifThen (notPLL (notPLL (.prop p))) (.prop p)

/-- The instance of *split* `(¬p ↠ q ∨ r) ↠ (¬p ↠ q) ∨ (¬p ↠ r)`. -/
def splitPQR : PLLFormula :=
  .ifThen (.ifThen (notPLL (.prop "p")) (.or (.prop "q") (.prop "r")))
    (.or (.ifThen (notPLL (.prop "p")) (.prop "q"))
      (.ifThen (notPLL (.prop "p")) (.prop "r")))

/-- `¬¬(p ∨ q) ↠ p ∨ q`: the instance of `nnAtom "p"` under `p ↦ p ∨ q`. -/
def nnOr : PLLFormula :=
  .ifThen (notPLL (notPLL (.or (.prop "p") (.prop "q")))) (.or (.prop "p") (.prop "q"))

/-! ## 3. E1: soundness of IPC -/

/-- **E1.**  Every `◯`-free formula derivable in intuitionistic propositional
logic (`IPLND`, natural deduction) is valid. -/
def IPCSound : Prop := ∀ φ : PLLFormula, isIPL φ → IPLND [] φ → CValid φ

/-- **E1, with `LaxND`.**  Every `◯`-free formula derivable in PLL is valid. -/
def LaxIPLSound : Prop := ∀ φ : PLLFormula, isIPL φ → Nonempty (LaxND [] φ) → CValid φ

/-! ## 4. E2: F&M's `◯`-free schemes -/

/-- **E2, Gabbay and de Jongh.** -/
def GdJValid : Prop :=
  ∀ L M N : PLLFormula, isIPL L → isIPL M → isIPL N → CValid (gdj L M N)

/-- **E2, Scott's axiom.** -/
def ScottValid : Prop := ∀ M : PLLFormula, isIPL M → CValid (scott M)

/-- **E2, `¬¬p ↠ p` for atoms.** -/
def NNAtomValid : Prop := ∀ p : String, CValid (nnAtom p)

/-! ## 5. E3, E4: *split* and substitution -/

/-- **E3.**  *split* fails at the word `[{q}, {p}, {r}]`. -/
def SplitFails : Prop := ¬ Holds splitPQR [["q"], ["p"], ["r"]]

/-- **E3.**  *split* is not valid. -/
def SplitNotValid : Prop := ¬ CValid splitPQR

/-- **E4.**  `¬¬(p ∨ q) ↠ p ∨ q` fails at the word `[{p}, {q}]`. -/
def NNOrFails : Prop := ¬ Holds nnOr [["p"], ["q"]]

/-- **E4.**  Validity is not closed under substitution: `¬¬p ↠ p` is valid
and its instance `¬¬(p ∨ q) ↠ p ∨ q` is not. -/
def NotSubstClosed : Prop := CValid (nnAtom "p") ∧ ¬ CValid nnOr

/-! ## 6. E5: incomparable with the `◯`-free fragment of St -/

/-- **E5.**  `¬¬p ↠ p` is valid here and not derivable in St; the instance
of *split* is derivable in St and not valid here.  Both are `◯`-free. -/
def Incomparable : Prop :=
  (CValid (nnAtom "p") ∧ ¬ PST.StD ∅ (nnAtom "p")) ∧
    (PST.StD ∅ splitPQR ∧ ¬ CValid splitPQR)

/-! ## 7. E6 (stretch): decidability -/

/-- **E6, a bound.**  A `◯`-free formula that is not valid fails at a word of
length at most `B φ` whose states contain only atoms of `φ`.  `B` is to be a
definition that uses no choice (its axioms pinned). -/
def ShortRefutation (B : PLLFormula → Nat) : Prop :=
  ∀ φ : PLLFormula, isIPL φ → ¬ CValid φ →
    ∃ w : Word, w ≠ [] ∧ w.length ≤ B φ ∧ (∀ s ∈ w, ∀ a ∈ s, a ∈ Circuits.atoms φ) ∧
      ¬ Holds φ w

/-- **E6, the decision.**  `f` decides validity of `◯`-free formulas.  `f` is
to be a definition that uses no choice (its axioms pinned). -/
def Decides (f : PLLFormula → Bool) : Prop :=
  ∀ φ : PLLFormula, isIPL φ → (f φ = true ↔ CValid φ)

end PLLND.CircuitPLL

#axioms_within_file [propext, Classical.choice, Quot.sound]
