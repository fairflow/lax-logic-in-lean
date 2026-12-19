import LaxLogic.PLL.PST.Statements
import ProofTools.Audit.FileBound

/-!
# PST, stage 5, task 6: a calculus whose proofs compute bounds (statements)

2026-12-19 04:31 GMT.  Stage 5, task 6 of the campaign
`LaxLogic/PLL/PST/campaign/` (brief `brief-5-6.md`).  Statements only:
nothing here is proved.  The proofs are in `LaxLogic/PLL/PST/Bounds/`, the
notes in `campaign/bounds-notes.md`.

Source (data): M. Mendler, Logic J. IGPL 8(6), 2000, §2.2 (bounds, the order
`⊑`, Propositions 2.1 and 2.2, the elementary formulas) and §5 (the
conjecture: a proof system that computes worst-case bounds from calibrated
hypotheses `c₁ : φ₁, …, cₙ : φₙ`, intensionally sound and complete, at least
for elementary formulas).

Notation of the comments.  `|φ|` is `LSol φ`; `V ⊨ c : φ` is
`LSolves lit φ c V`; `V^t` is `shift V t`; `↠` implication; `¬A` is `A ↠ ⊥`;
`⊤` is `⊥ ↠ ⊥`.  A bound `c` of `φ` is *uniformly valid* (`UValid φ c`) if
`V ⊨ c : φ` for every reading of the atoms and every execution `V`.

## The goals

* **B0** `LePreorder`, `BoundMono`.  Mendler's order `⊑` (`Le`): `≤` on the
  delay of `◯`, pointwise on `∧` and on `↠` (on the values of the
  functions), the same tag and `⊑` on `∨`, trivial on atoms and `⊥`.  It is
  a preorder, and (Proposition 2.1, for one execution)

      c ⊑ d  →  V ⊨ c : φ  →  V ⊨ d : φ

* **B1** `ExtractSound`.  `extract d e`: from a `LaxND` derivation `d` of `φ`
  from `Γ` and bounds `e` of the members of `Γ` (`Env Γ`, one bound for each
  position of the list), a bound of `φ`.  `◯`-elimination adds the delays.
  A hypothesis `φ ∈ Γ` (the rule `iden` names a formula, not a position) is
  read at its first position in `Γ` (`look`).  Intensional soundness:

      V ⊨ eᵢ : φᵢ for every position i of Γ   →   V ⊨ extract d e : φ

* **B2** the designed cell `cell p q := ◯p ∧ ◯q ↠ ◯(p ∧ q)`, with
  `maxBound (s, t) := max s t`:
  - `CellMaxValid`: `maxBound` is uniformly valid;
  - `CellMaxLeast`: for `p ≠ q`, `maxBound ⊑ c` for every uniformly valid `c`;
    `CellMaxLeastFor`: the same for one reading that puts `p`, `q` on two
    signals;
  - `CellMaxLeastInjective`: the same for every *injective* reading.  This is
    the form the brief gives; it is expected REFUTED: an injective reading
    may read `p`, `q` as `a = 1`, `a = 0`, and then every bound is valid;
  - `CellExtractSum`: the standard derivation `cellND` extracts `s + t`;
  - `CellLaxNDAboveMax` (the stretch): no `LaxND` derivation of the cell
    extracts a bound `⊑ maxBound`.
  The second designed cell, Mendler's own: `MendlerNoMeet`, for `◯◯a` the
  valid bounds of one execution have no meet (Proposition 2.2 fails).

* **B3** realisers for the schemas `CAx`, without choice (`rz`), and
  extraction for the family `CirND` (`extractC`):
  - `RealiserSound`: `rz s φ` is uniformly valid for every instance `φ` of
    the schema `s` that is `Realisable`: all instances of *noFail*,
    *orDist*, *linear*, *wait*, *bounded*; the instances of *split* whose
    antecedent `A` is non-informative (`NonInf`); none of *delay*;
  - `ExtractCSound`: intensional soundness of `extractC` for derivations all
    of whose axioms are realisable (`AxOK`);
  - `SplitContinuousRealiser`: the instance
    `(◯a ↠ p ∨ q) ↠ (◯a ↠ p) ∨ (◯a ↠ q)` of *split* has a uniformly valid
    bound that is continuous (its tag is eventually constant along a
    pointwise convergent sequence of arguments).  Expected REFUTED: a
    choice-free definition is computable, hence continuous, so this instance
    has no realiser given by a definition without choice.
  *delay*: no realiser is given here; its status is in the notes.

* **B4** Mendler's conjecture, as far as it goes.  The calculus `BND`:
  `LaxND` with two rules,

      join   Γ ⊢ ◯φ,  Γ ⊢ ◯ψ   ⟹   Γ ⊢ ◯(φ ∧ ψ)      bound (max s t, (c, d))
      race   Γ ⊢ ◯φ,  Γ ⊢ ◯φ   ⟹   Γ ⊢ ◯φ            the bound of the earlier

  - `BNDSound`: intensional soundness of `bext`;
  - the fragment, fixed before any proof: `horn Ps Q`, the formula
    `◯P₁ ↠ (◯P₂ ↠ … ↠ (◯Pₙ ↠ ◯Q))` for lists of atoms `Pᵢ`, `Q`, each read
    as a conjunction (`conjA`, the empty list `⊤`), the `Pᵢ` pairwise
    distinct.  `HornComplete`: for every uniformly valid bound `c` of
    `horn Ps Q`, a `BND` derivation whose extracted bound is `⊑ c`;
  - Mendler's elementary formulas, read from his prose and Proposition 2.2
    (`Elementary`; the grammar in the preprint is damaged):

        χ ::= p | ⊥ | χ ∧ χ | φ ↠ χ                (non-informative, `NonInf`)
        ψ ::= p | ⊥ | ψ ∧ ψ | φ ↠ ψ | ◯χ           (elementary)

    with `φ` arbitrary.  `ElementaryComplete`: the statement of
    `HornComplete` for every elementary formula.  Expected REFUTED by the
    third designed cell `predCell := ◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)`, whose least
    uniformly valid bound is `s ↦ s - 1` (`PredCellValid`,
    `PredCellLeast`): one step before `a` is stable, the body already holds.
-/

open PLLFormula

namespace PLLND.PST.Bounds
open PLLND.Circuits

/-! ## 0. Bounds: a default, uniform validity, the order -/

/-- A bound of every formula, chosen without choice: delay `0`, left
disjuncts, constant functions. -/
def dflt : (φ : PLLFormula) → LSol φ
  | .prop _ => ()
  | .falsePLL => ()
  | .and φ ψ => (dflt φ, dflt ψ)
  | .or φ _ => Sum.inl (dflt φ)
  | .ifThen _ ψ => fun _ => dflt ψ
  | .somehow φ => (0, dflt φ)

/-- `c` is uniformly valid for `φ`: `V ⊨ c : φ` under every reading of the
atoms, for every execution. -/
def UValid (φ : PLLFormula) (c : LSol φ) : Prop :=
  ∀ (S : Type) (lit : Reading S) (V : Exec S), LSolves lit φ c V

/-- **Mendler's order** `c ⊑ d` (`c` is tighter than `d`). -/
def Le : (φ : PLLFormula) → LSol φ → LSol φ → Prop
  | .prop _, _, _ => True
  | .falsePLL, _, _ => True
  | .and φ ψ, c, d => Le φ c.1 d.1 ∧ Le ψ c.2 d.2
  | .or φ _, Sum.inl c, Sum.inl d => Le φ c d
  | .or _ ψ, Sum.inr c, Sum.inr d => Le ψ c d
  | .or _ _, Sum.inl _, Sum.inr _ => False
  | .or _ _, Sum.inr _, Sum.inl _ => False
  | .ifThen _ ψ, f, g => ∀ c, Le ψ (f c) (g c)
  | .somehow φ, c, d => c.1 ≤ d.1 ∧ Le φ c.2 d.2

/-- Non-informative formulas (Mendler): `|χ|` has one element up to the
values of functions. -/
def NonInf : PLLFormula → Prop
  | .prop _ => True
  | .falsePLL => True
  | .and φ ψ => NonInf φ ∧ NonInf ψ
  | .or _ _ => False
  | .ifThen _ ψ => NonInf ψ
  | .somehow _ => False

/-- Mendler's elementary formulas, as read here: `◯` only over a
non-informative body, the antecedents of implications arbitrary. -/
def Elementary : PLLFormula → Prop
  | .prop _ => True
  | .falsePLL => True
  | .and φ ψ => Elementary φ ∧ Elementary ψ
  | .or _ _ => False
  | .ifThen _ ψ => Elementary ψ
  | .somehow χ => NonInf χ

/-! ## 1. B0: the order -/

/-- **B0**, the order is a preorder. -/
def LePreorder : Prop :=
  ∀ (φ : PLLFormula) (c d e : LSol φ), Le φ c c ∧ (Le φ c d → Le φ d e → Le φ c e)

/-- **B0**, Mendler's Proposition 2.1 for one execution: a looser bound
serves wherever a tighter one does. -/
def BoundMono : Prop :=
  ∀ (S : Type) (lit : Reading S) (φ : PLLFormula) (c d : LSol φ) (V : Exec S),
    Le φ c d → LSolves lit φ c V → LSolves lit φ d V

/-! ## 2. B1: extraction from `LaxND` -/

/-- Bounds for the hypotheses, one for each position of the list. -/
def Env : List PLLFormula → Type
  | [] => Unit
  | φ :: Γ => LSol φ × Env Γ

/-- The bound of a hypothesis, read at its first position. -/
def look : (Γ : List PLLFormula) → (φ : PLLFormula) → φ ∈ Γ → Env Γ → LSol φ
  | [], _, h, _ => absurd h List.not_mem_nil
  | ψ :: Γ, φ, h, e =>
      if hψ : ψ = φ then hψ ▸ e.1
      else look Γ φ ((List.mem_cons.1 h).resolve_left fun h' => hψ h'.symm) e.2

/-- Every hypothesis holds at `V` with its bound. -/
def Holds {S : Type} (lit : Reading S) : (Γ : List PLLFormula) → Env Γ → Exec S → Prop
  | [], _, _ => True
  | φ :: Γ, e, V => LSolves lit φ e.1 V ∧ Holds lit Γ e.2 V

/-- **Extraction** from natural deduction for PLL.  `laxElim` adds delays. -/
def extract : {Γ : List PLLFormula} → {φ : PLLFormula} → LaxND Γ φ → Env Γ → LSol φ
  | Γ, φ, .iden h, e => look Γ φ h e
  | _, φ, .falsoElim _ _, _ => dflt φ
  | _, _, .impIntro p, e => fun c => extract p (c, e)
  | _, _, .impElim p₁ p₂, e => extract p₁ e (extract p₂ e)
  | _, _, .andIntro p₁ p₂, e => (extract p₁ e, extract p₂ e)
  | _, _, .andElim1 p, e => (extract p e).1
  | _, _, .andElim2 p, e => (extract p e).2
  | _, _, .orIntro1 p, e => Sum.inl (extract p e)
  | _, _, .orIntro2 p, e => Sum.inr (extract p e)
  | _, _, @LaxND.orElim _ φ ψ _ p₀ p₁ p₂, e =>
      match (extract p₀ e : LSol φ ⊕ LSol ψ) with
      | Sum.inl c => extract p₁ (c, e)
      | Sum.inr d => extract p₂ (d, e)
  | _, _, .laxIntro p, e => (0, extract p e)
  | _, _, .laxElim p₁ p₂, e =>
      ((extract p₁ e).1 + (extract p₂ ((extract p₁ e).2, e)).1,
        (extract p₂ ((extract p₁ e).2, e)).2)

/-- **B1**, intensional soundness of extraction. -/
def ExtractSound : Prop :=
  ∀ (S : Type) (lit : Reading S) (Γ : List PLLFormula) (φ : PLLFormula) (d : LaxND Γ φ)
    (e : Env Γ) (V : Exec S), Holds lit Γ e V → LSolves lit φ (extract d e) V

/-! ## 3. B2: the cell `◯p ∧ ◯q ↠ ◯(p ∧ q)`, and Mendler's `◯◯a` -/

/-- `◯p ∧ ◯q ↠ ◯(p ∧ q)`. -/
def cell (p q : String) : PLLFormula :=
  .ifThen (.and (.somehow (.prop p)) (.somehow (.prop q))) (.somehow (.and (.prop p) (.prop q)))

/-- The bound `(s, t) ↦ max s t`. -/
def maxBound (p q : String) : LSol (cell p q) := fun x => (max x.1.1 x.2.1, ((), ()))

/-- The standard derivation: eliminate `◯p`, then `◯q`, then introduce. -/
def cellND (p q : String) : LaxND [] (cell p q) :=
  .impIntro <| .laxElim (.andElim1 (.iden (List.mem_singleton_self _))) <|
    .laxElim (.andElim2 (.iden (List.mem_cons_of_mem _ (List.mem_singleton_self _)))) <|
      .laxIntro (.andIntro (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (.iden (List.mem_cons_self ..)))

/-- **B2**, `max` is uniformly valid. -/
def CellMaxValid : Prop := ∀ p q : String, UValid (cell p q) (maxBound p q)

/-- **B2**, `max` is below every uniformly valid bound, for two atoms. -/
def CellMaxLeast : Prop :=
  ∀ p q : String, p ≠ q → ∀ c, UValid (cell p q) c → Le (cell p q) (maxBound p q) c

/-- **B2**, the same for one reading that puts `p` and `q` on two signals. -/
def CellMaxLeastFor : Prop :=
  ∀ (S : Type) (lit : Reading S) (p q : String), (lit p).1 ≠ (lit q).1 →
    ∀ c, (∀ V : Exec S, LSolves lit (cell p q) c V) → Le (cell p q) (maxBound p q) c

/-- **B2**, the form of the brief: for every injective reading.  Expected
REFUTED. -/
def CellMaxLeastInjective : Prop :=
  ∀ (S : Type) (lit : Reading S), Function.Injective lit → ∀ p q : String, p ≠ q →
    ∀ c, (∀ V : Exec S, LSolves lit (cell p q) c V) → Le (cell p q) (maxBound p q) c

/-- **B2**, the standard derivation extracts the sum of the delays. -/
def CellExtractSum : Prop :=
  ∀ (p q : String) (s t : Nat), (extract (cellND p q) () ((s, ()), (t, ()))).1 = s + t

/-- **B2**, stretch: no derivation in `LaxND` extracts a bound `⊑ max`
(intensional incompleteness of `LaxND`). -/
def CellLaxNDAboveMax : Prop :=
  ∀ p q : String, p ≠ q → ∀ d : LaxND [] (cell p q),
    ¬ Le (cell p q) (extract d ()) (maxBound p q)

/-- `◯◯a`. -/
def circCirc (a : String) : PLLFormula := .somehow (.somehow (.prop a))

/-- **B2**, Mendler's cell: for one execution, `◯◯a` has the valid bounds
`(0, 10)` and `(10, 0)` and no valid bound below both (Proposition 2.2 fails
for `◯◯a`). -/
def MendlerNoMeet : Prop :=
  ∃ (S : Type) (lit : Reading S) (V : Exec S),
    LSolves lit (circCirc "a") (0, (10, ())) V ∧ LSolves lit (circCirc "a") (10, (0, ())) V ∧
    ∀ c, Le (circCirc "a") c (0, (10, ())) → Le (circCirc "a") c (10, (0, ())) →
      ¬ LSolves lit (circCirc "a") c V

/-! ## 4. B3: realisers for the schemas, and extraction for `CirND` -/

/-- A bound of `φ` read as a bound of `ψ` along the common shape (and back);
the identity when `φ = ψ`.  Used only where the shapes agree. -/
def cv : (φ ψ : PLLFormula) → (LSol φ → LSol ψ) × (LSol ψ → LSol φ)
  | .and a b, .and a' b' =>
      (fun c => ((cv a a').1 c.1, (cv b b').1 c.2), fun c => ((cv a a').2 c.1, (cv b b').2 c.2))
  | .or a b, .or a' b' =>
      (fun c => Sum.map (cv a a').1 (cv b b').1 c, fun c => Sum.map (cv a a').2 (cv b b').2 c)
  | .ifThen a b, .ifThen a' b' =>
      (fun f x => (cv b b').1 (f ((cv a a').2 x)), fun f x => (cv b b').2 (f ((cv a a').1 x)))
  | .somehow a, .somehow a' =>
      (fun c => (c.1, (cv a a').1 c.2), fun c => (c.1, (cv a a').2 c.2))
  | φ, ψ => (fun _ => dflt ψ, fun _ => dflt φ)

/-- The join of two bounds: `max` of delays, pointwise elsewhere (an upper
bound in `⊑` for `∨`-free formulas). -/
def join : (φ : PLLFormula) → LSol φ → LSol φ → LSol φ
  | .and a b, c, d => (join a c.1 d.1, join b c.2 d.2)
  | .ifThen _ b, f, g => fun x => join b (f x) (g x)
  | .somehow a, c, d => (max c.1 d.1, join a c.2 d.2)
  | _, c, _ => c

/-- Add `n` to the outer delays of a bound. -/
def delayBy (n : Nat) : (φ : PLLFormula) → LSol φ → LSol φ
  | .and a b, c => (delayBy n a c.1, delayBy n b c.2)
  | .ifThen _ b, f => fun x => delayBy n b (f x)
  | .somehow _, c => (n + c.1, c.2)
  | _, c => c

/-- *orDist*: move the delay inside the tag. -/
def rzOrDist : (φ : PLLFormula) → LSol φ
  | .ifThen (.somehow (.or a b)) (.or (.somehow a') (.somehow b')) => fun x =>
      match (x.2 : LSol a ⊕ LSol b) with
      | Sum.inl c => Sum.inl (x.1, (cv a a').1 c)
      | Sum.inr d => Sum.inr (x.1, (cv b b').1 d)
  | φ => dflt φ

/-- *split*: the side the argument takes at the default bound of `A`. -/
def rzSplit : (φ : PLLFormula) → LSol φ
  | .ifThen (.ifThen A (.or a b)) (.or (.ifThen _ a') (.ifThen _ b')) => fun F =>
      match (F (dflt A) : LSol a ⊕ LSol b) with
      | Sum.inl c => Sum.inl fun _ => (cv a a').1 c
      | Sum.inr d => Sum.inr fun _ => (cv b b').1 d
  | φ => dflt φ

/-- *linear*: the join of both cases, each at the default bound. -/
def rzLinear : (φ : PLLFormula) → LSol φ
  | .ifThen (.ifThen X D₁) (.ifThen (.ifThen Y D₂) D₃) => fun f g =>
      join D₃ ((cv D₁ D₃).1 (f (dflt X))) ((cv D₂ D₃).1 (g (dflt Y)))
  | φ => dflt φ

/-- *wait*: the first case, delayed by the delay of `◯A`. -/
def rzWait : (φ : PLLFormula) → LSol φ
  | .ifThen (.somehow A) (.ifThen (.ifThen A' D₁) (.ifThen _ D₃)) => fun x f _ =>
      delayBy x.1 D₃ ((cv D₁ D₃).1 (f ((cv A A').1 x.2)))
  | φ => dflt φ

/-- **The realisers**, without choice.  *noFail* and *bounded* have
non-informative conclusions; *delay* gets no realiser. -/
def rz : Schema → (φ : PLLFormula) → LSol φ
  | .noFail, φ => dflt φ
  | .orDist, φ => rzOrDist φ
  | .split, φ => rzSplit φ
  | .linear, φ => rzLinear φ
  | .delay, φ => dflt φ
  | .wait, φ => rzWait φ
  | .bounded, φ => dflt φ

/-- The antecedent `A` of an instance of *split*. -/
def splitAnte : PLLFormula → PLLFormula
  | .ifThen (.ifThen A _) _ => A
  | _ => .falsePLL

/-- The instances for which `rz` is claimed. -/
def Realisable : Schema → PLLFormula → Prop
  | .delay, _ => False
  | .split, φ => NonInf (splitAnte φ)
  | _, _ => True

/-- **B3**, the realisers are uniformly valid. -/
def RealiserSound : Prop :=
  ∀ (s : Schema) (φ : PLLFormula), InstOf s φ → Realisable s φ → UValid φ (rz s φ)

/-- **Extraction** from the family `CirND`: as `extract`, and `rz` for an
axiom. -/
def extractC : {Γ : List PLLFormula} → {φ : PLLFormula} → CirND Γ φ → Env Γ → LSol φ
  | Γ, φ, .iden h, e => look Γ φ h e
  | _, φ, .falsoElim _ _, _ => dflt φ
  | _, _, .impIntro p, e => fun c => extractC p (c, e)
  | _, _, .impElim p₁ p₂, e => extractC p₁ e (extractC p₂ e)
  | _, _, .andIntro p₁ p₂, e => (extractC p₁ e, extractC p₂ e)
  | _, _, .andElim1 p, e => (extractC p e).1
  | _, _, .andElim2 p, e => (extractC p e).2
  | _, _, .orIntro1 p, e => Sum.inl (extractC p e)
  | _, _, .orIntro2 p, e => Sum.inr (extractC p e)
  | _, _, @CirND.orElim _ φ ψ _ p₀ p₁ p₂, e =>
      match (extractC p₀ e : LSol φ ⊕ LSol ψ) with
      | Sum.inl c => extractC p₁ (c, e)
      | Sum.inr d => extractC p₂ (d, e)
  | _, _, .laxIntro p, e => (0, extractC p e)
  | _, _, .laxElim p₁ p₂, e =>
      ((extractC p₁ e).1 + (extractC p₂ ((extractC p₁ e).2, e)).1,
        (extractC p₂ ((extractC p₁ e).2, e)).2)
  | _, φ, .ax s _, _ => rz s φ

/-- Every axiom of the derivation is realisable. -/
def AxOK : {Γ : List PLLFormula} → {φ : PLLFormula} → CirND Γ φ → Prop
  | _, _, .iden _ => True
  | _, _, .falsoElim _ p => AxOK p
  | _, _, .impIntro p => AxOK p
  | _, _, .impElim p₁ p₂ => AxOK p₁ ∧ AxOK p₂
  | _, _, .andIntro p₁ p₂ => AxOK p₁ ∧ AxOK p₂
  | _, _, .andElim1 p => AxOK p
  | _, _, .andElim2 p => AxOK p
  | _, _, .orIntro1 p => AxOK p
  | _, _, .orIntro2 p => AxOK p
  | _, _, .orElim p₀ p₁ p₂ => AxOK p₀ ∧ AxOK p₁ ∧ AxOK p₂
  | _, _, .laxIntro p => AxOK p
  | _, _, .laxElim p₁ p₂ => AxOK p₁ ∧ AxOK p₂
  | _, φ, .ax s _ => Realisable s φ

/-- **B3**, intensional soundness of extraction for `CirND`, when every axiom
used is realisable. -/
def ExtractCSound : Prop :=
  ∀ (S : Type) (lit : Reading S) (Γ : List PLLFormula) (φ : PLLFormula) (d : CirND Γ φ),
    AxOK d → ∀ (e : Env Γ) (V : Exec S), Holds lit Γ e V → LSolves lit φ (extractC d e) V

/-- `◯a ↠ p ∨ q`. -/
def splitArg : PLLFormula := .ifThen (.somehow (.prop "a")) (.or (.prop "p") (.prop "q"))

/-- The instance `(◯a ↠ p ∨ q) ↠ (◯a ↠ p) ∨ (◯a ↠ q)` of *split*. -/
def splitCell : PLLFormula :=
  .ifThen splitArg
    (.or (.ifThen (.somehow (.prop "a")) (.prop "p")) (.ifThen (.somehow (.prop "a")) (.prop "q")))

/-- **B3**: `splitCell` has a uniformly valid bound whose tag is continuous
for pointwise convergence of the argument.  Expected REFUTED. -/
def SplitContinuousRealiser : Prop :=
  ∃ r : LSol splitCell, UValid splitCell r ∧
    ∀ (F : Nat → LSol splitArg) (F' : LSol splitArg),
      (∀ x, ∃ N₀, ∀ N, N₀ ≤ N → F N x = F' x) →
        ∃ N₀, ∀ N, N₀ ≤ N → Sum.isLeft (r (F N)) = Sum.isLeft (r F')

/-! ## 5. B4: the calculus `BND`, the fragment, and Mendler's conjecture -/

/-- **The calculus**: natural deduction for PLL with *join* and *race*. -/
inductive BND : List PLLFormula → PLLFormula → Type
  | iden {Γ : List PLLFormula} {φ : PLLFormula} (h : φ ∈ Γ) : BND Γ φ
  | falsoElim {Γ : List PLLFormula} (φ : PLLFormula) (p : BND Γ .falsePLL) : BND Γ φ
  | impIntro {Γ : List PLLFormula} {φ ψ : PLLFormula} (p : BND (φ :: Γ) ψ) :
      BND Γ (.ifThen φ ψ)
  | impElim {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p₁ : BND Γ (.ifThen φ ψ)) (p₂ : BND Γ φ) : BND Γ ψ
  | andIntro {Γ : List PLLFormula} {φ ψ : PLLFormula} (p₁ : BND Γ φ) (p₂ : BND Γ ψ) :
      BND Γ (.and φ ψ)
  | andElim1 {Γ : List PLLFormula} {φ ψ : PLLFormula} (p : BND Γ (.and φ ψ)) : BND Γ φ
  | andElim2 {Γ : List PLLFormula} {φ ψ : PLLFormula} (p : BND Γ (.and φ ψ)) : BND Γ ψ
  | orIntro1 {Γ : List PLLFormula} {φ ψ : PLLFormula} (p : BND Γ φ) : BND Γ (.or φ ψ)
  | orIntro2 {Γ : List PLLFormula} {φ ψ : PLLFormula} (p : BND Γ ψ) : BND Γ (.or φ ψ)
  | orElim {Γ : List PLLFormula} {φ ψ χ : PLLFormula} (p₀ : BND Γ (.or φ ψ))
      (p₁ : BND (φ :: Γ) χ) (p₂ : BND (ψ :: Γ) χ) : BND Γ χ
  | laxIntro {Γ : List PLLFormula} {φ : PLLFormula} (p : BND Γ φ) : BND Γ (.somehow φ)
  | laxElim {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p₁ : BND Γ (.somehow φ)) (p₂ : BND (φ :: Γ) (.somehow ψ)) : BND Γ (.somehow ψ)
  | join {Γ : List PLLFormula} {φ ψ : PLLFormula}
      (p₁ : BND Γ (.somehow φ)) (p₂ : BND Γ (.somehow ψ)) : BND Γ (.somehow (.and φ ψ))
  | race {Γ : List PLLFormula} {φ : PLLFormula} (p₁ p₂ : BND Γ (.somehow φ)) :
      BND Γ (.somehow φ)

/-- Extraction for `BND`: *join* takes `max`, *race* the earlier bound (the
first on a tie). -/
def bext : {Γ : List PLLFormula} → {φ : PLLFormula} → BND Γ φ → Env Γ → LSol φ
  | Γ, φ, .iden h, e => look Γ φ h e
  | _, φ, .falsoElim _ _, _ => dflt φ
  | _, _, .impIntro p, e => fun c => bext p (c, e)
  | _, _, .impElim p₁ p₂, e => bext p₁ e (bext p₂ e)
  | _, _, .andIntro p₁ p₂, e => (bext p₁ e, bext p₂ e)
  | _, _, .andElim1 p, e => (bext p e).1
  | _, _, .andElim2 p, e => (bext p e).2
  | _, _, .orIntro1 p, e => Sum.inl (bext p e)
  | _, _, .orIntro2 p, e => Sum.inr (bext p e)
  | _, _, @BND.orElim _ φ ψ _ p₀ p₁ p₂, e =>
      match (bext p₀ e : LSol φ ⊕ LSol ψ) with
      | Sum.inl c => bext p₁ (c, e)
      | Sum.inr d => bext p₂ (d, e)
  | _, _, .laxIntro p, e => (0, bext p e)
  | _, _, .laxElim p₁ p₂, e =>
      ((bext p₁ e).1 + (bext p₂ ((bext p₁ e).2, e)).1, (bext p₂ ((bext p₁ e).2, e)).2)
  | _, _, .join p₁ p₂, e => (max (bext p₁ e).1 (bext p₂ e).1, ((bext p₁ e).2, (bext p₂ e).2))
  | _, _, .race p₁ p₂, e => if (bext p₁ e).1 ≤ (bext p₂ e).1 then bext p₁ e else bext p₂ e

/-- **B4**, intensional soundness of `BND`. -/
def BNDSound : Prop :=
  ∀ (S : Type) (lit : Reading S) (Γ : List PLLFormula) (φ : PLLFormula) (d : BND Γ φ)
    (e : Env Γ) (V : Exec S), Holds lit Γ e V → LSolves lit φ (bext d e) V

/-- `⊤ := ⊥ ↠ ⊥`. -/
def top : PLLFormula := .ifThen .falsePLL .falsePLL

/-- A list of atoms as a conjunction; the empty list is `⊤`. -/
def conjA : List String → PLLFormula
  | [] => top
  | [q] => .prop q
  | q :: qs => .and (.prop q) (conjA qs)

/-- `◯P₁ ↠ (◯P₂ ↠ … ↠ C)`. -/
def hornF : List (List String) → PLLFormula → PLLFormula
  | [], C => C
  | P :: Ps, C => .ifThen (.somehow (conjA P)) (hornF Ps C)

/-- **The fragment**: `◯P₁ ↠ … ↠ ◯Pₙ ↠ ◯Q`. -/
def horn (Ps : List (List String)) (Q : List String) : PLLFormula :=
  hornF Ps (.somehow (conjA Q))

/-- **B4**, intensional completeness of `BND` on the fragment (hypotheses
pairwise distinct). -/
def HornComplete : Prop :=
  ∀ (Ps : List (List String)) (Q : List String), Ps.Nodup →
    ∀ c, UValid (horn Ps Q) c → ∃ d : BND [] (horn Ps Q), Le (horn Ps Q) (bext d ()) c

/-- **B4**, intensional completeness of `BND` on Mendler's elementary
formulas.  Expected REFUTED. -/
def ElementaryComplete : Prop :=
  ∀ ψ : PLLFormula, Elementary ψ →
    ∀ c, UValid ψ c → ∃ d : BND [] ψ, Le ψ (bext d ()) c

/-- `((b ↠ a) ↠ b) ↠ b`. -/
def peirceBA : PLLFormula :=
  .ifThen (.ifThen (.ifThen (.prop "b") (.prop "a")) (.prop "b")) (.prop "b")

/-- The third designed cell, `◯a ↠ ◯(((b ↠ a) ↠ b) ↠ b)`; it is elementary. -/
def predCell : PLLFormula := .ifThen (.somehow (.prop "a")) (.somehow peirceBA)

/-- The bound `s ↦ s - 1`. -/
def predBound : LSol predCell := fun x => (x.1 - 1, dflt peirceBA)

/-- **B4**, `s ↦ s - 1` is uniformly valid for `predCell`. -/
def PredCellValid : Prop := UValid predCell predBound

/-- **B4**, and it is the least. -/
def PredCellLeast : Prop := ∀ c, UValid predCell c → Le predCell predBound c

end PLLND.PST.Bounds

#axioms_within_file [propext, Quot.sound]
