import LaxLogic.PLL.PST.Statements
import ProofTools.Explore.Certify
import ProofTools.Explore.Tac
import ProofTools.Audit.FileBound

/-!
# The calculus `CirND` as a proof system of `ProofTools.Explore`

2026-12-18.  Stage 1 (Adopt) of the PST campaign.  The family of rules is
`CirND` of `Statements.lean`: natural deduction for PLL with one more rule,
`ax`, for an instance of one of the seven schemas (`Schema`, `InstOf`).
Nothing of it is changed here.  The proof explorer of `proof-tools` asks an
instance for a type of judgments, a type of moves and one function:

    sys.Judg = CirJ          a list of hypotheses and a conclusion,  Γ ⊢ φ
    sys.Move = Move          the thirteen rules, each named by the formulas
                             the goal does not give
    sys.step m j             the premises of the rule at `j`, or why it does
                             not apply

A move is a constructor of `CirND` without its subderivations.  The rules
that end in a formula of one shape (`impIntro`, `andIntro`, `orIntro1`,
`orIntro2`, `laxIntro`, `laxElim`) ask that the goal have it; `iden` asks
that the goal be among the hypotheses; `ax s` asks that the goal be an
instance of the schema `s`, by a Boolean test (`Schema.inst`); the other
five always apply.

**The statements** (PROVED here, within `[propext, Quot.sound]`):

    orFreeB φ = true ↔ OrFree φ                                   (orFreeB_iff)
    isIPLB φ = true ↔ isIPL φ                                     (isIPLB_iff)
    flatB φ = true ↔ Flat φ                                       (flatB_iff)
    s.inst χ = true ↔ InstOf s χ                                  (inst_iff)
    CirND Γ φ → Nonempty (Der sys ⟨Γ, φ⟩)                         (famToDer, S2)
    Der.mapOut soundND (toDer d) = d          for d : CirND Γ φ   (mapOut_toDer)
    toDer (Der.mapOut soundND d) = d          for d : Der sys j   (toDer_mapOut)
    d.moves = d'.moves → d = d'           for d d' : CirND Γ φ    (CirND.moves_inj)
    (modusPonens φ).Valid,  (introAll n).Valid       (modusPonens_valid, introAll_valid)

and the definitions, with the family into `Type`:

    soundND : sys.SoundT CirJ.ND                                  (S1)
            = ∀ m j ps, sys.step m j = .ok ps → Each CirJ.ND ps → CirJ.ND j
    derivation : Der sys j → CirND j.hyps j.concl  the map out
    toDer      : CirND Γ φ → Der sys ⟨Γ, φ⟩        a rule a node

where `CirJ.ND j` is `CirND j.hyps j.concl`.  So a derivation of the
explorer and a derivation of the family are the same thing, each computed
from the other, with both round trips.

`modusPonens φ` and `introAll n` are two tactics of the calculus
(`Explore.Tac`): programs that give a script.

What the library then gives the calculus with no further proof: scripts and
`run`, the certifier whose certificate is a script and the one whose
certificate is a tree of moves, the combinators on tactics, and the tactic
`apply_move` (`ExploreTactic.lean` declares the alias `pst` and what the
editor needs).
-/

open PLLFormula ProofTools

namespace PLLND
namespace PST

open PLLND.Circuits

/-! ## The side conditions of the schemas, as Booleans -/

/-- `OrFree`, as a Boolean: no `∨`. -/
def orFreeB : PLLFormula → Bool
  | .prop _ => true
  | .falsePLL => true
  | .and φ ψ => orFreeB φ && orFreeB ψ
  | .or _ _ => false
  | .ifThen φ ψ => orFreeB φ && orFreeB ψ
  | .somehow φ => orFreeB φ

/-- `isIPL`, as a Boolean: no `◯`. -/
def isIPLB : PLLFormula → Bool
  | .prop _ => true
  | .falsePLL => true
  | .and φ ψ => isIPLB φ && isIPLB ψ
  | .or φ ψ => isIPLB φ && isIPLB ψ
  | .ifThen φ ψ => isIPLB φ && isIPLB ψ
  | .somehow _ => false

/-- `Flat`, as a Boolean: no `∨` and no `◯`. -/
def flatB (φ : PLLFormula) : Bool := orFreeB φ && isIPLB φ

theorem and_true_iff {a b : Bool} {p q : Prop} (ha : a = true ↔ p) (hb : b = true ↔ q) :
    (a && b) = true ↔ p ∧ q :=
  ⟨fun h => ⟨ha.mp (Bool.and_eq_true_iff.mp h).1, hb.mp (Bool.and_eq_true_iff.mp h).2⟩,
    fun h => Bool.and_eq_true_iff.mpr ⟨ha.mpr h.1, hb.mpr h.2⟩⟩

theorem orFreeB_iff : ∀ φ : PLLFormula, orFreeB φ = true ↔ OrFree φ
  | .prop _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | .falsePLL => ⟨fun _ => trivial, fun _ => rfl⟩
  | .and φ ψ => and_true_iff (orFreeB_iff φ) (orFreeB_iff ψ)
  | .or _ _ => ⟨fun h => absurd h Bool.false_ne_true, fun h => h.elim⟩
  | .ifThen φ ψ => and_true_iff (orFreeB_iff φ) (orFreeB_iff ψ)
  | .somehow φ => orFreeB_iff φ

theorem isIPLB_iff : ∀ φ : PLLFormula, isIPLB φ = true ↔ isIPL φ
  | .prop _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | .falsePLL => ⟨fun _ => trivial, fun _ => rfl⟩
  | .and φ ψ => and_true_iff (isIPLB_iff φ) (isIPLB_iff ψ)
  | .or φ ψ => and_true_iff (isIPLB_iff φ) (isIPLB_iff ψ)
  | .ifThen φ ψ => and_true_iff (isIPLB_iff φ) (isIPLB_iff ψ)
  | .somehow _ => ⟨fun h => absurd h Bool.false_ne_true, fun h => h.elim⟩

theorem flatB_iff (φ : PLLFormula) : flatB φ = true ↔ Flat φ :=
  and_true_iff (orFreeB_iff φ) (isIPLB_iff φ)

/-! ## The schemas, as Boolean tests

One test for each schema.  A test reads the parameters of the instance off
the formula, by a pattern, and compares what is left with what the schema
puts there.  With `side := false` the side conditions are left out, and the
test is of the form only: that is for the message of a refusal, which says
which of the two failed. -/

/-- `¬◯⊥`. -/
def instNoFail (χ : PLLFormula) : Bool :=
  decide (χ = notPLL (.somehow .falsePLL))

/-- `◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ`. -/
def instOrDist : PLLFormula → Bool
  | .ifThen (.somehow (.or φ ψ)) ρ => decide (ρ = .or (.somehow φ) (.somehow ψ))
  | _ => false

/-- `(A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ)`, `A` ∨-free. -/
def instSplit (side : Bool) : PLLFormula → Bool
  | .ifThen (.ifThen A (.or φ ψ)) ρ =>
    decide (ρ = .or (.ifThen A φ) (.ifThen A ψ)) && (!side || orFreeB A)
  | _ => false

/-- `[α ↠ β | β ↠ α] D`, `α` and `β` flat, `D` ∨-free. -/
def instLinear (side : Bool) : PLLFormula → Bool
  | .ifThen (.ifThen (.ifThen α β) D) ρ =>
    decide (ρ = .ifThen (.ifThen (.ifThen β α) D) D) &&
      (!side || (flatB α && (flatB β && orFreeB D)))
  | _ => false

/-- `[◯α ↠ ◯β | (◯α ↠ ◯β) ↠ ◯α] D`, `α` and `β` flat, `D` ∨-free. -/
def instDelay (side : Bool) : PLLFormula → Bool
  | .ifThen (.ifThen (.ifThen (.somehow α) (.somehow β)) D) ρ =>
    decide (ρ = .ifThen (.ifThen (.ifThen (.ifThen (.somehow α) (.somehow β)) (.somehow α)) D) D) &&
      (!side || (flatB α && (flatB β && orFreeB D)))
  | _ => false

/-- `◯A ↠ [A | std C] D`, `A`, `C` and `D` ∨-free. -/
def instWait (side : Bool) : PLLFormula → Bool
  | .ifThen (.somehow A) (.ifThen (.ifThen A' D) (.ifThen (.ifThen (.ifThen N (.somehow C)) D') D'')) =>
    decide (A' = A) && (decide (N = notPLL (notPLL C)) && (decide (D' = D) && (decide (D'' = D) &&
      (!side || (orFreeB A && (orFreeB C && orFreeB D))))))
  | _ => false

/-- `(std C ↠ α) ↠ α`, `α` flat, `C` ∨-free. -/
def instBounded (side : Bool) : PLLFormula → Bool
  | .ifThen (.ifThen (.ifThen N (.somehow C)) α) α' =>
    decide (N = notPLL (notPLL C)) && (decide (α' = α) && (!side || (flatB α && orFreeB C)))
  | _ => false

/-- **The test for a schema.**  With `side := false`, of the form only. -/
def Schema.test (side : Bool) : Schema → PLLFormula → Bool
  | .noFail => instNoFail
  | .orDist => instOrDist
  | .split => instSplit side
  | .linear => instLinear side
  | .delay => instDelay side
  | .wait => instWait side
  | .bounded => instBounded side

/-- **Is the formula an instance of the schema?** -/
def Schema.inst (s : Schema) (χ : PLLFormula) : Bool := s.test true χ

theorem instNoFail_iff (χ : PLLFormula) : instNoFail χ = true ↔ InstOf .noFail χ := by
  constructor
  · intro h
    cases of_decide_eq_true h
    exact .noFail
  · intro h
    cases h
    exact decide_eq_true rfl

theorem instOrDist_iff (χ : PLLFormula) : instOrDist χ = true ↔ InstOf .orDist χ := by
  constructor
  · intro h
    unfold instOrDist at h
    split at h
    · cases of_decide_eq_true h
      exact .orDist _ _
    · cases h
  · intro h
    cases h
    exact decide_eq_true rfl

theorem instSplit_iff (χ : PLLFormula) : instSplit true χ = true ↔ InstOf .split χ := by
  constructor
  · intro h
    unfold instSplit at h
    split at h
    · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      cases of_decide_eq_true h₁
      exact .split _ _ ((orFreeB_iff _).mp h₂)
    · cases h
  · intro h
    cases h with
    | split φ ψ hA =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, (orFreeB_iff _).mpr hA⟩

theorem instLinear_iff (χ : PLLFormula) : instLinear true χ = true ↔ InstOf .linear χ := by
  constructor
  · intro h
    unfold instLinear at h
    split at h
    · next α β D ρ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      have h₂ : (flatB α && (flatB β && orFreeB D)) = true := h₂
      obtain ⟨hα, h₃⟩ := Bool.and_eq_true_iff.mp h₂
      obtain ⟨hβ, hD⟩ := Bool.and_eq_true_iff.mp h₃
      cases of_decide_eq_true h₁
      exact .linear ((flatB_iff _).mp hα) ((flatB_iff _).mp hβ) ((orFreeB_iff _).mp hD)
    · cases h
  · intro h
    cases h with
    | linear hα hβ hD =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr
        ⟨(flatB_iff _).mpr hα, Bool.and_eq_true_iff.mpr
          ⟨(flatB_iff _).mpr hβ, (orFreeB_iff _).mpr hD⟩⟩⟩

theorem instDelay_iff (χ : PLLFormula) : instDelay true χ = true ↔ InstOf .delay χ := by
  constructor
  · intro h
    unfold instDelay at h
    split at h
    · next α β D ρ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      have h₂ : (flatB α && (flatB β && orFreeB D)) = true := h₂
      obtain ⟨hα, h₃⟩ := Bool.and_eq_true_iff.mp h₂
      obtain ⟨hβ, hD⟩ := Bool.and_eq_true_iff.mp h₃
      cases of_decide_eq_true h₁
      exact .delay ((flatB_iff _).mp hα) ((flatB_iff _).mp hβ) ((orFreeB_iff _).mp hD)
    · cases h
  · intro h
    cases h with
    | delay hα hβ hD =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr
        ⟨(flatB_iff _).mpr hα, Bool.and_eq_true_iff.mpr
          ⟨(flatB_iff _).mpr hβ, (orFreeB_iff _).mpr hD⟩⟩⟩

theorem instWait_iff (χ : PLLFormula) : instWait true χ = true ↔ InstOf .wait χ := by
  constructor
  · intro h
    unfold instWait at h
    split at h
    · next A A' D N C D' D'' =>
      obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h₂, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h₃, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h₄, h⟩ := Bool.and_eq_true_iff.mp h
      have h : (orFreeB A && (orFreeB C && orFreeB D)) = true := h
      obtain ⟨hA, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hC, hD⟩ := Bool.and_eq_true_iff.mp h
      cases of_decide_eq_true h₁
      cases of_decide_eq_true h₂
      cases of_decide_eq_true h₃
      cases of_decide_eq_true h₄
      exact .wait ((orFreeB_iff _).mp hA) ((orFreeB_iff _).mp hC) ((orFreeB_iff _).mp hD)
    · cases h
  · intro h
    cases h with
    | wait hA hC hD =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr
            ⟨(orFreeB_iff _).mpr hA, Bool.and_eq_true_iff.mpr
              ⟨(orFreeB_iff _).mpr hC, (orFreeB_iff _).mpr hD⟩⟩⟩⟩⟩⟩

theorem instBounded_iff (χ : PLLFormula) : instBounded true χ = true ↔ InstOf .bounded χ := by
  constructor
  · intro h
    unfold instBounded at h
    split at h
    · next N C α α' =>
      obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h₂, h⟩ := Bool.and_eq_true_iff.mp h
      have h : (flatB α && orFreeB C) = true := h
      obtain ⟨hα, hC⟩ := Bool.and_eq_true_iff.mp h
      cases of_decide_eq_true h₁
      cases of_decide_eq_true h₂
      exact .bounded ((flatB_iff _).mp hα) ((orFreeB_iff _).mp hC)
    · cases h
  · intro h
    cases h with
    | bounded hα hC =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr
          ⟨(flatB_iff _).mpr hα, (orFreeB_iff _).mpr hC⟩⟩⟩

/-- **The test is the schema**: a formula passes the test of `s` exactly
when it is an instance of `s`. -/
theorem inst_iff (s : Schema) (χ : PLLFormula) : s.inst χ = true ↔ InstOf s χ := by
  cases s
  · exact instNoFail_iff χ
  · exact instOrDist_iff χ
  · exact instSplit_iff χ
  · exact instLinear_iff χ
  · exact instDelay_iff χ
  · exact instWait_iff χ
  · exact instBounded_iff χ

/-! ## The schemas, as text

For the message of a refusal.  A formula is written here as the editor's
part writes one (`ExploreTactic.lean`): every connective of two places in
parentheses, the outermost aside.  `¬X` is `X ↠ ⊥`. -/

/-- The name of a schema, as a move writes it. -/
def Schema.name : Schema → String
  | .noFail => "noFail"
  | .orDist => "orDist"
  | .split => "split"
  | .linear => "linear"
  | .delay => "delay"
  | .wait => "wait"
  | .bounded => "bounded"

/-- The form of a schema. -/
def Schema.form : Schema → String
  | .noFail => "◯⊥ ↠ ⊥"
  | .orDist => "◯(φ ∨ ψ) ↠ (◯φ ∨ ◯ψ)"
  | .split => "(A ↠ (φ ∨ ψ)) ↠ ((A ↠ φ) ∨ (A ↠ ψ))"
  | .linear => "((α ↠ β) ↠ D) ↠ (((β ↠ α) ↠ D) ↠ D)"
  | .delay => "((◯α ↠ ◯β) ↠ D) ↠ ((((◯α ↠ ◯β) ↠ ◯α) ↠ D) ↠ D)"
  | .wait => "◯A ↠ ((A ↠ D) ↠ (((¬¬C ↠ ◯C) ↠ D) ↠ D)), where ¬X is X ↠ ⊥"
  | .bounded => "((¬¬C ↠ ◯C) ↠ α) ↠ α, where ¬X is X ↠ ⊥"

/-- The side condition of a schema. -/
def Schema.side : Schema → String
  | .noFail => "none"
  | .orDist => "none"
  | .split => "A ∨-free"
  | .linear => "α and β flat, that is, with no ∨ and no ◯; D ∨-free"
  | .delay => "α and β flat, that is, with no ∨ and no ◯; D ∨-free"
  | .wait => "A, C and D ∨-free"
  | .bounded => "α flat, that is, with no ∨ and no ◯; C ∨-free"

/-- Why a formula is not an instance of a schema: its form, or the side
condition.  A message; nothing is proved of it. -/
def Schema.why (s : Schema) (χ : PLLFormula) : String :=
  if s.test false χ then
    "the goal is not an instance of " ++ s.name ++ ": it has the form, and the side condition fails ("
      ++ s.side ++ ")"
  else "the goal is not an instance of " ++ s.name ++ ": it is not of the form " ++ s.form

/-! ## Judgments and moves -/

/-- **A judgment** `Γ ⊢ φ`: the hypotheses and the conclusion. -/
structure CirJ where
  /-- The hypotheses. -/
  hyps : List PLLFormula
  /-- The conclusion. -/
  concl : PLLFormula
  deriving DecidableEq, Inhabited

/-- **A move**: a rule of `CirND`, named by the formulas that the goal does
not give.  The constructors of `CirND`, without their subderivations. -/
inductive Move where
  | iden
  | falsoElim
  | impIntro
  | impElim (φ : PLLFormula)
  | andIntro
  | andElim1 (ψ : PLLFormula)
  | andElim2 (φ : PLLFormula)
  | orIntro1
  | orIntro2
  | orElim (φ ψ : PLLFormula)
  | laxIntro
  | laxElim (φ : PLLFormula)
  | ax (s : Schema)
  deriving DecidableEq, Inhabited

/-- What a move asks of a judgment, the judgments it leaves, and what to say
when it does not apply. -/
structure Rule where
  ok : Bool
  prems : List CirJ
  why : String

/-- **The rule of a move at a judgment**: what the constructor of `CirND`
asks of its conclusion, and its premises.  Five of the thirteen ask nothing
(`falsoElim`, `impElim`, `andElim1`, `andElim2`, `orElim`): their message is
never read. -/
def Move.rule : Move → CirJ → Rule
  | .iden, ⟨Γ, φ⟩ => ⟨decide (φ ∈ Γ), [], "the goal is not among the hypotheses"⟩
  | .falsoElim, ⟨Γ, _⟩ => ⟨true, [⟨Γ, .falsePLL⟩], ""⟩
  | .impIntro, ⟨Γ, .ifThen φ ψ⟩ => ⟨true, [⟨φ :: Γ, ψ⟩], ""⟩
  | .impIntro, _ => ⟨false, [], "the goal is not an implication"⟩
  | .impElim φ, ⟨Γ, ψ⟩ => ⟨true, [⟨Γ, .ifThen φ ψ⟩, ⟨Γ, φ⟩], ""⟩
  | .andIntro, ⟨Γ, .and φ ψ⟩ => ⟨true, [⟨Γ, φ⟩, ⟨Γ, ψ⟩], ""⟩
  | .andIntro, _ => ⟨false, [], "the goal is not a conjunction"⟩
  | .andElim1 ψ, ⟨Γ, φ⟩ => ⟨true, [⟨Γ, .and φ ψ⟩], ""⟩
  | .andElim2 φ, ⟨Γ, ψ⟩ => ⟨true, [⟨Γ, .and φ ψ⟩], ""⟩
  | .orIntro1, ⟨Γ, .or φ _⟩ => ⟨true, [⟨Γ, φ⟩], ""⟩
  | .orIntro1, _ => ⟨false, [], "the goal is not a disjunction"⟩
  | .orIntro2, ⟨Γ, .or _ ψ⟩ => ⟨true, [⟨Γ, ψ⟩], ""⟩
  | .orIntro2, _ => ⟨false, [], "the goal is not a disjunction"⟩
  | .orElim φ ψ, ⟨Γ, χ⟩ => ⟨true, [⟨Γ, .or φ ψ⟩, ⟨φ :: Γ, χ⟩, ⟨ψ :: Γ, χ⟩], ""⟩
  | .laxIntro, ⟨Γ, .somehow φ⟩ => ⟨true, [⟨Γ, φ⟩], ""⟩
  | .laxIntro, _ => ⟨false, [], "the goal is not of the form ◯φ"⟩
  | .laxElim φ, ⟨Γ, .somehow ψ⟩ => ⟨true, [⟨Γ, .somehow φ⟩, ⟨φ :: Γ, .somehow ψ⟩], ""⟩
  | .laxElim _, _ => ⟨false, [], "the goal is not of the form ◯ψ"⟩
  | .ax s, ⟨_, φ⟩ => ⟨s.inst φ, [], s.why φ⟩

/-- **One step**: the premises of the move at the judgment, or why it does
not apply. -/
def step (m : Move) (j : CirJ) : Except String (List CirJ) :=
  if (m.rule j).ok then .ok (m.rule j).prems else .error (m.rule j).why

/-- **The calculus `CirND` as a proof system.**  An `abbrev`, so that
`sys.Judg` unfolds to `CirJ` where Lean looks for instances. -/
abbrev sys : Explore.ProofSystem where
  Judg := CirJ
  Move := Move
  step := step

theorem step_of {m : Move} {j : CirJ} (h : (m.rule j).ok = true) :
    sys.step m j = .ok (m.rule j).prems := by
  show step m j = _
  simp only [step, h, if_true]

theorem step_ok {m : Move} {j : CirJ} {ps : List CirJ} (h : sys.step m j = .ok ps) :
    (m.rule j).ok = true ∧ ps = (m.rule j).prems := by
  have h' : step m j = .ok ps := h
  unfold step at h'
  split at h'
  · next hok => exact ⟨hok, (Except.ok.inj h').symm⟩
  · cases h'

/-! ## S1: the moves are sound for the family

The family is into `Type`, so the soundness of the moves is a definition
(the library's `SoundT`): a move that applies is a constructor of `CirND`,
applied to the derivations of its premises, by position. -/

/-- What a derivation of a judgment is, in the family: `CirND Γ φ`. -/
abbrev CirJ.ND (j : CirJ) : Type := CirND j.hyps j.concl

/-- **A move is a rule of `CirND`**: where the move applies, from the
derivations of its premises, by position, that of its judgment. -/
def Move.nd : (m : Move) → (j : CirJ) → (m.rule j).ok = true →
    Explore.Each CirJ.ND (m.rule j).prems → j.ND
  | .iden, ⟨_, _⟩, h, _ => .iden (of_decide_eq_true h)
  | .falsoElim, ⟨_, φ⟩, _, e => .falsoElim φ e.1
  | .impIntro, ⟨_, .ifThen _ _⟩, _, e => .impIntro e.1
  | .impIntro, ⟨_, .prop _⟩, h, _ | .impIntro, ⟨_, .falsePLL⟩, h, _
  | .impIntro, ⟨_, .and _ _⟩, h, _ | .impIntro, ⟨_, .or _ _⟩, h, _
  | .impIntro, ⟨_, .somehow _⟩, h, _ => absurd h Bool.false_ne_true
  | .impElim _, ⟨_, _⟩, _, e => .impElim e.1 e.2.1
  | .andIntro, ⟨_, .and _ _⟩, _, e => .andIntro e.1 e.2.1
  | .andIntro, ⟨_, .prop _⟩, h, _ | .andIntro, ⟨_, .falsePLL⟩, h, _
  | .andIntro, ⟨_, .or _ _⟩, h, _ | .andIntro, ⟨_, .ifThen _ _⟩, h, _
  | .andIntro, ⟨_, .somehow _⟩, h, _ => absurd h Bool.false_ne_true
  | .andElim1 _, ⟨_, _⟩, _, e => .andElim1 e.1
  | .andElim2 _, ⟨_, _⟩, _, e => .andElim2 e.1
  | .orIntro1, ⟨_, .or _ _⟩, _, e => .orIntro1 e.1
  | .orIntro1, ⟨_, .prop _⟩, h, _ | .orIntro1, ⟨_, .falsePLL⟩, h, _
  | .orIntro1, ⟨_, .and _ _⟩, h, _ | .orIntro1, ⟨_, .ifThen _ _⟩, h, _
  | .orIntro1, ⟨_, .somehow _⟩, h, _ => absurd h Bool.false_ne_true
  | .orIntro2, ⟨_, .or _ _⟩, _, e => .orIntro2 e.1
  | .orIntro2, ⟨_, .prop _⟩, h, _ | .orIntro2, ⟨_, .falsePLL⟩, h, _
  | .orIntro2, ⟨_, .and _ _⟩, h, _ | .orIntro2, ⟨_, .ifThen _ _⟩, h, _
  | .orIntro2, ⟨_, .somehow _⟩, h, _ => absurd h Bool.false_ne_true
  | .orElim _ _, ⟨_, _⟩, _, e => .orElim e.1 e.2.1 e.2.2.1
  | .laxIntro, ⟨_, .somehow _⟩, _, e => .laxIntro e.1
  | .laxIntro, ⟨_, .prop _⟩, h, _ | .laxIntro, ⟨_, .falsePLL⟩, h, _
  | .laxIntro, ⟨_, .and _ _⟩, h, _ | .laxIntro, ⟨_, .or _ _⟩, h, _
  | .laxIntro, ⟨_, .ifThen _ _⟩, h, _ => absurd h Bool.false_ne_true
  | .laxElim _, ⟨_, .somehow _⟩, _, e => .laxElim e.1 e.2.1
  | .laxElim _, ⟨_, .prop _⟩, h, _ | .laxElim _, ⟨_, .falsePLL⟩, h, _
  | .laxElim _, ⟨_, .and _ _⟩, h, _ | .laxElim _, ⟨_, .or _ _⟩, h, _
  | .laxElim _, ⟨_, .ifThen _ _⟩, h, _ => absurd h Bool.false_ne_true
  | .ax s, ⟨_, _⟩, h, _ => .ax s ((inst_iff s _).mp h)

/-- **S1. The moves are sound for `CirND`**, as data: where a move applies
and each of its premises has a derivation in `CirND`, so has its
conclusion. -/
def soundND : sys.SoundT CirJ.ND := fun m j _ h e =>
  m.nd j (step_ok h).1 ((step_ok h).2 ▸ e)

/-- **The map out**: the derivation in `CirND` of a derivation of the
explorer, the library's map out at `soundND`. -/
def derivation {j : CirJ} (d : Explore.Der sys j) : CirND j.hyps j.concl :=
  Explore.Der.mapOut soundND d

/-! ## S2: every derivation of the family is a derivation of the proof system

`step` refuses no instance of a rule: a constructor of `CirND` is a node,
with the move of its rule. -/

/-- **A derivation of the family as a derivation of the explorer**: a rule a
node. -/
def toDer : {Γ : List PLLFormula} → {φ : PLLFormula} → CirND Γ φ → Explore.Der sys ⟨Γ, φ⟩
  | Γ, φ, .iden h =>
    .node .iden _ (step_of (m := .iden) (j := ⟨Γ, φ⟩) (decide_eq_true h)) .nil
  | Γ, φ, .falsoElim _ p =>
    .node .falsoElim _ (step_of (m := .falsoElim) (j := ⟨Γ, φ⟩) rfl) (.cons (toDer p) .nil)
  | Γ, _, .impIntro (φ := φ) (ψ := ψ) p =>
    .node .impIntro _ (step_of (m := .impIntro) (j := ⟨Γ, .ifThen φ ψ⟩) rfl)
      (.cons (toDer p) .nil)
  | Γ, ψ, .impElim (φ := φ) p₁ p₂ =>
    .node (.impElim φ) _ (step_of (m := .impElim φ) (j := ⟨Γ, ψ⟩) rfl)
      (.cons (toDer p₁) (.cons (toDer p₂) .nil))
  | Γ, _, .andIntro (φ := φ) (ψ := ψ) p₁ p₂ =>
    .node .andIntro _ (step_of (m := .andIntro) (j := ⟨Γ, .and φ ψ⟩) rfl)
      (.cons (toDer p₁) (.cons (toDer p₂) .nil))
  | Γ, φ, .andElim1 (ψ := ψ) p =>
    .node (.andElim1 ψ) _ (step_of (m := .andElim1 ψ) (j := ⟨Γ, φ⟩) rfl) (.cons (toDer p) .nil)
  | Γ, ψ, .andElim2 (φ := φ) p =>
    .node (.andElim2 φ) _ (step_of (m := .andElim2 φ) (j := ⟨Γ, ψ⟩) rfl) (.cons (toDer p) .nil)
  | Γ, _, .orIntro1 (φ := φ) (ψ := ψ) p =>
    .node .orIntro1 _ (step_of (m := .orIntro1) (j := ⟨Γ, .or φ ψ⟩) rfl) (.cons (toDer p) .nil)
  | Γ, _, .orIntro2 (φ := φ) (ψ := ψ) p =>
    .node .orIntro2 _ (step_of (m := .orIntro2) (j := ⟨Γ, .or φ ψ⟩) rfl) (.cons (toDer p) .nil)
  | Γ, χ, .orElim (φ := φ) (ψ := ψ) p₀ p₁ p₂ =>
    .node (.orElim φ ψ) _ (step_of (m := .orElim φ ψ) (j := ⟨Γ, χ⟩) rfl)
      (.cons (toDer p₀) (.cons (toDer p₁) (.cons (toDer p₂) .nil)))
  | Γ, _, .laxIntro (φ := φ) p =>
    .node .laxIntro _ (step_of (m := .laxIntro) (j := ⟨Γ, .somehow φ⟩) rfl) (.cons (toDer p) .nil)
  | Γ, _, .laxElim (φ := φ) (ψ := ψ) p₁ p₂ =>
    .node (.laxElim φ) _ (step_of (m := .laxElim φ) (j := ⟨Γ, .somehow ψ⟩) rfl)
      (.cons (toDer p₁) (.cons (toDer p₂) .nil))
  | Γ, φ, .ax s h =>
    .node (.ax s) _ (step_of (m := .ax s) (j := ⟨Γ, φ⟩) ((inst_iff s φ).mpr h)) .nil

/-- **S2. Every derivation of the family is a derivation of the proof
system.** -/
theorem famToDer {Γ : List PLLFormula} {φ : PLLFormula} (d : CirND Γ φ) :
    Nonempty (Explore.Der sys ⟨Γ, φ⟩) :=
  ⟨toDer d⟩

/-! ## The two round trips

A derivation of the family and a derivation of the explorer are each
computed from the other, `toDer` one way and the map out the other, and
each way back is the identity.  From the family and back by induction on
the derivation.  From the explorer and back by the library's trees of
moves: a derivation is determined by its tree (`Explore.Att.cert_inj`), and
the tree of moves of a derivation of the family (`CirND.moves`) is that of
the derivation it is mapped out of, by the naturality of the map out. -/

/-- **From the family to the explorer and back.** -/
theorem mapOut_toDer {Γ : List PLLFormula} {φ : PLLFormula} (d : CirND Γ φ) :
    Explore.Der.mapOut soundND (toDer d) = d := by
  induction d <;> simp only [toDer] <;> dsimp only [Move.rule] <;>
    simp only [Explore.Der.mapOut_node, Explore.Der.mapOutAll_cons, Explore.Der.mapOutAll_nil,
      *] <;> rfl

/-- **The tree of moves of a derivation of the family**: at each rule its
move. -/
def CirND.moves : {Γ : List PLLFormula} → {φ : PLLFormula} → CirND Γ φ → Explore.Cert sys
  | _, _, .iden _ => .mk .iden []
  | _, _, .falsoElim _ p => .mk .falsoElim [moves p]
  | _, _, .impIntro p => .mk .impIntro [moves p]
  | _, _, .impElim (φ := φ) p₁ p₂ => .mk (.impElim φ) [moves p₁, moves p₂]
  | _, _, .andIntro p₁ p₂ => .mk .andIntro [moves p₁, moves p₂]
  | _, _, .andElim1 (ψ := ψ) p => .mk (.andElim1 ψ) [moves p]
  | _, _, .andElim2 (φ := φ) p => .mk (.andElim2 φ) [moves p]
  | _, _, .orIntro1 p => .mk .orIntro1 [moves p]
  | _, _, .orIntro2 p => .mk .orIntro2 [moves p]
  | _, _, .orElim (φ := φ) (ψ := ψ) p₀ p₁ p₂ => .mk (.orElim φ ψ) [moves p₀, moves p₁, moves p₂]
  | _, _, .laxIntro p => .mk .laxIntro [moves p]
  | _, _, .laxElim (φ := φ) p₁ p₂ => .mk (.laxElim φ) [moves p₁, moves p₂]
  | _, _, .ax s _ => .mk (.ax s) []

/-- **The tree of moves of the map out is the derivation's**: the
naturality of the map out, from what holds at one move. -/
theorem moves_mapOut {j : CirJ} (d : Explore.Der sys j) :
    (Explore.Der.mapOut soundND d).moves = Explore.Att.cert d :=
  Explore.Der.mapOut_map (hS := soundND) (hS' := Explore.Cert.moves)
    (f := fun _ c => CirND.moves c)
    (fun m j ps h e => by
      obtain ⟨hok, rfl⟩ := step_ok h
      obtain ⟨Γ, χ⟩ := j
      cases m <;> first
        | rfl
        | (cases χ <;> first | rfl | exact absurd hok Bool.false_ne_true)) d

/-- The tree of moves of `toDer d` is that of `d`. -/
theorem cert_toDer {Γ : List PLLFormula} {φ : PLLFormula} (d : CirND Γ φ) :
    Explore.Att.cert (toDer d) = d.moves := by
  rw [← moves_mapOut, mapOut_toDer]

/-- **From the explorer to the family and back.** -/
theorem toDer_mapOut {j : CirJ} (d : Explore.Der sys j) :
    toDer (Explore.Der.mapOut soundND d) = d :=
  Explore.Att.cert_inj ((cert_toDer _).trans (moves_mapOut d))

/-- **A derivation of the family is determined by its tree of moves.**  So
two derivations of one judgment are compared by comparing two trees, which
the kernel does by evaluation. -/
theorem CirND.moves_inj {Γ : List PLLFormula} {φ : PLLFormula} {d d' : CirND Γ φ}
    (h : d.moves = d'.moves) : d = d' :=
  have e : toDer d = toDer d' :=
    Explore.Att.cert_inj ((cert_toDer d).trans (h.trans (cert_toDer d').symm))
  calc d = Explore.Der.mapOut soundND (toDer d) := (mapOut_toDer d).symm
    _ = Explore.Der.mapOut soundND (toDer d') := congrArg _ e
    _ = d' := mapOut_toDer d'

/-! ## Tactics of the calculus

Programs that give a script for a judgment (`Explore.Tac`).  A script is
checked like any other, so a wrong one costs a failure, never a wrong
derivation; and each of these two is valid (PROVED): no script it gives has
a failing line.  Whether a script closes its goal is for `derives` to
say. -/

/-- **Modus ponens from a hypothesis.**  At a goal `ψ` with `φ ↠ ψ` among
the hypotheses: `impElim φ`, then `iden` at the implication, and at `φ` too
where `φ` is a hypothesis.  What it leaves open is `Γ ⊢ φ`, or nothing.
Where `φ ↠ ψ` is not a hypothesis it gives no script. -/
def modusPonens (φ : PLLFormula) : Explore.Tac sys := fun j =>
  if PLLFormula.ifThen φ j.concl ∈ j.hyps then
    (Explore.Tac.andThen (Explore.Tac.move (S := sys) (Move.impElim φ))
      (Explore.Tac.orElse (Explore.Tac.move (S := sys) Move.iden) Explore.Tac.skip)) j
  else none

theorem modusPonens_valid (φ : PLLFormula) : (modusPonens φ).Valid := by
  intro j ls h
  unfold modusPonens at h
  split at h
  · exact Explore.Tac.valid_andThen _ _ j ls h
  · cases h

/-- **The introductions that lose nothing**: `impIntro` and `andIntro`, at
every goal they leave, at most `n` deep. -/
def introAll (n : Nat) : Explore.Tac sys :=
  Explore.Tac.iterate n
    (Explore.Tac.first [Explore.Tac.move .impIntro, Explore.Tac.move .andIntro])

theorem introAll_valid (n : Nat) : (introAll n).Valid :=
  Explore.Tac.valid_iterate _ n

end PST
end PLLND

-- The bound on the axioms of this file: an upper bound.
#axioms_within_file [propext, Quot.sound]
