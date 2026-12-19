import LaxLogic.PLL.PST.Statements

/-!
# PST: what a reading of the atoms contributes

2026-12-18.  The goals `PSTComplete` and `PSTCompleteInjective` of
`LaxLogic/PLL/PST/Statements.lean`.

A reading `lit` gives each atom a signal and a value.  It contributes the
hypotheses

    Excl lit    ¬(p ∧ q)    p, q on one signal with the two values
    Same lit    p ↠ q       p, q read alike

* `pstComplete`: `CirD (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ`.
* `pstCompleteInjective`: `CirD (Excl lit) φ ↔ ValidFor lit φ`, for `lit`
  injective.

Soundness (`sound`) is `cirD_force` at the world of all executions at time
`0`; each hypothesis is forced at every world (`excl_force`, `same_force`).

Completeness (`complete`).  Let `hyps lit l` be the list of the hypotheses on
the atoms `l`, and `bigAnd` the conjunction of a list.  The reduction is
`unboundedValid_of_validFor`:

    ValidFor lit φ → UnboundedValid (bigAnd (hyps lit (atoms φ)) ↠ φ)

The formula on the right is then derivable (`cirD_iff`), and its antecedent
is derivable from the hypotheses.  For the reduction it is enough to solve
the implication at the reading `pos`, each atom a signal of its own
(`unboundedValid_iff_universal`).  If `d₀` solves `φ` for every execution at
the reading `lit`, the solution is `fun _ => d₀`.  Write `St W a b t` for
`∀ x, W a (x + t) = b`.  If `W : Exec String` solves the antecedent then
there is `V : Exec S` with

    St W q true t  ↔  St V (lit q).1 (lit q).2 t        (q an atom of φ, all t)

(`exists_exec`), and for two executions related in this way

    LSolves pos φ d (shift W t)  ↔  LSolves lit φ d (shift V t)

for every `d` and `t` (`lsolves_congr`).  At `t = 0` the right side holds for
`d₀`.

Beyond the two goals (§6): the reduction is an equivalence (`validFor_iff`),
so validity at a reading of signals with decidable equality is decidable
(`decValidFor`).
-/

open PLLFormula

namespace PLLND.PST.Exclusion
open PLLND.Circuits

/-! ## 1. Soundness -/

section Sound
variable {S : Type} (lit : Reading S)

/-- One signal has one value at a time: `¬(p ∧ q)` is forced at every world,
for `p`, `q` on one signal with different values. -/
theorem excl_force {χ : PLLFormula} (h : χ ∈ Excl lit) (w : (UM lit).W) :
    (UM lit).force w χ := by
  obtain ⟨p, q, hs, hb, rfl⟩ := h
  intro v _ hv
  refine Set.eq_empty_of_forall_notMem fun U hU => hb ?_
  have h₁ : U (lit p).1 v.2 = (lit p).2 := hv.1 U hU v.2 (Nat.le_refl _)
  have h₂ : U (lit q).1 v.2 = (lit q).2 := hv.2 U hU v.2 (Nat.le_refl _)
  rw [← h₁, ← h₂, hs]

/-- `p ↠ q` is forced at every world, for `p`, `q` read alike. -/
theorem same_force {χ : PLLFormula} (h : χ ∈ Same lit) (w : (UM lit).W) :
    (UM lit).force w χ := by
  obtain ⟨p, q, hpq, rfl⟩ := h
  intro v _ hv U hU x hx
  have h := hv U hU x hx
  rw [hpq] at h
  exact h

/-- **Soundness.**  What is derivable from the hypotheses of a reading is
valid at that reading. -/
theorem sound {φ : PLLFormula} (h : CirD (Excl lit ∪ Same lit) φ) : ValidFor lit φ := by
  have hf : (UM lit).force (wd lit Set.univ univ_invariant 0) φ :=
    cirD_force h _ fun χ hχ => by
      rcases hχ with hχ | hχ
      · exact excl_force lit hχ _
      · exact same_force lit hχ _
  obtain ⟨d, hd⟩ := (wd_force φ univ_invariant 0).1 hf
  exact ⟨d, fun V => hd V trivial⟩

end Sound

/-! ## 2. Executions with the same stable atoms -/

/-- The signal `a` of `W` has the value `b` from time `t` on. -/
def St {S : Type} (W : Exec S) (a : S) (b : Bool) (t : Nat) : Prop := ∀ x, W a (x + t) = b

theorem St.mono {S : Type} {W : Exec S} {a : S} {b : Bool} {t u : Nat} (htu : t ≤ u)
    (h : St W a b t) : St W a b u := fun x => by
  have h' := h (x + (u - t))
  rwa [show x + (u - t) + t = x + u by omega] at h'

/-- Two executions, each under a reading of its own, in which the atoms of `φ`
are stable from the same times on, have the same solutions of `φ`:

    (∀ q ∈ atoms φ, ∀ t, St W (lit q).1 (lit q).2 t ↔ St V (lit' q).1 (lit' q).2 t) →
      ∀ d t, LSolves lit φ d (shift W t) ↔ LSolves lit' φ d (shift V t)
-/
theorem lsolves_congr {S T : Type} (lit : Reading S) (lit' : Reading T) (W : Exec S)
    (V : Exec T) (φ : PLLFormula) :
    (∀ q ∈ atoms φ, ∀ t, St W (lit q).1 (lit q).2 t ↔ St V (lit' q).1 (lit' q).2 t) →
      ∀ (d : LSol φ) (t : Nat),
        LSolves lit φ d (shift W t) ↔ LSolves lit' φ d (shift V t) := by
  induction φ with
  | prop q => exact fun h _ t => h q (List.mem_singleton.2 rfl) t
  | falsePLL => exact fun _ _ _ => Iff.rfl
  | and φ ψ ihφ ihψ =>
      exact fun h d t => and_congr (ihφ (fun q hq => h q (List.mem_append_left _ hq)) d.1 t)
        (ihψ (fun q hq => h q (List.mem_append_right _ hq)) d.2 t)
  | or φ ψ ihφ ihψ =>
      rintro h (d | d) t
      · exact ihφ (fun q hq => h q (List.mem_append_left _ hq)) d t
      · exact ihψ (fun q hq => h q (List.mem_append_right _ hq)) d t
  | ifThen φ ψ ihφ ihψ =>
      intro h f t
      have hφ := ihφ fun q hq => h q (List.mem_append_left _ hq)
      have hψ := ihψ fun q hq => h q (List.mem_append_right _ hq)
      show (∀ u d, LSolves lit φ d (shift (shift W t) u) →
          LSolves lit ψ (f d) (shift (shift W t) u)) ↔
        (∀ u d, LSolves lit' φ d (shift (shift V t) u) →
          LSolves lit' ψ (f d) (shift (shift V t) u))
      simp only [shift_shift]
      exact forall_congr' fun u => forall_congr' fun d =>
        imp_congr (hφ d (t + u)) (hψ (f d) (t + u))
  | somehow φ ih =>
      intro h d t
      show LSolves lit φ d.2 (shift (shift W t) d.1) ↔
        LSolves lit' φ d.2 (shift (shift V t) d.1)
      rw [shift_shift, shift_shift]
      exact ih h d.2 (t + d.1)

/-- Let `W` be an execution in which each atom is a signal of its own, such
that no two atoms of `l` that `lit` puts on one signal with different values
are ever both stable at `true`, and atoms of `l` that `lit` reads alike are
stable at `true` from the same times on.  Then some execution `V` of the
signals of `lit` has

    St W q true t  ↔  St V (lit q).1 (lit q).2 t        (q ∈ l, all t).

`V` is built signal by signal.  If an atom `q₀ ∈ l` on the signal `s` is
stable at `true` in `W` from some time on, let `n` be the least such time:
`V s` has the value of `q₀` from `n` on and the other value before.
Otherwise `V s` alternates. -/
theorem exists_exec {S : Type} (lit : Reading S) (l : List String) (W : Exec String)
    (hex : ∀ p ∈ l, ∀ q ∈ l, (lit p).1 = (lit q).1 → (lit p).2 ≠ (lit q).2 →
      ∀ t, St W p true t → St W q true t → False)
    (hsame : ∀ p ∈ l, ∀ q ∈ l, lit p = lit q → ∀ t, St W p true t → St W q true t) :
    ∃ V : Exec S, ∀ q ∈ l, ∀ t, St W q true t ↔ St V (lit q).1 (lit q).2 t := by
  classical
  have key : ∀ s : S, ∃ f : Nat → Bool, ∀ q ∈ l, (lit q).1 = s →
      ∀ t, St W q true t ↔ ∀ x, f (x + t) = (lit q).2 := by
    intro s
    by_cases h : ∃ q ∈ l, (lit q).1 = s ∧ ∃ n, St W q true n
    · obtain ⟨q₀, hq₀, hs₀, hn⟩ := h
      have hspec : St W q₀ true (Nat.find hn) := Nat.find_spec hn
      have h₀ : ∀ u, St W q₀ true u ↔ Nat.find hn ≤ u := fun u =>
        ⟨fun h => Nat.find_min' hn h, fun h => hspec.mono h⟩
      refine ⟨fun x => if Nat.find hn ≤ x then (lit q₀).2 else !(lit q₀).2,
        fun q hq hs t => ?_⟩
      show St W q true t ↔
        ∀ x, (if Nat.find hn ≤ x + t then (lit q₀).2 else !(lit q₀).2) = (lit q).2
      by_cases hb : (lit q).2 = (lit q₀).2
      · -- `q` and `q₀` are read alike
        have heq : lit q = lit q₀ := Prod.ext (hs.trans hs₀.symm) hb
        have h₁ : St W q true t ↔ St W q₀ true t :=
          ⟨hsame q hq q₀ hq₀ heq t, hsame q₀ hq₀ q hq heq.symm t⟩
        rw [h₁, h₀, hb]
        constructor
        · intro hle x
          rw [if_pos (Nat.le_trans hle (Nat.le_add_left _ _))]
        · intro hf
          by_contra hlt
          have h0 := hf 0
          rw [Nat.zero_add, if_neg hlt] at h0
          simp at h0
      · -- `q` and `q₀` give the signal different values
        constructor
        · intro hq'
          exact (hex q hq q₀ hq₀ (hs.trans hs₀.symm) hb (max t (Nat.find hn))
            (hq'.mono (Nat.le_max_left _ _)) (hspec.mono (Nat.le_max_right _ _))).elim
        · intro hf
          have hfn := hf (Nat.find hn)
          rw [if_pos (Nat.le_add_right _ _)] at hfn
          exact (hb hfn.symm).elim
    · refine ⟨fun x => decide (x % 2 = 0), fun q hq hs t =>
        ⟨fun hq' => (h ⟨q, hq, hs, t, hq'⟩).elim, fun hf => ?_⟩⟩
      have h01 : decide ((0 + t) % 2 = 0) = decide ((1 + t) % 2 = 0) :=
        (hf 0).trans (hf 1).symm
      rw [decide_eq_decide] at h01
      omega
  choose V hV using key
  exact ⟨V, fun q hq t => hV (lit q).1 q hq rfl t⟩

/-! ## 3. Conjunctions of lists -/

/-- The conjunction of a list; that of the empty list is `⊥ ↠ ⊥`. -/
def bigAnd : List PLLFormula → PLLFormula
  | [] => .ifThen .falsePLL .falsePLL
  | χ :: l => .and χ (bigAnd l)

theorem cirD_bigAnd {Γ : Set PLLFormula} (l : List PLLFormula) (h : ∀ χ ∈ l, CirD Γ χ) :
    CirD Γ (bigAnd l) := by
  induction l with
  | nil => exact CirD.ded (A := .falsePLL) CirD.self
  | cons ξ l ih =>
      exact CirD.and_intro (h ξ (List.mem_cons_self ..))
        (ih fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem lsolves_bigAnd {S : Type} {lit : Reading S} {V : Exec S} (l : List PLLFormula) :
    ∀ e : LSol (bigAnd l), LSolves lit (bigAnd l) e V →
      ∀ χ ∈ l, ∃ e' : LSol χ, LSolves lit χ e' V := by
  induction l with
  | nil => exact fun _ _ _ hχ => (List.not_mem_nil hχ).elim
  | cons ξ l ih =>
      rintro ⟨e₁, e₂⟩ ⟨h₁, h₂⟩ χ hχ
      rcases List.mem_cons.1 hχ with rfl | hχ
      · exact ⟨e₁, h₁⟩
      · exact ih e₂ h₂ χ hχ

/-! ## 4. The hypotheses on the atoms of a formula, and the reduction -/

section Hyps
variable {S : Type} [DecidableEq S] (lit : Reading S)

/-- The hypotheses of the reading on the atoms `l`: for `p`, `q` in `l`,
`¬(p ∧ q)` if they give one signal different values, and `p ↠ q` if they are
read alike. -/
def hyps (l : List String) : List PLLFormula :=
  l.flatMap fun p => l.flatMap fun q =>
    (if (lit p).1 = (lit q).1 ∧ (lit p).2 ≠ (lit q).2 then
      [PLLFormula.notPLL (.and (.prop p) (.prop q))] else []) ++
    (if lit p = lit q then [PLLFormula.ifThen (.prop p) (.prop q)] else [])

theorem hyps_sub (l : List String) : ∀ χ ∈ hyps lit l, χ ∈ Excl lit ∪ Same lit := by
  intro χ hχ
  obtain ⟨p, -, hχ⟩ := List.mem_flatMap.1 hχ
  obtain ⟨q, -, hχ⟩ := List.mem_flatMap.1 hχ
  rcases List.mem_append.1 hχ with hχ | hχ
  · by_cases h : (lit p).1 = (lit q).1 ∧ (lit p).2 ≠ (lit q).2
    · rw [if_pos h] at hχ
      exact Or.inl ⟨p, q, h.1, h.2, List.mem_singleton.1 hχ⟩
    · rw [if_neg h] at hχ
      exact (List.not_mem_nil hχ).elim
  · by_cases h : lit p = lit q
    · rw [if_pos h] at hχ
      exact Or.inr ⟨p, q, h, List.mem_singleton.1 hχ⟩
    · rw [if_neg h] at hχ
      exact (List.not_mem_nil hχ).elim

variable {lit} in
theorem excl_mem_hyps {l : List String} {p q : String} (hp : p ∈ l) (hq : q ∈ l)
    (hs : (lit p).1 = (lit q).1) (hb : (lit p).2 ≠ (lit q).2) :
    notPLL (.and (.prop p) (.prop q)) ∈ hyps lit l :=
  List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨q, hq, List.mem_append_left _
    (by rw [if_pos (And.intro hs hb)]; exact List.mem_singleton.2 rfl)⟩⟩

variable {lit} in
theorem same_mem_hyps {l : List String} {p q : String} (hp : p ∈ l) (hq : q ∈ l)
    (hpq : lit p = lit q) : PLLFormula.ifThen (.prop p) (.prop q) ∈ hyps lit l :=
  List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨q, hq, List.mem_append_right _
    (by rw [if_pos hpq]; exact List.mem_singleton.2 rfl)⟩⟩

/-- **The reduction.**  A formula valid at the reading `lit` follows, in all
circuits, from the hypotheses of the reading on its atoms:

    ValidFor lit φ → UnboundedValid (bigAnd (hyps lit (atoms φ)) ↠ φ)
-/
theorem unboundedValid_of_validFor {φ : PLLFormula} (h : ValidFor lit φ) :
    UnboundedValid (.ifThen (bigAnd (hyps lit (atoms φ))) φ) := by
  obtain ⟨d₀, hd₀⟩ := h
  rw [unboundedValid_iff_universal]
  refine ⟨fun _ => d₀, fun U t e he => ?_⟩
  have hE := lsolves_bigAnd (hyps lit (atoms φ)) e he
  have hex : ∀ p ∈ atoms φ, ∀ q ∈ atoms φ, (lit p).1 = (lit q).1 →
      (lit p).2 ≠ (lit q).2 →
      ∀ u, St (shift U t) p true u → St (shift U t) q true u → False := by
    intro p hp q hq hs hb u hpu hqu
    obtain ⟨e', he'⟩ := hE _ (excl_mem_hyps hp hq hs hb)
    exact he' u ((), ()) ⟨hpu, hqu⟩
  have hsame : ∀ p ∈ atoms φ, ∀ q ∈ atoms φ, lit p = lit q →
      ∀ u, St (shift U t) p true u → St (shift U t) q true u := by
    intro p hp q hq hpq u hpu
    obtain ⟨e', he'⟩ := hE _ (same_mem_hyps hp hq hpq)
    exact he' u () hpu
  obtain ⟨V, hV⟩ := exists_exec lit (atoms φ) (shift U t) hex hsame
  exact (lsolves_congr pos lit (shift U t) V φ hV d₀ 0).2 (hd₀ V)

/-- If `bigAnd (hyps lit (atoms φ)) ↠ φ` is valid in all circuits, `φ` is
derivable from the hypotheses of the reading. -/
theorem cirD_of_unboundedValid {φ : PLLFormula}
    (h : UnboundedValid (.ifThen (bigAnd (hyps lit (atoms φ))) φ)) :
    CirD (Excl lit ∪ Same lit) φ :=
  (CirD.mono (Set.empty_subset _) ((cirD_iff _).2 h)).mp
    (cirD_bigAnd _ fun χ hχ => CirD.hyp (hyps_sub lit _ χ hχ))

end Hyps

/-! ## 5. The goals -/

/-- **Completeness.**  What is valid at a reading is derivable from the
hypotheses of the reading. -/
theorem complete {S : Type} (lit : Reading S) {φ : PLLFormula} (h : ValidFor lit φ) :
    CirD (Excl lit ∪ Same lit) φ := by
  classical
  exact cirD_of_unboundedValid lit (unboundedValid_of_validFor lit h)

/-- **PST is axiomatised**: `CirD (Excl lit ∪ Same lit) φ ↔ ValidFor lit φ`. -/
theorem pstComplete : PSTComplete := fun _ lit _ => ⟨sound lit, complete lit⟩

/-- For an injective reading exclusion alone is added:
`CirD (Excl lit) φ ↔ ValidFor lit φ`. -/
theorem pstCompleteInjective : PSTCompleteInjective := by
  intro S lit hinj φ
  rw [← pstComplete S lit φ]
  refine ⟨CirD.mono Set.subset_union_left, fun h => ?_⟩
  obtain ⟨Δ, hΔ, ⟨D⟩⟩ := h
  refine CirD.nd D fun χ hχ => ?_
  rcases hΔ χ hχ with (hχ | ⟨p, q, hpq, rfl⟩) | hχ
  · exact CirD.hyp hχ
  · rw [hinj hpq]
    exact CirD.ded CirD.self
  · exact CirD.ax hχ

/-! ## 6. Beyond the goals: validity at a reading is decidable -/

/-- Validity at a reading is validity in all circuits of one formula:

    ValidFor lit φ ↔ UnboundedValid (bigAnd (hyps lit (atoms φ)) ↠ φ)
-/
theorem validFor_iff {S : Type} [DecidableEq S] (lit : Reading S) (φ : PLLFormula) :
    ValidFor lit φ ↔ UnboundedValid (.ifThen (bigAnd (hyps lit (atoms φ))) φ) :=
  ⟨unboundedValid_of_validFor lit, fun h => sound lit (cirD_of_unboundedValid lit h)⟩

/-- Validity at a reading of signals with decidable equality is decidable, by
`decUnboundedValid`.  A definition, not an instance. -/
def decValidFor {S : Type} [DecidableEq S] (lit : Reading S) (φ : PLLFormula) :
    Decidable (ValidFor lit φ) :=
  decidable_of_iff _ (validFor_iff lit φ).symm

section Examples

/-- The atom `"a0"` says that the signal `"a"` is stable at `false`; any other
atom `q`, that the signal `q` is stable at `true`. -/
private def lit₀ : Reading String := fun q => if q = "a0" then ("a", false) else (q, true)

private abbrev a : PLLFormula := .prop "a"
private abbrev a0 : PLLFormula := .prop "a0"

-- Exclusion `¬(a ∧ a0)` and `◯a ↠ ¬a0` are valid at this reading and not in
-- all circuits; `a ∨ a0` and `¬¬(a ∨ a0)` are not valid at it: a signal need
-- not become stable.
/-- info: [true, true, false, false] -/
#guard_msgs in
#eval [notPLL (.and a a0), .ifThen (.somehow a) (notPLL a0), .or a a0,
  notPLL (notPLL (.or a a0))].map fun φ => @decide (ValidFor lit₀ φ) (decValidFor lit₀ φ)

/-- info: [false, false] -/
#guard_msgs in
#eval [notPLL (.and a a0), .ifThen (.somehow a) (notPLL a0)].map fun φ =>
  decide (UnboundedValid φ)

end Examples

end PLLND.PST.Exclusion

#axioms_within PLLND.PST.Exclusion.validFor_iff [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Exclusion.decValidFor [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Exclusion.pstComplete [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.Exclusion.pstCompleteInjective [propext, Classical.choice, Quot.sound]
