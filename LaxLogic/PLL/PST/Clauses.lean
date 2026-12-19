import LaxLogic.PLL.PST.Statements

/-!
# PST: the clauses of the definitions, one lemma each

2026-12-18.  The stabilisation semantics (`LSolves`, `CircuitsLax.lean`), truth
in a frame (`Tr`, `CircuitFrames.lean`) and the normal form (`nf`, `choices`,
`CircuitComplete.lean`) are defined by recursion on the formula.  Here each
clause of each definition is a lemma that holds by unfolding (`Iff.rfl`,
`rfl`), with its variables named, so that the paper `PSTPaper/` can print the
clauses from checked statements.  Nothing here is a result.

Notation of the comments: `V ⊨ c : φ` is `LSolves lit φ c V`, the bound `c` in
`|φ|`, which is `LSol φ`; `V^t` is `shift V t`; `(b, X) ⊩ φ` is
`Tr 𝒞 ℰ φ b X`, with `b = true` at a running world and `b = false` at a
waiting one.
-/

open PLLFormula

namespace PLLND.PST.Clauses
open PLLND.Circuits

/-! ## 1. Stabilisation bounds: `V ⊨ c : φ` -/

section Solves
variable {S : Type} (lit : Reading S)

/-- An atom: the signal it names has the value it names, at all times. -/
theorem solves_prop (p : String) (c : LSol (.prop p)) (V : Exec S) :
    LSolves lit (.prop p) c V ↔ ∀ t, V (lit p).1 t = (lit p).2 := Iff.rfl

theorem solves_bot (c : LSol .falsePLL) (V : Exec S) :
    LSolves lit .falsePLL c V ↔ False := Iff.rfl

theorem solves_and (φ ψ : PLLFormula) (c : LSol φ) (d : LSol ψ) (V : Exec S) :
    LSolves lit (.and φ ψ) (c, d) V ↔ LSolves lit φ c V ∧ LSolves lit ψ d V := Iff.rfl

theorem solves_inl (φ ψ : PLLFormula) (c : LSol φ) (V : Exec S) :
    LSolves lit (.or φ ψ) (Sum.inl c) V ↔ LSolves lit φ c V := Iff.rfl

theorem solves_inr (φ ψ : PLLFormula) (d : LSol ψ) (V : Exec S) :
    LSolves lit (.or φ ψ) (Sum.inr d) V ↔ LSolves lit ψ d V := Iff.rfl

/-- An implication: the bound is a function, and it serves at every later time. -/
theorem solves_imp (φ ψ : PLLFormula) (f : LSol φ → LSol ψ) (V : Exec S) :
    LSolves lit (.ifThen φ ψ) f V ↔
      ∀ (t : Nat) (c : LSol φ), LSolves lit φ c (shift V t) → LSolves lit ψ (f c) (shift V t) :=
  Iff.rfl

/-- `◯φ`: a delay, and a bound of `φ` that serves after it. -/
theorem solves_circ (φ : PLLFormula) (t : Nat) (c : LSol φ) (V : Exec S) :
    LSolves lit (.somehow φ) (t, c) V ↔ LSolves lit φ c (shift V t) := Iff.rfl

/-- The shift of an execution. -/
theorem shift_apply (V : Exec S) (d : Nat) (a : S) (t : Nat) :
    shift V d a t = V a (t + d) := rfl

end Solves

/-! ## 2. Truth in a frame: `(b, X) ⊩ φ` -/

section Truth
variable (𝒞 ℰ : Finset (Finset String))

theorem tr_prop (p : String) (b : Bool) (X : Finset String) :
    Tr 𝒞 ℰ (.prop p) b X ↔ p ∈ X := Iff.rfl

theorem tr_bot (b : Bool) (X : Finset String) : Tr 𝒞 ℰ .falsePLL b X ↔ False := Iff.rfl

theorem tr_and (φ ψ : PLLFormula) (b : Bool) (X : Finset String) :
    Tr 𝒞 ℰ (.and φ ψ) b X ↔ Tr 𝒞 ℰ φ b X ∧ Tr 𝒞 ℰ ψ b X := Iff.rfl

theorem tr_or (φ ψ : PLLFormula) (b : Bool) (X : Finset String) :
    Tr 𝒞 ℰ (.or φ ψ) b X ↔ Tr 𝒞 ℰ φ b X ∨ Tr 𝒞 ℰ ψ b X := Iff.rfl

/-- At a running world an implication looks at the later running worlds. -/
theorem tr_imp_running (φ ψ : PLLFormula) (X : Finset String) :
    Tr 𝒞 ℰ (.ifThen φ ψ) true X ↔
      ∀ Y ∈ 𝒞, X ⊆ Y → Tr 𝒞 ℰ φ true Y → Tr 𝒞 ℰ ψ true Y := by
  show (_ ∧ (true = false → _)) ↔ _
  exact ⟨fun h => h.1, fun h => ⟨h, fun h' => Bool.noConfusion h'⟩⟩

/-- At a waiting world it looks at the later running worlds and the later
waiting worlds. -/
theorem tr_imp_waiting (φ ψ : PLLFormula) (X : Finset String) :
    Tr 𝒞 ℰ (.ifThen φ ψ) false X ↔
      (∀ Y ∈ 𝒞, X ⊆ Y → Tr 𝒞 ℰ φ true Y → Tr 𝒞 ℰ ψ true Y) ∧
      (∀ Y ∈ ℰ, X ⊆ Y → Tr 𝒞 ℰ φ false Y → Tr 𝒞 ℰ ψ false Y) := by
  show (_ ∧ (false = false → _)) ↔ _
  exact ⟨fun h => ⟨h.1, h.2 rfl⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- At a running world, `◯φ` holds if `φ` holds at a later running world. -/
theorem tr_circ_running (φ : PLLFormula) (X : Finset String) :
    Tr 𝒞 ℰ (.somehow φ) true X ↔ ∃ Y ∈ 𝒞, X ⊆ Y ∧ Tr 𝒞 ℰ φ true Y := by
  show ((true = true ∧ _) ∨ (true = false ∧ _)) ↔ _
  exact ⟨fun h => h.elim (fun h => h.2) (fun h => Bool.noConfusion h.1), fun h => .inl ⟨rfl, h⟩⟩

/-- At a waiting world, `◯φ` holds if `φ` holds there. -/
theorem tr_circ_waiting (φ : PLLFormula) (X : Finset String) :
    Tr 𝒞 ℰ (.somehow φ) false X ↔ Tr 𝒞 ℰ φ false X := by
  show ((false = true ∧ _) ∨ (false = false ∧ _)) ↔ _
  exact ⟨fun h => h.elim (fun h => Bool.noConfusion h.1) (fun h => h.2), fun h => .inr ⟨rfl, h⟩⟩

end Truth

/-! ## 3. The normal form -/

theorem nf_prop (p : String) : nf (.prop p) = [.prop p] := rfl

theorem nf_bot : nf .falsePLL = [.falsePLL] := rfl

theorem nf_and (φ ψ : PLLFormula) :
    nf (.and φ ψ) = (nf φ).flatMap fun α => (nf ψ).map fun β => .and α β := rfl

theorem nf_or (φ ψ : PLLFormula) : nf (.or φ ψ) = nf φ ++ nf ψ := rfl

theorem nf_imp (φ ψ : PLLFormula) : nf (.ifThen φ ψ) = choices (nf φ) (nf ψ) := rfl

theorem nf_circ (φ : PLLFormula) : nf (.somehow φ) = (nf φ).map fun α => .somehow α := rfl

theorem choices_nil (βs : List PLLFormula) :
    choices [] βs = [.ifThen .falsePLL .falsePLL] := rfl

theorem choices_cons (α : PLLFormula) (αs βs : List PLLFormula) :
    choices (α :: αs) βs =
      βs.flatMap fun β => (choices αs βs).map fun γ => .and (.ifThen α β) γ := rfl

end PLLND.PST.Clauses

#axioms_within PLLND.PST.Clauses.solves_imp [propext, Quot.sound]
#axioms_within PLLND.PST.Clauses.solves_circ [propext, Quot.sound]
#axioms_within PLLND.PST.Clauses.tr_imp_running [propext, Quot.sound]
#axioms_within PLLND.PST.Clauses.tr_imp_waiting [propext, Quot.sound]
#axioms_within PLLND.PST.Clauses.tr_circ_running [propext, Quot.sound]
#axioms_within PLLND.PST.Clauses.tr_circ_waiting [propext, Quot.sound]
#axioms_within PLLND.PST.Clauses.choices_cons [propext, Quot.sound]
