import LaxLogic.PLL.Semantics.Kripke
import Meta.Audit

/-!
# Constant circuits and Medvedev's logic of singleton problems

Fairtlough & Mendler, *Propositional Lax Logic*, Inf. Comput. 137(1), 1997,
§7.2, last paragraph, asserts without proof:

* (A) in a constant circuit "`◯M` is equivalent to `M`";
* (B) validity in all constant circuits is validity in the lattices
  `Lₙ = (℘(𝔹ⁿ), ⊇)`, with regular valuations and `∅` fallible;
* (C) that theory is Medvedev's logic of *singleton problems*.

This file states and proves them over the repository's `ConstraintModel`:
(A) `constant_somehow_iff`; (B)+(C) `constantCircuits_iff_singleton` and
`lattices_iff_singleton`.  For circuits the claim needs `a = 0` to be read as
`¬(a = 1)`; with `a = 1` and `a = 0` as independent constants it is refuted,
`literal_reading_refuted`.  `finiteProblem_iff_schematic` relates the singleton
logic to `ML`, Medvedev's logic of finite problems, and `finiteProblem_iff_kripke`
is the Kripke characterisation of `ML`.

Sources for the definitions: the circuit model and "regular" are §7.2; finite
problems `(F, X)`, `X ⊆ F`, follow Medvedev 1962/1966 as reported in secondary
sources (the originals, and Miglioli et al. 1989, were not consulted).
-/

open PLLFormula

namespace PLLND.Circuits

/-! ## 1. Circuits (§7.2) -/

/-- A timing diagram `V : S → ℕ → 𝔹`. -/
abbrev Exec (S : Type) := S → Nat → Bool

/-- `V^d (a)(t) = V (a)(t + d)`. -/
def shift {S : Type} (V : Exec S) (d : Nat) : Exec S := fun a t => V a (t + d)

/-- `C^d ⊆ C` for all `d`. -/
def TimeInvariant {S : Type} (C : Set (Exec S)) : Prop :=
  ∀ V ∈ C, ∀ d, shift V d ∈ C

/-- The paper's propositional constants are atomic statements `a = i`.
`lit q = (a, i)` says that the constant `q` is the statement `a = i`. -/
abbrev Reading (S : Type) := String → S × Bool

/-- The constraint model `M(C)`.  Worlds are pairs `(D, s)`, `D ⊆ C` time
invariant; `Rᵢ` shrinks `D` and lets time pass; `Rₘ` only lets time pass. -/
def circuitModel {S : Type} (lit : Reading S) (C : Set (Exec S)) :
    ConstraintModel where
  W := {D : Set (Exec S) // D ⊆ C ∧ TimeInvariant D} × Nat
  Ri w v := v.1.1 ⊆ w.1.1 ∧ w.2 ≤ v.2
  Rm w v := v.1 = w.1 ∧ w.2 ≤ v.2
  F := {w | w.1.1 = ∅}
  V q := {w | ∀ V ∈ w.1.1, ∀ x, w.2 ≤ x → V (lit q).1 x = (lit q).2}
  refl_i _ := ⟨fun _ h => h, Nat.le_refl _⟩
  trans_i h k := ⟨fun _ hx => h.1 (k.1 hx), Nat.le_trans h.2 k.2⟩
  refl_m _ := ⟨rfl, Nat.le_refl _⟩
  trans_m h k := ⟨k.1.trans h.1, Nat.le_trans h.2 k.2⟩
  sub_mi h := ⟨fun _ hx => h.1 ▸ hx, h.2⟩
  hered_F h hw := Set.subset_eq_empty h.1 hw
  hered_V h hw V hV x hx := hw V (h.1 hV) x (Nat.le_trans h.2 hx)
  full_F {_ w} hw V hV := by
    have h : w.1.1 = ∅ := hw
    rw [h] at hV; exact hV.elim

/-- `C ⊨ M`: `M` holds at every world of `M(C)`. -/
def CircuitValid {S : Type} (lit : Reading S) (C : Set (Exec S))
    (M : PLLFormula) : Prop :=
  ∀ w, (circuitModel lit C).force w M

/-- Every signal is constant in every execution. -/
def Constant {S : Type} (C : Set (Exec S)) : Prop :=
  ∀ V ∈ C, ∀ a t, V a t = V a 0

/-! ## 2. The lattices `(℘(X), ⊇)` with regular valuations -/

/-- A valuation is regular when `D ⊨ A` iff `{x} ⊨ A` for all `x ∈ D`. -/
def Regular {X : Type} (v : String → Set (Set X)) : Prop :=
  ∀ a D, D ∈ v a ↔ ∀ x ∈ D, {x} ∈ v a

/-- The lattice `(℘(X), ⊇)`, `∅` fallible, with the regular valuation
determined by `val a`, the set of points where `a` holds.  `Rₘ` is equality. -/
def latticeModel (X : Type) (val : String → Set X) : ConstraintModel where
  W := Set X
  Ri D E := E ⊆ D
  Rm D E := E = D
  F := {D | D = ∅}
  V a := {D | D ⊆ val a}
  refl_i _ _ h := h
  trans_i h k _ hx := h (k hx)
  refl_m _ := rfl
  trans_m h k := k.trans h
  sub_mi h _ hx := h ▸ hx
  hered_F h hw := Set.subset_eq_empty h hw
  hered_V h hw _ hx := hw (h hx)
  full_F {_ D} hw x hx := by
    have h : D = ∅ := hw
    rw [h] at hx; exact hx.elim

/-- Validity in every `Lₙ = (℘(𝔹ⁿ), ⊇)` under every regular valuation. -/
def LatticeValid (φ : PLLFormula) : Prop :=
  ∀ (n : Nat) (val : String → Set (Fin n → Bool)) (D : Set (Fin n → Bool)),
    (latticeModel _ val).force D φ

/-! ## 3. Medvedev's finite problems

A problem is a nonempty finite set `F` of possible solutions with a subset
`X ⊆ F` of actual ones.  `◯` is read as the identity; on `◯`-free formulas,
which are the only ones Medvedev has, the clause is not used. -/

/-- Possible solutions of `φ`, given those of the atoms. -/
def Sol (F : String → Type) : PLLFormula → Type
  | .prop a => F a
  | .falsePLL => Unit
  | .and φ ψ => Sol F φ × Sol F ψ
  | .or φ ψ => Sol F φ ⊕ Sol F ψ
  | .ifThen φ ψ => Sol F φ → Sol F ψ
  | .somehow φ => Sol F φ

/-- Actual solutions of `φ`, given those of the atoms. -/
def Solves {F : String → Type} (X : ∀ a, Set (F a)) :
    (φ : PLLFormula) → Sol F φ → Prop
  | .prop a, x => x ∈ X a
  | .falsePLL, _ => False
  | .and φ ψ, d => Solves X φ d.1 ∧ Solves X ψ d.2
  | .or φ _, .inl d => Solves X φ d
  | .or _ ψ, .inr d => Solves X ψ d
  | .ifThen φ ψ, f => ∀ d, Solves X φ d → Solves X ψ (f d)
  | .somehow φ, d => Solves X φ d

/-- One possible solution solves `φ` for *every* choice of actual solutions. -/
def Uniform (F : String → Type) (φ : PLLFormula) : Prop :=
  ∃ d : Sol F φ, ∀ X : ∀ a, Set (F a), Solves X φ d

/-- Medvedev's logic of finite problems, `ML`. -/
def FiniteProblemValid (φ : PLLFormula) : Prop :=
  ∀ F : String → Type, (∀ a, Finite (F a)) → (∀ a, Nonempty (F a)) → Uniform F φ

/-- Medvedev's logic of singleton problems: each atom has one possible
solution. -/
def SingletonValid (φ : PLLFormula) : Prop := Uniform (fun _ => Unit) φ

/-! ## 4. Formula translations -/

/-- Simultaneous substitution. -/
def subst (σ : String → PLLFormula) : PLLFormula → PLLFormula
  | .prop a => σ a
  | .falsePLL => .falsePLL
  | .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | .or φ ψ => .or (subst σ φ) (subst σ ψ)
  | .ifThen φ ψ => .ifThen (subst σ φ) (subst σ ψ)
  | .somehow φ => .somehow (subst σ φ)

/-- Replace the constant `a = 1` by `a`, and `a = 0` by `¬a`. -/
def litForm (lit : Reading String) (q : String) : PLLFormula :=
  if (lit q).2 then .prop (lit q).1 else notPLL (.prop (lit q).1)

/-! ## 5. The common core: forcing in `(℘(X), ⊇)` is uniform solvability -/

/-- The actual solutions at a point `x`: atom `a` is solved iff `x ∈ val a`. -/
def atPoint {X : Type} (val : String → Set X) (x : X) : String → Set Unit :=
  fun a => {_u | x ∈ val a}

theorem lattice_force_iff {X : Type} (val : String → Set X) (φ : PLLFormula) :
    ∀ D : Set X, (latticeModel X val).force D φ ↔
      ∃ d : Sol (fun _ => Unit) φ, ∀ x ∈ D, Solves (atPoint val x) φ d := by
  induction φ with
  | prop a => exact fun D => ⟨fun h => ⟨(), fun x hx => h hx⟩, fun ⟨_, h⟩ x hx => h x hx⟩
  | falsePLL =>
      exact fun D => ⟨fun h => ⟨(), fun x hx => by
          have h : D = ∅ := h
          rw [h] at hx; exact hx⟩,
        fun ⟨_, h⟩ => Set.eq_empty_of_forall_notMem fun x hx => h x hx⟩
  | and φ ψ ihφ ihψ =>
      intro D
      constructor
      · rintro ⟨h₁, h₂⟩
        obtain ⟨d, hd⟩ := (ihφ D).1 h₁
        obtain ⟨e, he⟩ := (ihψ D).1 h₂
        exact ⟨(d, e), fun x hx => ⟨hd x hx, he x hx⟩⟩
      · rintro ⟨d, hd⟩
        exact ⟨(ihφ D).2 ⟨d.1, fun x hx => (hd x hx).1⟩,
          (ihψ D).2 ⟨d.2, fun x hx => (hd x hx).2⟩⟩
  | or φ ψ ihφ ihψ =>
      intro D
      constructor
      · rintro (h | h)
        · obtain ⟨d, hd⟩ := (ihφ D).1 h
          exact ⟨.inl d, hd⟩
        · obtain ⟨d, hd⟩ := (ihψ D).1 h
          exact ⟨.inr d, hd⟩
      · rintro ⟨d | d, hd⟩
        · exact .inl ((ihφ D).2 ⟨d, hd⟩)
        · exact .inr ((ihψ D).2 ⟨d, hd⟩)
  | ifThen φ ψ ihφ ihψ =>
      intro D
      constructor
      · intro h
        have key : ∀ d : Sol (fun _ => Unit) φ, ∃ e : Sol (fun _ => Unit) ψ,
            ∀ x ∈ D, Solves (atPoint val x) φ d → Solves (atPoint val x) ψ e := fun d => by
          obtain ⟨e, he⟩ := (ihψ {x | x ∈ D ∧ Solves (atPoint val x) φ d}).1
            (h _ (fun _ hx => hx.1) ((ihφ _).2 ⟨d, fun _ hx => hx.2⟩))
          exact ⟨e, fun x hx hd => he x ⟨hx, hd⟩⟩
        choose f hf using key
        exact ⟨f, fun x hx d hd => hf d x hx hd⟩
      · rintro ⟨f, hf⟩ E hE hφ
        obtain ⟨d, hd⟩ := (ihφ E).1 hφ
        exact (ihψ E).2 ⟨f d, fun x hx => hf x (hE hx) d (hd x hx)⟩
  | somehow φ ih =>
      intro D
      constructor
      · intro h
        obtain ⟨E, hE, hφ⟩ := h D (fun _ hx => hx)
        exact (ih D).1 ((show E = D from hE) ▸ hφ)
      · rintro h E hE
        exact ⟨E, rfl, (latticeModel X val).force_hered hE ((ih D).2 h)⟩

/-! ## 6. Transfer of solutions along a substitution -/

section Transfer
variable {F G : String → Type} {σ : String → PLLFormula}
  (g : ∀ a, Sol G (σ a) → F a) (s : ∀ a, F a → Sol G (σ a))

mutual
/-- Solutions of `φ` to solutions of `φσ`. -/
def fwd : (φ : PLLFormula) → Sol F φ → Sol G (subst σ φ)
  | .prop a, x => s a x
  | .falsePLL, u => u
  | .and φ ψ, d => (fwd φ d.1, fwd ψ d.2)
  | .or φ _, .inl d => .inl (fwd φ d)
  | .or _ ψ, .inr d => .inr (fwd ψ d)
  | .ifThen φ ψ, f => fun e => fwd ψ (f (bwd φ e))
  | .somehow φ, d => fwd φ d
/-- Solutions of `φσ` to solutions of `φ`. -/
def bwd : (φ : PLLFormula) → Sol G (subst σ φ) → Sol F φ
  | .prop a, x => g a x
  | .falsePLL, u => u
  | .and φ ψ, d => (bwd φ d.1, bwd ψ d.2)
  | .or φ _, .inl d => .inl (bwd φ d)
  | .or _ ψ, .inr d => .inr (bwd ψ d)
  | .ifThen φ ψ, f => fun e => bwd ψ (f (fwd φ e))
  | .somehow φ, d => bwd φ d
end

theorem transfer {X : ∀ a, Set (F a)} {Y : ∀ a, Set (G a)}
    (hg : ∀ a e, Solves Y (σ a) e → g a e ∈ X a)
    (hs : ∀ a x, x ∈ X a → Solves Y (σ a) (s a x)) (φ : PLLFormula) :
    (∀ d, Solves X φ d → Solves Y (subst σ φ) (fwd g s φ d)) ∧
    (∀ e, Solves Y (subst σ φ) e → Solves X φ (bwd g s φ e)) := by
  induction φ with
  | prop a => exact ⟨hs a, hg a⟩
  | falsePLL => exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  | and φ ψ ihφ ihψ =>
      exact ⟨fun _ h => ⟨ihφ.1 _ h.1, ihψ.1 _ h.2⟩,
        fun _ h => ⟨ihφ.2 _ h.1, ihψ.2 _ h.2⟩⟩
  | or φ ψ ihφ ihψ =>
      constructor
      · rintro (d | d) h
        · exact ihφ.1 d h
        · exact ihψ.1 d h
      · rintro (d | d) h
        · exact ihφ.2 d h
        · exact ihψ.2 d h
  | ifThen φ ψ ihφ ihψ =>
      exact ⟨fun _ h e he => ihψ.1 _ (h _ (ihφ.2 e he)),
        fun _ h d hd => ihψ.2 _ (h _ (ihφ.1 d hd))⟩
  | somehow φ ih => exact ⟨ih.1, ih.2⟩

end Transfer

/-- `◯` is transparent to finite problems. -/
theorem uniform_erase (φ : PLLFormula) : ∀ F : String → Type,
    ∃ (g : Sol F φ → Sol F (erase φ)) (h : Sol F (erase φ) → Sol F φ),
      ∀ X : ∀ a, Set (F a), (∀ d, Solves X φ d → Solves X (erase φ) (g d)) ∧
        (∀ e, Solves X (erase φ) e → Solves X φ (h e)) := by
  intro F
  induction φ with
  | prop a => exact ⟨id, id, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | falsePLL => exact ⟨id, id, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | and φ ψ ihφ ihψ =>
      obtain ⟨g, h, H⟩ := ihφ; obtain ⟨g', h', H'⟩ := ihψ
      exact ⟨fun d => (g d.1, g' d.2), fun d => (h d.1, h' d.2), fun X =>
        ⟨fun d hd => ⟨(H X).1 _ hd.1, (H' X).1 _ hd.2⟩,
         fun d hd => ⟨(H X).2 _ hd.1, (H' X).2 _ hd.2⟩⟩⟩
  | or φ ψ ihφ ihψ =>
      obtain ⟨g, h, H⟩ := ihφ; obtain ⟨g', h', H'⟩ := ihψ
      refine ⟨Sum.map g g', Sum.map h h', fun X => ⟨?_, ?_⟩⟩
      · rintro (d | d) hd
        · exact (H X).1 d hd
        · exact (H' X).1 d hd
      · rintro (d | d) hd
        · exact (H X).2 d hd
        · exact (H' X).2 d hd
  | ifThen φ ψ ihφ ihψ =>
      obtain ⟨g, h, H⟩ := ihφ; obtain ⟨g', h', H'⟩ := ihψ
      exact ⟨fun f e => g' (f (h e)), fun f d => h' (f (g d)), fun X =>
        ⟨fun _ hf e he => (H' X).1 _ (hf _ ((H X).2 e he)),
         fun _ hf d hd => (H' X).2 _ (hf _ ((H X).1 d hd))⟩⟩
  | somehow φ ih => exact ih

theorem singleton_erase (φ : PLLFormula) :
    SingletonValid (erase φ) ↔ SingletonValid φ := by
  obtain ⟨g, h, H⟩ := uniform_erase φ (fun _ => Unit)
  exact ⟨fun ⟨d, hd⟩ => ⟨h d, fun X => (H X).2 d (hd X)⟩,
    fun ⟨d, hd⟩ => ⟨g d, fun X => (H X).1 d (hd X)⟩⟩

/-! ## 7. Claim (A): time drops out -/

/-- In a constant circuit, forcing at `(D, s)` is forcing at `D` in the lattice
over the executions, with `a = i` true at `V` iff `V a 0 = i`. -/
theorem constant_force_iff {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : Constant C) (M : PLLFormula) : ∀ w : (circuitModel lit C).W,
    (circuitModel lit C).force w M ↔
      (latticeModel (Exec S) fun q => {V | V (lit q).1 0 = (lit q).2}).force
        w.1.1 M := by
  have sub : ∀ (D E : Set (Exec S)), D ⊆ C → E ⊆ D → E ⊆ C ∧ TimeInvariant E := by
    intro D E hD hE
    refine ⟨fun _ h => hD (hE h), fun V hV d => ?_⟩
    have : shift V d = V := by
      funext a t
      exact (hC V (hD (hE hV)) a (t + d)).trans (hC V (hD (hE hV)) a t).symm
    rw [this]; exact hV
  induction M with
  | prop q =>
      intro w
      exact ⟨fun h V hV => (hC V (w.1.2.1 hV) _ w.2).symm.trans (h V hV w.2 (Nat.le_refl _)),
        fun h V hV x _ => (hC V (w.1.2.1 hV) _ x).trans (h hV)⟩
  | falsePLL => exact fun w => Iff.rfl
  | and φ ψ ihφ ihψ => exact fun w => and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact fun w => or_congr (ihφ w) (ihψ w)
  | ifThen φ ψ ihφ ihψ =>
      intro w
      constructor
      · intro h E hE hφ
        let v : (circuitModel lit C).W := (⟨E, sub _ E w.1.2.1 hE⟩, w.2)
        exact (ihψ v).1 (h v ⟨hE, Nat.le_refl _⟩ ((ihφ v).2 hφ))
      · intro h v hv hφ
        exact (ihψ v).2 (h v.1.1 hv.1 ((ihφ v).1 hφ))
  | somehow φ ih =>
      intro w
      constructor
      · intro h E hE
        let v : (circuitModel lit C).W := (⟨E, sub _ E w.1.2.1 hE⟩, w.2)
        obtain ⟨u, hu, hφ⟩ := h v ⟨hE, Nat.le_refl _⟩
        have hu' : u.1.1 = E := congrArg Subtype.val hu.1
        exact ⟨E, rfl, hu' ▸ (ih u).1 hφ⟩
      · intro h v hv
        obtain ⟨E, hE, hφ⟩ := h v.1.1 hv.1
        exact ⟨v, ⟨rfl, Nat.le_refl _⟩, (ih v).2 ((show E = v.1.1 from hE) ▸ hφ)⟩

/-- **(A)** In a constant circuit `◯M` and `M` hold at the same worlds. -/
theorem constant_somehow_iff {S : Type} {lit : Reading S} {C : Set (Exec S)}
    (hC : Constant C) (M : PLLFormula) (w : (circuitModel lit C).W) :
    (circuitModel lit C).force w (.somehow M) ↔
      (circuitModel lit C).force w M := by
  constructor
  · intro h
    obtain ⟨u, hu, hM⟩ := h w ⟨fun _ h => h, Nat.le_refl _⟩
    exact (constant_force_iff hC M w).2
      ((congrArg Subtype.val hu.1 : u.1.1 = w.1.1) ▸ (constant_force_iff hC M u).1 hM)
  · intro h v hv
    exact ⟨v, (circuitModel lit C).refl_m v, (circuitModel lit C).force_hered hv h⟩

/-! ## 8. Claims (B) and (C) -/

/-- The valuations named by `Regular` are those of `latticeModel`. -/
theorem regular_iff {X : Type} (v : String → Set (Set X)) :
    Regular v ↔ ∃ val : String → Set X, ∀ a, v a = {D | D ⊆ val a} := by
  constructor
  · exact fun h => ⟨fun a => {x | ({x} : Set X) ∈ v a}, fun a => Set.ext fun D => h a D⟩
  · rintro ⟨val, h⟩ a D
    rw [h a]
    exact ⟨fun hD x hx y hy => (show y = x from hy) ▸ hD hx,
      fun hD x hx => hD x hx rfl⟩

/-- **(B)+(C), circuits.**  `M` is valid in all constant circuits iff `M`, with
`◯` deleted, `a = 1` written `a` and `a = 0` written `¬a`, is in Medvedev's
logic of singleton problems. -/
theorem constantCircuits_iff_singleton (lit : Reading String) (M : PLLFormula) :
    (∀ C : Set (Exec String), Constant C → CircuitValid lit C M) ↔
      SingletonValid (erase (subst (litForm lit) M)) := by
  rw [singleton_erase]
  -- maps between the solutions of the atom `q` and of `litForm lit q`
  have maps : ∃ (g : ∀ q, Sol (fun _ => Unit) (litForm lit q) → Unit)
      (s : ∀ q, Unit → Sol (fun _ => Unit) (litForm lit q)),
      ∀ (Y : String → Set Unit) q,
        (∀ e, Solves Y (litForm lit q) e → (() ∈ Y (lit q).1 ↔ (lit q).2 = true)) ∧
        (∀ u, (() ∈ Y (lit q).1 ↔ (lit q).2 = true) → Solves Y (litForm lit q) (s q u)) := by
    refine ⟨fun _ _ => (), ?_⟩
    have : ∀ q, ∃ s : Unit → Sol (fun _ => Unit) (litForm lit q), ∀ Y : String → Set Unit,
        (∀ e, Solves Y (litForm lit q) e → (() ∈ Y (lit q).1 ↔ (lit q).2 = true)) ∧
        (∀ u, (() ∈ Y (lit q).1 ↔ (lit q).2 = true) → Solves Y (litForm lit q) (s u)) := by
      intro q
      unfold litForm
      cases h : (lit q).2 with
      | true => exact ⟨fun _ => (), fun Y => ⟨fun _ he => ⟨fun _ => rfl, fun _ => he⟩,
          fun _ hu => hu.2 rfl⟩⟩
      | false => exact ⟨fun _ _ => (), fun Y => ⟨fun _ he => ⟨fun hm => (he () hm).elim,
          fun h => Bool.noConfusion h⟩, fun _ hu d hd => Bool.noConfusion (hu.1 hd)⟩⟩
    choose s hs using this
    exact ⟨s, fun Y q => hs q Y⟩
  obtain ⟨g, s, H⟩ := maps
  constructor
  · intro h
    have h' := (constant_force_iff (lit := lit) (C := {V | ∀ a t, V a t = V a 0})
      (fun _ hV => hV) M (⟨{V | ∀ a t, V a t = V a 0}, fun _ h => h, fun V hV d a t =>
        (hV a (t + d)).trans (hV a (0 + d)).symm⟩, 0)).1 (h _ (fun _ hV => hV) _)
    obtain ⟨d, hd⟩ := (lattice_force_iff _ M _).1 h'
    refine ⟨fwd g s M d, fun Y => ?_⟩
    classical
    let V : Exec String := fun a _ => decide (() ∈ Y a)
    refine (transfer g s (X := atPoint _ V) ?_ ?_ M).1 d (hd V fun _ _ => rfl)
    · intro q e he
      have := (H Y q).1 e he
      show decide (() ∈ Y (lit q).1) = (lit q).2
      cases hq : (lit q).2 <;> simp [hq] at this ⊢ <;> exact this
    · intro q u hu
      refine (H Y q).2 u ?_
      have hu : decide (() ∈ Y (lit q).1) = (lit q).2 := hu
      rw [← hu]; simp
  · rintro ⟨e, he⟩ C hC w
    refine (constant_force_iff hC M w).2 ((lattice_force_iff _ M _).2
      ⟨bwd g s M e, fun V _ => ?_⟩)
    refine (transfer g s (X := atPoint _ V) (Y := fun a => {_u | V a 0 = true}) ?_ ?_ M).2 e (he _)
    · intro q e he
      have := (H _ q).1 e he
      show V (lit q).1 0 = (lit q).2
      have this : V (lit q).1 0 = true ↔ (lit q).2 = true := this
      cases h₁ : V (lit q).1 0 <;> cases h₂ : (lit q).2 <;> simp [h₁, h₂] at this ⊢
    · intro q u hu
      have hu : V (lit q).1 0 = (lit q).2 := hu
      exact (H _ q).2 u (by show V (lit q).1 0 = true ↔ _; rw [hu])

/-- One inclusion needs no rewriting: the singleton logic is valid in every
constant circuit, whatever the reading of the constants. -/
theorem constantCircuits_of_singleton {S : Type} (lit : Reading S) {M : PLLFormula}
    (h : SingletonValid M) {C : Set (Exec S)} (hC : Constant C) :
    CircuitValid lit C M := fun w =>
  (constant_force_iff hC M w).2 ((lattice_force_iff _ M _).2
    (h.elim fun d hd => ⟨d, fun _ _ => hd _⟩))

/-- When every constant `q` is the statement `q = 1`, no rewriting is needed. -/
theorem constantCircuits_iff_singleton_pos (M : PLLFormula) :
    (∀ C : Set (Exec String), Constant C → CircuitValid (fun q => (q, true)) C M) ↔
      SingletonValid (erase M) := by
  have h : ∀ M, subst (litForm fun q => (q, true)) M = M := by
    intro M
    induction M with
    | prop a => rfl
    | falsePLL => rfl
    | and φ ψ ihφ ihψ => simp only [subst, ihφ, ihψ]
    | or φ ψ ihφ ihψ => simp only [subst, ihφ, ihψ]
    | ifThen φ ψ ihφ ihψ => simp only [subst, ihφ, ihψ]
    | somehow φ ih => simp only [subst, ih]
  rw [constantCircuits_iff_singleton, h]

/-- The atoms of a formula. -/
def atoms : PLLFormula → List String
  | .prop a => [a]
  | .falsePLL => []
  | .and φ ψ => atoms φ ++ atoms ψ
  | .or φ ψ => atoms φ ++ atoms ψ
  | .ifThen φ ψ => atoms φ ++ atoms ψ
  | .somehow φ => atoms φ

theorem solves_congr {F : String → Type} {X Y : ∀ a, Set (F a)} (φ : PLLFormula) :
    (∀ a ∈ atoms φ, X a = Y a) → ∀ d, Solves X φ d ↔ Solves Y φ d := by
  induction φ with
  | prop a =>
      intro h d
      show d ∈ X a ↔ d ∈ Y a
      rw [h a (List.mem_singleton.2 rfl)]
  | falsePLL => exact fun _ _ => Iff.rfl
  | and φ ψ ihφ ihψ =>
      intro h d
      exact and_congr (ihφ (fun a ha => h a (List.mem_append_left _ ha)) _)
        (ihψ (fun a ha => h a (List.mem_append_right _ ha)) _)
  | or φ ψ ihφ ihψ =>
      rintro h (d | d)
      · exact ihφ (fun a ha => h a (List.mem_append_left _ ha)) d
      · exact ihψ (fun a ha => h a (List.mem_append_right _ ha)) d
  | ifThen φ ψ ihφ ihψ =>
      intro h f
      exact forall_congr' fun d => imp_congr (ihφ (fun a ha => h a (List.mem_append_left _ ha)) d)
        (ihψ (fun a ha => h a (List.mem_append_right _ ha)) _)
  | somehow φ ih => exact fun h d => ih h d

/-- **(C), lattices.**  Validity in all `Lₙ` under regular valuations is
Medvedev's logic of singleton problems. -/
theorem lattices_iff_singleton (φ : PLLFormula) :
    LatticeValid φ ↔ SingletonValid φ := by
  classical
  constructor
  · intro h
    let as := atoms φ
    let val : String → Set (Fin as.length → Bool) :=
      fun a => {v | ∀ i : Fin as.length, as.get i = a → v i = true}
    obtain ⟨d, hd⟩ := (lattice_force_iff val φ Set.univ).1 (h _ val Set.univ)
    refine ⟨d, fun X => ?_⟩
    let v : Fin as.length → Bool := fun i => decide (() ∈ X (as.get i))
    refine (solves_congr φ (fun a ha => ?_) d).1 (hd v trivial)
    obtain ⟨i, hi⟩ := List.get_of_mem ha
    ext u
    constructor
    · intro hv
      have := (show v ∈ val a from hv) i hi
      exact hi ▸ of_decide_eq_true this
    · intro hu j hj
      exact decide_eq_true (hj ▸ hu)
  · rintro ⟨d, hd⟩ n val D
    exact (lattice_force_iff val φ D).2 ⟨d, fun x _ => hd _⟩

/-! ## 9. Finite problems and singleton problems

The paper's §7.2 logic is the singleton one.  `ML` is its schematic part: the
formulas all of whose substitution instances it contains.  (Ciardelli 2009,
Thm 3.4.5, proves this for inquisitive logic, on Kripke frames.) -/

theorem finite_sol {F : String → Type} (hF : ∀ a, Finite (F a)) :
    ∀ φ, Finite (Sol F φ)
  | .prop a => hF a
  | .falsePLL => inferInstanceAs (Finite Unit)
  | .and φ ψ => by
      have := finite_sol hF φ; have := finite_sol hF ψ
      exact inferInstanceAs (Finite (Sol F φ × Sol F ψ))
  | .or φ ψ => by
      have := finite_sol hF φ; have := finite_sol hF ψ
      exact inferInstanceAs (Finite (Sol F φ ⊕ Sol F ψ))
  | .ifThen φ ψ => by
      have := finite_sol hF φ; have := finite_sol hF ψ
      exact inferInstanceAs (Finite (Sol F φ → Sol F ψ))
  | .somehow φ => finite_sol hF φ

theorem nonempty_sol {F : String → Type} (hF : ∀ a, Nonempty (F a)) :
    ∀ φ, Nonempty (Sol F φ)
  | .prop a => hF a
  | .falsePLL => ⟨()⟩
  | .and φ ψ => (nonempty_sol hF φ).elim fun x => (nonempty_sol hF ψ).elim fun y => ⟨(x, y)⟩
  | .or φ _ => (nonempty_sol hF φ).elim fun x => ⟨.inl x⟩
  | .ifThen _ ψ => (nonempty_sol hF ψ).elim fun y => ⟨fun _ => y⟩
  | .somehow φ => nonempty_sol hF φ

/-- `p₀ ∨ … ∨ pₖ`. -/
def disj (p : Nat → String) : Nat → PLLFormula
  | 0 => .prop (p 0)
  | k + 1 => .or (disj p k) (.prop (p (k + 1)))

theorem disj_maps {T : Type} (p : Nat → String) (t : Nat → T) (k : Nat) :
    ∃ (g : Sol (fun _ => Unit) (disj p k) → T)
      (s : Nat → Sol (fun _ => Unit) (disj p k)),
      ∀ (Y : String → Set Unit) (X : Set T), (∀ i, () ∈ Y (p i) ↔ t i ∈ X) →
        (∀ e, Solves Y (disj p k) e → g e ∈ X) ∧
        (∀ i ≤ k, t i ∈ X → Solves Y (disj p k) (s i)) := by
  induction k with
  | zero =>
      refine ⟨fun _ => t 0, fun _ => (), fun Y X h => ⟨fun _ he => (h 0).1 he, fun i hi => ?_⟩⟩
      obtain rfl := Nat.le_zero.1 hi
      exact (h 0).2
  | succ k ih =>
      obtain ⟨g, s, H⟩ := ih
      have key : ∀ i, ∃ e : Sol (fun _ => Unit) (disj p (k + 1)),
          ∀ (Y : String → Set Unit) (X : Set T), (∀ i, () ∈ Y (p i) ↔ t i ∈ X) →
            i ≤ k + 1 → t i ∈ X → Solves Y (disj p (k + 1)) e := by
        intro i
        by_cases hk : i ≤ k
        · exact ⟨.inl (s i), fun Y X h _ hX => (H Y X h).2 i hk hX⟩
        · refine ⟨.inr (), fun Y X h hi hX => ?_⟩
          obtain rfl : i = k + 1 := by omega
          exact (h (k + 1)).2 hX
      choose s' hs' using key
      refine ⟨Sum.elim g fun _ => t (k + 1), s', fun Y X h =>
        ⟨?_, fun i hi hX => hs' i Y X h hi hX⟩⟩
      rintro (e | e) he
      · exact (H Y X h).1 e he
      · exact (h (k + 1)).1 he

/-- An injective supply of names: `atomName a i` is `i` letters `a`, then one
`b`, then `a`.  Built by `++`: the earlier definition went through
`String.toList`, whose proofs in core Lean use `Classical.choice`, so every
formula built with it did (2026-12-19).  The strings are the same. -/
def atomName (a : String) : Nat → String
  | 0 => "b" ++ a
  | i + 1 => "a" ++ atomName a i

theorem atomName_head_ne (x y : String) : "a" ++ x ≠ "b" ++ y := by
  intro h
  have ha : "a".toByteArray.data = #[97] := by decide
  have hb : "b".toByteArray.data = #[98] := by decide
  have h1 := congrArg (fun s : String => s.toByteArray.data[0]?) h
  simp only [String.toByteArray_append, ByteArray.data_append, ha, hb] at h1
  rw [Array.getElem?_append_left (by decide), Array.getElem?_append_left (by decide)] at h1
  exact absurd h1 (by decide)

theorem atomName_inj {a b : String} {i j : Nat} (h : atomName a i = atomName b j) :
    a = b ∧ i = j := by
  induction i generalizing j with
  | zero =>
      cases j with
      | zero => exact ⟨(String.append_right_inj _).1 h, rfl⟩
      | succ j => exact absurd h.symm (atomName_head_ne _ _)
  | succ i ih =>
      cases j with
      | zero => exact absurd h (atomName_head_ne _ _)
      | succ j =>
          obtain ⟨h1, h2⟩ := ih ((String.append_right_inj _).1 h)
          exact ⟨h1, h2 ▸ rfl⟩

/-- **`ML` is the schematic part of the singleton logic.** -/
theorem finiteProblem_iff_schematic (φ : PLLFormula) :
    FiniteProblemValid φ ↔ ∀ σ : String → PLLFormula, SingletonValid (subst σ φ) := by
  classical
  constructor
  · intro h σ
    obtain ⟨d, hd⟩ := h (fun a => Sol (fun _ => Unit) (σ a))
      (fun a => finite_sol (fun _ => inferInstance) _)
      (fun a => nonempty_sol (fun _ => inferInstance) _)
    exact ⟨fwd (fun _ => id) (fun _ => id) φ d, fun Y =>
      (transfer (fun _ => id) (fun _ => id) (X := fun a => {e | Solves Y (σ a) e})
        (fun _ _ h => h) (fun _ _ h => h) φ).1 d (hd _)⟩
  · intro h F hF hN
    have enum : ∀ a, ∃ (k : Nat) (t : Nat → F a), ∀ x, ∃ i ≤ k, t i = x := by
      intro a
      obtain ⟨n, ⟨e⟩⟩ := (hF a).exists_equiv_fin
      obtain ⟨x₀⟩ := hN a
      refine ⟨n, fun i => if h : i < n then e.symm ⟨i, h⟩ else x₀, fun x =>
        ⟨(e x).1, Nat.le_of_lt (e x).2, ?_⟩⟩
      simp
    choose k t ht using enum
    choose g s H using fun a => disj_maps (atomName a) (t a) (k a)
    choose ix hix using ht
    obtain ⟨e, he⟩ := h fun a => disj (atomName a) (k a)
    refine ⟨bwd g (fun a x => s a (ix a x)) φ e, fun X => ?_⟩
    let Y : String → Set Unit := fun q => {_u | ∃ a i, q = atomName a i ∧ t a i ∈ X a}
    have hY : ∀ a i, () ∈ Y (atomName a i) ↔ t a i ∈ X a := by
      intro a i
      constructor
      · rintro ⟨b, j, hq, hX⟩
        obtain ⟨rfl, rfl⟩ := atomName_inj hq
        exact hX
      · exact fun hX => ⟨a, i, rfl, hX⟩
    refine (transfer g _ (X := X) (Y := Y) (fun a => (H a Y (X a) (hY a)).1)
      (fun a x hx => (H a Y (X a) (hY a)).2 _ (hix a x).1 ?_) φ).2 e (he Y)
    rw [(hix a x).2]; exact hx

theorem singleton_of_finiteProblem {φ : PLLFormula} (h : FiniteProblemValid φ) :
    SingletonValid φ := h _ (fun _ => inferInstance) (fun _ => inferInstance)

/-! ## 10. The Kripke semantics of `ML`

Medvedev 1966, as reported by Ciardelli 2009, §3.4: the logic of finite
problems is the logic of the frames of nonempty subsets of a finite set,
ordered by `⊇`, under all persistent valuations. -/

/-- The Medvedev frame on a set `P` of points: the worlds are the nonempty
subsets of `P`, ordered by `⊇`.  The valuation is any persistent one; no world
is fallible; `Rₘ` is equality, so `◯` is transparent. -/
def medvedevModel (P : Type) (v : String → Set (Set P))
    (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a) : ConstraintModel where
  W := {D : Set P // D.Nonempty}
  Ri D E := E.1 ⊆ D.1
  Rm D E := E = D
  F := ∅
  V a := {D | D.1 ∈ v a}
  refl_i _ _ h := h
  trans_i h k _ hx := h (k hx)
  refl_m _ := rfl
  trans_m h k := k.trans h
  sub_mi h _ hx := h ▸ hx
  hered_F _ hw := hw
  hered_V h hw := hv _ _ _ h hw
  full_F hw := hw.elim

/-- Validity in every finite Medvedev frame, under every persistent
valuation. -/
def KripkeValid (φ : PLLFormula) : Prop :=
  ∀ (n : Nat) (v : String → Set (Set (Fin n)))
    (hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a) (D : {D : Set (Fin n) // D.Nonempty}),
    (medvedevModel (Fin n) v hv).force D φ

/-- Let each point `x` fix the actual solutions `X x` of the atoms, and let an
atom hold at `D` iff one candidate is correct at all points of `D`.  Then the
same is true of every formula. -/
theorem medvedev_force_iff {P : Type} {v : String → Set (Set P)}
    {hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a}
    {F : String → Type} (hF : ∀ a, Nonempty (F a)) (X : P → ∀ a, Set (F a))
    (hX : ∀ a D, D.Nonempty → (D ∈ v a ↔ ∃ u : F a, ∀ x ∈ D, u ∈ X x a))
    (φ : PLLFormula) : ∀ D : {D : Set P // D.Nonempty},
    (medvedevModel P v hv).force D φ ↔
      ∃ d : Sol F φ, ∀ x ∈ D.1, Solves (X x) φ d := by
  induction φ with
  | prop a => exact fun D => hX a D.1 D.2
  | falsePLL =>
      exact fun D => ⟨fun h => h.elim, fun ⟨_, h⟩ => D.2.elim fun x hx => (h x hx).elim⟩
  | and φ ψ ihφ ihψ =>
      intro D
      constructor
      · rintro ⟨h₁, h₂⟩
        obtain ⟨d, hd⟩ := (ihφ D).1 h₁
        obtain ⟨e, he⟩ := (ihψ D).1 h₂
        exact ⟨(d, e), fun x hx => ⟨hd x hx, he x hx⟩⟩
      · rintro ⟨d, hd⟩
        exact ⟨(ihφ D).2 ⟨d.1, fun x hx => (hd x hx).1⟩,
          (ihψ D).2 ⟨d.2, fun x hx => (hd x hx).2⟩⟩
  | or φ ψ ihφ ihψ =>
      intro D
      constructor
      · rintro (h | h)
        · obtain ⟨d, hd⟩ := (ihφ D).1 h
          exact ⟨.inl d, hd⟩
        · obtain ⟨d, hd⟩ := (ihψ D).1 h
          exact ⟨.inr d, hd⟩
      · rintro ⟨d | d, hd⟩
        · exact .inl ((ihφ D).2 ⟨d, hd⟩)
        · exact .inr ((ihψ D).2 ⟨d, hd⟩)
  | ifThen φ ψ ihφ ihψ =>
      intro D
      constructor
      · intro h
        have key : ∀ d : Sol F φ, ∃ e : Sol F ψ,
            ∀ x ∈ D.1, Solves (X x) φ d → Solves (X x) ψ e := fun d => by
          by_cases hE : {x | x ∈ D.1 ∧ Solves (X x) φ d}.Nonempty
          · obtain ⟨e, he⟩ := (ihψ ⟨_, hE⟩).1
              (h ⟨_, hE⟩ (fun _ hx => hx.1) ((ihφ ⟨_, hE⟩).2 ⟨d, fun _ hx => hx.2⟩))
            exact ⟨e, fun x hx hd => he x ⟨hx, hd⟩⟩
          · exact (nonempty_sol hF ψ).elim fun e =>
              ⟨e, fun x hx hd => (hE ⟨x, hx, hd⟩).elim⟩
        choose f hf using key
        exact ⟨f, fun x hx d hd => hf d x hx hd⟩
      · rintro ⟨f, hf⟩ E hE hφ
        obtain ⟨d, hd⟩ := (ihφ E).1 hφ
        exact (ihψ E).2 ⟨f d, fun x hx => hf x (hE hx) d (hd x hx)⟩
  | somehow φ ih =>
      intro D
      constructor
      · intro h
        obtain ⟨E, hE, hφ⟩ := h D (fun _ hx => hx)
        exact (ih D).1 ((show E = D from hE) ▸ hφ)
      · intro h E hE
        exact ⟨E, rfl, (medvedevModel P v hv).force_hered hE ((ih D).2 h)⟩

/-- **Medvedev's theorem.**  A formula is in the logic of finite problems iff it
is valid in every finite Medvedev frame. -/
theorem finiteProblem_iff_kripke (φ : PLLFormula) :
    FiniteProblemValid φ ↔ KripkeValid φ := by
  classical
  constructor
  · -- the candidates for every atom are the worlds; at `x` the correct ones are
    -- those that contain `x` and force the atom
    intro h n v hv D
    obtain ⟨d, hd⟩ := h (fun _ => {E : Set (Fin n) // E.Nonempty})
      (fun _ => inferInstance) (fun _ => ⟨D⟩)
    refine (medvedev_force_iff (fun _ => ⟨D⟩)
      (fun x a => {E | x ∈ E.1 ∧ E.1 ∈ v a}) (fun a E hE => ⟨fun hEa => ?_, ?_⟩) φ D).2
      ⟨d, fun x _ => hd _⟩
    · exact ⟨⟨E, hE⟩, fun x hx => ⟨hx, hEa⟩⟩
    · rintro ⟨u, hu⟩
      obtain ⟨x, hx⟩ := hE
      exact hv a u.1 E (fun y hy => (hu y hy).1) (hu x hx).2
  · -- the points are the choices of actual solutions for the atoms of `φ`
    intro h F hF hN
    let I := {s : Σ a, F a // s.1 ∈ atoms φ}
    have : Finite I := by
      have : Finite {a // a ∈ atoms φ} := (atoms φ).finite_toSet
      refine Finite.of_surjective
        (fun s : Σ a : {a // a ∈ atoms φ}, F a.1 => (⟨⟨s.1.1, s.2⟩, s.1.2⟩ : I)) ?_
      rintro ⟨⟨a, u⟩, ha⟩
      exact ⟨⟨⟨a, ha⟩, u⟩, rfl⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set I)
    let X : Fin n → ∀ a, Set (F a) :=
      fun x a => {u | ∃ ha : a ∈ atoms φ, (⟨⟨a, u⟩, ha⟩ : I) ∈ e.symm x}
    let v : String → Set (Set (Fin n)) := fun a => {D | ∃ u : F a, ∀ x ∈ D, u ∈ X x a}
    have hv : ∀ a D E, E ⊆ D → D ∈ v a → E ∈ v a :=
      fun _ _ _ hE ⟨u, hu⟩ => ⟨u, fun x hx => hu x (hE hx)⟩
    obtain ⟨d, hd⟩ := (medvedev_force_iff (hv := hv) hN X (fun _ _ _ => Iff.rfl) φ
      ⟨Set.univ, ⟨e ∅, trivial⟩⟩).1 (h n v hv _)
    refine ⟨d, fun Y => ?_⟩
    refine (solves_congr φ (fun a ha => ?_) d).1 (hd (e {s | s.1.2 ∈ Y s.1.1}) trivial)
    ext u
    show (∃ ha : a ∈ atoms φ, (⟨⟨a, u⟩, ha⟩ : I) ∈ e.symm (e _)) ↔ _
    rw [Equiv.symm_apply_apply]
    exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨ha, hu⟩⟩

/-- `ML` contains every theorem of PLL, with `◯` read as the identity; on
`◯`-free formulas, every theorem of IPC. -/
theorem finiteProblem_of_derivable {φ : PLLFormula} (p : LaxND [] φ) :
    FiniteProblemValid φ :=
  (finiteProblem_iff_kripke φ).2 fun n v hv D =>
    soundness_valid p (medvedevModel (Fin n) v hv) D

/-! ## 11. Screening cells -/

/-- `¬¬p ⊃ p` is in the singleton logic … -/
theorem dne_singleton (p : String) :
    SingletonValid (.ifThen (notPLL (notPLL (.prop p))) (.prop p)) :=
  ⟨fun _ => (), fun _ _ h => Classical.byContradiction fun hn =>
    h (fun _ => ()) fun _ hu => hn hu⟩

/-- … and not in `ML`. -/
theorem dne_not_finiteProblem (p : String) :
    ¬ FiniteProblemValid (.ifThen (notPLL (notPLL (.prop p))) (.prop p)) := by
  intro h
  obtain ⟨d, hd⟩ := h (fun _ => Bool) (fun _ => inferInstance) (fun _ => inferInstance)
  have h₁ := hd (fun _ => {!(show Bool from d fun _ => ())}) (fun _ => ())
    (fun _ hg => hg (!(show Bool from d fun _ => ())) rfl)
  exact (Bool.not_ne_self (show Bool from d fun _ => ())) (Eq.symm h₁)

/-- The solution of Kreisel–Putnam: ask `f` at the only solution of `¬p`. -/
def kpSol {A B C : Type} (f : (A → Unit) → B ⊕ C) : ((A → Unit) → B) ⊕ ((A → Unit) → C) :=
  Sum.map (fun x _ => x) (fun y _ => y) (f fun _ => ())

/-- The Kreisel–Putnam formula is in `ML`. -/
theorem kp_finiteProblem (p q r : String) : FiniteProblemValid
    (.ifThen (.ifThen (notPLL (.prop p)) (.or (.prop q) (.prop r)))
      (.or (.ifThen (notPLL (.prop p)) (.prop q))
        (.ifThen (notPLL (.prop p)) (.prop r)))) := by
  intro F _ _
  refine ⟨kpSol (A := F p) (B := F q) (C := F r), fun X f hf => ?_⟩
  have key : ∀ e : F q ⊕ F r,
      (Solves X (notPLL (.prop p)) (fun _ => ()) → Solves X (.or (.prop q) (.prop r)) e) →
      Solves X (.or (.ifThen (notPLL (.prop p)) (.prop q))
        (.ifThen (notPLL (.prop p)) (.prop r)))
        (Sum.map (fun x _ => x) (fun y _ => y) e) := by
    rintro (x | y) h
    · exact fun _ hn => h hn
    · exact fun _ hn => h hn
  exact key _ (hf fun _ => ())

/-- `p ∨ ¬p` is not in the singleton logic. -/
theorem em_not_singleton (p : String) :
    ¬ SingletonValid (.or (.prop p) (notPLL (.prop p))) := by
  rintro ⟨d | d, h⟩
  · exact h fun _ => ∅
  · exact h (fun _ => Set.univ) () trivial

/-- **The sentence of §7.2 read literally is REFUTED.**  If two constants
`p`, `q` are the statements `a = 1` and `a = 0` about one signal, then
`¬(p ∧ q)` is valid in all constant circuits and is not in the singleton
logic.  So the rewriting `litForm` in `constantCircuits_iff_singleton` is
needed. -/
theorem literal_reading_refuted (lit : Reading String) {p q : String}
    (hs : (lit p).1 = (lit q).1) (hp : (lit p).2 = true) (hq : (lit q).2 = false) :
    (∀ C : Set (Exec String), Constant C →
        CircuitValid lit C (notPLL (.and (.prop p) (.prop q)))) ∧
      ¬ SingletonValid (notPLL (.and (.prop p) (.prop q))) := by
  constructor
  · intro C _ w v _ h
    show v.1.1 = ∅
    refine Set.eq_empty_of_forall_notMem fun V hV => ?_
    have h₁ : V (lit p).1 v.2 = (lit p).2 := h.1 V hV _ (Nat.le_refl _)
    have h₂ : V (lit q).1 v.2 = (lit q).2 := h.2 V hV _ (Nat.le_refl _)
    rw [hs, h₂, hp, hq] at h₁
    exact Bool.noConfusion h₁
  · rintro ⟨d, h⟩
    exact h (fun _ => Set.univ) ((), ()) ⟨trivial, trivial⟩

/-- `◯` is not trivial on circuits in general: one signal that is low at time 0
and high afterwards gives `◯p` without `p`. -/
theorem somehow_proper : ∃ (C : Set (Exec String)) (w : (circuitModel (fun q => (q, true)) C).W),
    TimeInvariant C ∧
    (circuitModel (fun q => (q, true)) C).force w (.somehow (.prop "p")) ∧
    ¬ (circuitModel (fun q => (q, true)) C).force w (.prop "p") := by
  let C : Set (Exec String) := {V | ∀ a t, 1 ≤ t → V a t = true}
  have hC : TimeInvariant C := fun V hV d a t ht => hV a (t + d) (Nat.le_trans ht (Nat.le_add_right _ _))
  refine ⟨C, (⟨C, fun _ h => h, hC⟩, 0), hC, ?_, ?_⟩
  · intro v hv
    exact ⟨(v.1, v.2 + 1), ⟨rfl, Nat.le_succ _⟩, fun V hV x hx =>
      v.1.2.1 hV _ x (Nat.le_trans (Nat.le_add_left _ _) hx)⟩
  · intro h
    have := h (fun _ t => decide (1 ≤ t)) (fun _ t ht => decide_eq_true ht) 0 (Nat.le_refl _)
    exact Bool.noConfusion this

end PLLND.Circuits

/-! ### Axiom pins (measured by `#axioms_within_pin`) -/

#axioms_within PLLND.Circuits.constant_somehow_iff [propext, Quot.sound]
#axioms_within PLLND.Circuits.constantCircuits_iff_singleton [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.constantCircuits_iff_singleton_pos [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.constantCircuits_of_singleton [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.lattices_iff_singleton [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.finiteProblem_iff_schematic [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.finiteProblem_iff_kripke [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.finiteProblem_of_derivable [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.literal_reading_refuted [propext, Quot.sound]
#axioms_within PLLND.Circuits.dne_not_finiteProblem [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.Circuits.kp_finiteProblem []
#axioms_within PLLND.Circuits.somehow_proper [propext, Quot.sound]
-- `atomName` was within [propext, Classical.choice, Quot.sound] through
-- `String.toList` until 2026-12-19.
#axioms_within PLLND.Circuits.atomName [propext]
#axioms_within PLLND.Circuits.atomName_inj [propext, Quot.sound]
