import LaxLogic.PLL.PST.Statements

/-!
# PST: the standard part of the `◯`-free fragment, as a named statement

Added 2026-12-18, in stage 2 of the campaign, after `Statements.lean` was
committed.  One goal: Mendler's Theorem 4.10 (Logic J. IGPL 8(6), 2000, §4.3),
`S(PST-I) = MV`, in his form: a reading of the atoms is fixed, and the
instances are by `◯`-free formulas.

Mendler's definitions (§4.3): a *theory* is a set of `◯`-free propositions in
the constants `a = 0`, `a = 1`, closed under modus ponens; the *standard part*
`S(T)` of a theory `T` is the largest set of formulas, in propositional
variables, all of whose instances by propositions are in `T`.  `PST-I` is the
`◯`-free part of PST, and `MV` is Medvedev's logic of finite problems
(`FiniteProblemValid`, `Circuits.lean`).

`CircuitSchematic.lean` has the form in which all readings are taken at once
and the instances may contain `◯`: `schemValid_iff_finiteProblem`.

Notation of the comments: `⊨_lit φ` is `ValidFor lit φ`; `φ[σ]` is
`subst σ φ`.
-/

open PLLFormula

namespace PLLND.PST
open PLLND.Circuits

/-- The reading has constants `a = 1` for infinitely many signals `a`: `ρ`
picks constants that `lit` reads as statements, with the value 1, about
pairwise different signals.  It holds of Mendler's reading, where every
statement `a = 0`, `a = 1` is a constant, when there are infinitely many
signals. -/
def ManySignals {S : Type} (lit : Reading S) : Prop :=
  ∃ ρ : String → String, Function.Injective (fun q => (lit (ρ q)).1) ∧
    ∀ q, (lit (ρ q)).2 = true

/-- `φ` is in the standard part of the `◯`-free fragment under `lit`: every
instance of `φ` by `◯`-free formulas is valid under `lit`. -/
def StandardFor {S : Type} (lit : Reading S) (φ : PLLFormula) : Prop :=
  ∀ σ : String → PLLFormula, (∀ a, isIPL (σ a)) → ValidFor lit (subst σ φ)

/-- **Mendler's Theorem 4.10**, `S(PST-I) = MV`: under a reading with
infinitely many signals, the standard part of the `◯`-free fragment is
Medvedev's logic of finite problems.

    ManySignals lit  ⟹  ◯-free φ  ⟹  (StandardFor lit φ  ⟺  φ ∈ ML)
-/
def MendlerStandard : Prop :=
  ∀ (S : Type) (lit : Reading S), ManySignals lit →
    ∀ φ : PLLFormula, isIPL φ → (StandardFor lit φ ↔ FiniteProblemValid φ)

end PLLND.PST
