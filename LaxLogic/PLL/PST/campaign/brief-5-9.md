# Brief: PST, stage 5, task 9: the closure of St under substitution

Header time from `date`: 2026-12-19 09:27 GMT.  The target, the place of the files and
the rules of the project are in `LaxLogic/PLL/PST/campaign/decisions.md`
(the first entry and the last).  The "Rules for every task" of
`brief-2-1.md` hold word for word, with the changes below; read them there
first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  The operator edits the paper in `PSTPaper/` at
the same time: do not touch it.

## The question

`LaxLogic/PLL/PST/Closure/Statements.lean` (committed, read it first) states
C1 to C7.  In short: the least logic that contains the valid formulas of St
and is closed under substitution (`Closure`, defined with `Derives` of
`LaxLogic/PLL/Semantics/CircuitSchematic.lean`) is Dummett's LC (`LC`, IPC
from instances of `(A ↠ B) ∨ (B ↠ A)`) with `◯` read as `¬¬` (`nn`, in
`LaxLogic/PLL/Semantics/CircuitFrames.lean`).  The core, Medvedev's logic
ML (`FiniteProblemValid`), is strictly smaller than St₀, and LC strictly
larger.

## Your file

`LaxLogic/PLL/PST/Closure/Proofs.lean`, namespace `PLLND.PST.SubstClosure`
(the namespace of the statements).  One theorem per goal, with these names:
`closureIffLC : ClosureIffLC`, `closureIffLCFrag : ClosureIffLCFrag`,
`closureOfAxioms : ClosureOfAxioms`, `closureSomehow : ClosureSomehow`,
`coreSubValid : CoreSubValid`, `coreWitness : CoreWitness`,
`closureWitness : ClosureWitness`.  You may import any module of
`LaxLogic/PLL/` (`LaxLogic.PLL.PST.Results` and
`LaxLogic.PLL.PST.Results.Examples` included).  Check with

    gtimeout 900 lake env lean -M 8000 LaxLogic/PLL/PST/Closure/Proofs.lean

## The operator's design (another is welcome)

Library facts: `cirD_iff : CirD ∅ φ ↔ UnboundedValid φ` and `cirD_sound`
(`CirD` is PLL from instances of `CAx`, `CircuitLogic.lean`);
`laxND_subst`, `subst_subst`, `subst_id`, `schemValid_iff_finiteProblem`,
`finiteProblem_subst`, `finiteProblem_mp` (`CircuitSchematic.lean`);
`Examples.notValidLinear` (`(p ↠ q) ∨ (q ↠ p)` is not valid); `std`,
`byCases'`.  Look in `LaxLogic/PLL/ND/` for weakening and cut on
`LaxND` and `IPLND` before writing your own.

1. **Closure is closed under PLL.**  If `Closure χ` for each `χ ∈ Δ` and
   `LaxND Δ φ`, then `Closure φ` (cut).  Likewise `LC` under `IPLND`, and
   `LC` is closed under substitution of `◯`-free formulas.
2. **`nn` maps PLL to IPC**: `LaxND Δ φ → IPLND (Δ.map nn) (nn φ)`; `◯`I
   becomes `φ ⊢ ¬¬φ`, `◯`E becomes `¬¬φ, (φ ⊢ ¬¬ψ) ⊢ ¬¬ψ`.  `nn` commutes
   with substitution up to `σ ↦ nn ∘ σ`, and is the identity on `◯`-free
   formulas.
3. **Every substitution instance of a schema of St is in LC under `nn`**:
   `CAx χ → LC (nn (subst σ χ))`.  The substituted components are arbitrary
   formulas, so the side conditions do not help and are not needed.  From
   Dummett's schema: *split* by cases on `(φ ↠ ψ) ∨ (ψ ↠ φ)`; *linear* by
   cases on `(α ↠ β) ∨ (β ↠ α)`; *noFail* is `¬¬¬⊥` in IPC; *orDist*
   `¬¬(φ ∨ ψ) ↠ ¬¬φ ∨ ¬¬ψ` by cases on `¬φ ∨ ¬¬φ` and `¬ψ ∨ ¬¬ψ` (each is
   Dummett's schema with `B := ¬A`, up to IPC); *delay* by cases on
   `¬α ∨ ¬¬α` (with `¬α` the first case `¬¬α ↠ ¬¬β` holds, with `¬¬α` the
   second); *wait* and *bounded* in IPC, since `nn (std C)` is
   `¬¬C ↠ ¬¬C`.  With 1 and 2 this gives C1 from left to right.
4. **The closure contains LC**: `linCell` is valid (`cirD_sound` of the
   *linear* axiom with atoms); substitute `r := (A ↠ B) ∨ (B ↠ A)`,
   `p := A`, `q := B`; both premises are IPC theorems.
5. **In the closure, `◯ψ` is `¬¬ψ`** (C4): `◯ψ ↠ ¬¬ψ` is valid (St proves
   it; `Basic.somehowNotNot` or `decide` on an atom then substitute);
   `¬¬ψ ↠ ◯ψ` from the valid `bounded` instance `((std c) ↠ a) ↠ a` with
   atoms, substituting `a := std ψ`, `c := ψ`, then modus ponens with the
   identity.  Then `Closure (nn φ ↠ φ)` and `Closure (φ ↠ nn φ)` by
   induction on `φ` (PLL proves the congruences, `◯` included), and with
   4 and 1 this gives C1 from right to left.
6. C2 from C1.  C3: `CAx A → UnboundedValid A` one way; the other, a valid
   `A` has a `CirD` derivation, and `laxND_subst` carries it to any
   instance.  C5 from `schemValid_iff_finiteProblem` with `σ := .prop`.
   C6: if `linCell` were in ML, so would be its instance with
   `r := (p ↠ q) ∨ (q ↠ p)` (`finiteProblem_subst`), hence Dummett's formula
   (`finiteProblem_mp`), hence it would be valid (C5), against
   `Examples.notValidLinear`.  C7 from 4 and `Examples.notValidLinear`.

End the file with `#axioms_within PLLND.PST.SubstClosure.<name> [propext,
Classical.choice, Quot.sound]` for each goal.
