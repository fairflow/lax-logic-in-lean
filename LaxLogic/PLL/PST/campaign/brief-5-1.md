# Brief: PST, stage 5, task 1: a cut-free calculus for the ◯-free fragment of St

Written 2026-12-18, 23:44 GMT (the clock).  The target, the place of the
files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last).
The "Rules for every task" of `brief-2-1.md` hold word for word, with the
changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  Another agent is reading literature for the
same stage and writes `campaign/open-items-literature.md`; read it when it
appears (it may change your choice of base calculus).

## The task

The `◯`-free fragment of St is `IpcD IAx` (`PST/Statements.lean`): IPC
plus *split* (A flat) and *linear* (α, β, D flat), complete for
`UnboundedValid` on `◯`-free formulas (`fragmentComplete`,
`PST/Results.lean`).  Its theorems are not closed under substitution, and
no sequent calculus for it is known to us.  Design one in which cut is
admissible and the rules have a subformula property, and prove in Lean:

    C1  sound:     G Γ C → IpcD IAx {x | x ∈ Γ} C
    C2  complete:  (∀ γ ∈ Γ, isIPL γ) → isIPL C → IpcD IAx {x | x ∈ Γ} C → G Γ C
    C3  cut:       G Γ A → G (A :: Γ) C → G Γ C          (from C1 and C2)
    C4  analytic:  every formula in a derivation of Γ ⇒ C lies in a finite
                   set cl(Γ, C) computed from the end sequent, given as a
                   function, with the theorem
    C5  (if time allows) proof search: a choice-free procedure deciding G,
                   with a proof that it decides it

This is the fragment of a later task: the same for St with `◯` (six
rules, one per schema).  Design with that in view: each schema becomes one
rule.

## The operator's design (another is welcome; what counts is the theorem)

Sequents `Γ ⇒ C`, `Γ : List PLLFormula`.  G3ip core, the principal formula
kept in left rules: `ax` (atom in Γ), `botL`, `andL`, `andR`, `orL`,
`orR₁`, `orR₂`, `impR`, `impL` (`A→B ∈ Γ`, premises `Γ ⇒ A` and
`B :: Γ ⇒ C`).  Rules that move `∨` outwards on the left (sound in IPC):

    L→∧    A→(B∧B') ∈ Γ    premise  (A→B) :: (A→B') :: Γ ⇒ C
    L→→    A→(B→B') ∈ Γ    premise  ((A∧B)→B') :: Γ ⇒ C
    L∨→    (A∨A')→B ∈ Γ    premise  (A→B) :: (A'→B) :: Γ ⇒ C

and one rule for each schema:

    Split  A→(B∨B') ∈ Γ, A flat      premises (A→B) :: Γ ⇒ C  and  (A→B') :: Γ ⇒ C
    Lin    α, β, C flat, α, β ∈ cl   premises (α→β) :: Γ ⇒ C  and  (β→α) :: Γ ⇒ C

Note Mendler's scheme `lin` (`MAx` in `Statements.lean`) allows `α, β`
any `◯`-free formulas with a flat conclusion; use that form of *Lin* if
completeness needs it.  The closure `cl` is yours to fix: subformulas are
not enough once L→∧, L→→, L∨→ build new implications, and LC may need
comparisons such as `A` with `A→B` (Gödel semantics: `A → B` takes the
value of `B` when `A` is strictly above `B`, else 1).

**Route to C2** (a suggestion):
(a) `∨` first: with the rules above, `Γ ⇒ C` reduces to sequents with
`∨`-free left sides and a right side chosen among the members of
`nf C` (`nf`, `CircuitComplete.lean`; on ◯-free input its members are
◯-free).  The semantic fact to use: `∧Γ → C` is valid iff for every choice
of members `αᵢ ∈ nf γᵢ` some `β ∈ nf C` has `[αᵢ] ⇒ β` true in all chains.
(b) `∨`-free: a flat sequent true in all finite chains (truth `Tr` in mode
`true`, `CircuitFrames.lean`) is derivable by the core and *Lin*.  Saturate
by *Lin* over `cl`; a branch that no rule closes gives a chain countermodel
(its points are the classes of `cl` under the preorder the branch fixes),
or use the countermodels of G4c (`LaxLogic/PLL/G4/G4HComp.lean`) and
collapse to a chain.

## Order of work

1. **Statements first.**  Write `LaxLogic/PLL/PST/CutFree/Statements.lean`
   (namespace `PLLND.PST.CutFree`): the calculus as an inductive family,
   `cl`, and C1–C5 as named propositions (`def C1 : Prop := …`).  Check it,
   then commit that one file alone (`git add` with its path, then
   `git commit`): the one exception to "do not commit".  Nothing else is
   committed by you.
2. **Refute before building** (CLAUDE.md rule 9: designed cells, not a
   sweep).  Write an untrusted bounded proof search for G under `_out/cutfree/`
   (fuel, or `partial`), and run it on two or three designed valid sequents
   for each rule, chosen to need it: e.g. `((p→q)→r)→((q→p)→r)→r`; a
   sequent whose proof needs the Gödel strictness comparison; `(¬p→q∨r) ⇒
   (¬p→q)∨(¬p→r)`; `((p→q∨r)→s) ⇒ …`; and the valid formulas of
   `PST/Run/Corpus*.lean` that are ◯-free.  Check validity with
   `Run.validB` by `decide +kernel` (three atoms at most).  A valid sequent
   that the restricted calculus cannot derive refutes the restriction:
   widen `cl`, record it in your notes, and change the statements file
   (commit the change, saying why).
3. Prove C1, then C2, C3, C4; C5 if time allows.  Files
   `LaxLogic/PLL/PST/CutFree/Sound.lean`, `Complete.lean`, `Results.lean`
   (C1–C4 joined, each `theorem cN : CN`), more if you need them.  Build
   across your own files by target, `lake build LaxLogic.PLL.PST.CutFree.<File>`;
   do not add them to the lakefile.
4. Keep `LaxLogic/PLL/PST/campaign/cutfree-notes.md` as you go: the design
   as fixed, each refuted variant with its witness, what each proof rests
   on, where you are.  It is how the work survives a session that ends.

Axioms: within `[propext, Classical.choice, Quot.sound]` for C1–C4; C5
choice-free (`[propext, Quot.sound]`).  Each file ends with
`#axioms_within_file [...]`.

If after about four hours completeness (C2) is not in sight, stop, bring
the notes up to date, and report where it stands and what blocks it.

Report: the calculus as fixed (rules displayed), each of C1–C5 PROVED or
not with its theorem name and axioms, what the last check printed, the
refuted variants, anything in the modules you read that looked wrong.
