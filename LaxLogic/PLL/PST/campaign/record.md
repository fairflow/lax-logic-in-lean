# PST: the campaign's record

Written 2026-12-18, after the fact.  The calculus was built on 2026-12-17,
designed at the request of M. Fairtlough in the session that also wrote the
semantics; it was not adopted from a source.  On 2026-12-18 a search of the
literature found the logic in print: it is M. Mendler's Propositional
Stabilisation Theory (PST) without the exclusion axiom that PST's reading of
its atoms adds.  Nothing in §1 to §6 is new mathematics: every statement is in
the Lean files named.  What the campaign adds is listed in §9, as goals, none
of them proved when this was written.

Notation: `↠` implication, `◯` the modality, `¬A` is `A ↠ ⊥`, `[] ⊢ A` a
derivation from no hypotheses.  A formula is **∨-free** if `∨` does not occur
in it (`OrFree`), **flat** if neither `∨` nor `◯` occurs (`Flat`), **◯-free**
if `◯` does not occur (`isIPL`).

    std C          :=  ¬¬C ↠ ◯C
    [X | Y] D      :=  (X ↠ D) ↠ ((Y ↠ D) ↠ D)        (`byCases' X Y D`)

## 1. The five questions, as they turned out

**1. What are the rules?**  The twelve rules of natural deduction for PLL
(`LaxND`, `LaxLogic/PLL/ND/NDCore.lean`), on judgments `Γ ⊢ φ` with `Γ` a
list, and seven axiom schemas (`CAx`, `CircuitLogic.lean`); §2.  Source of the
twelve rules: Fairtlough and Mendler 1997, mechanised in this repository long
before the campaign.  Source of the seven schemas: none.  Schemas 1 and 2 are
in the 1997 paper (its Theorem 4.5 and Figure 3); schemas 1 and 4 are the
calculus iLC-h of Fairtlough and Mendler, Studia Logica 73 (2003); schemas 5,
6 and 7 were found in no paper (§1.5).

**2. What is proved about it?**  All in Lean, each within
`[propext, Classical.choice, Quot.sound]`; the table is §5.

* Soundness and completeness for validity in all circuits:
  `[] ⊢ φ` iff `UnboundedValid φ` (`cirD_iff`).
* One circuit decides: that of all executions, each atom a signal of its own
  (`unboundedValid_iff_universal`).  This is Mendler's definition of PST,
  for formulas with no two atoms on one signal.
* A normal form: every formula is equivalent to a disjunction of ∨-free
  formulas (`nf`, `nf_equiv`); finite frames for ∨-free formulas
  (`cirD_of_frames`, `unboundedValid_iff_frames`).
* Decidability (`decUnboundedValid`), the disjunction property
  (`disjunction_property`), a deduction theorem (`CirD.ded`).
* The logic is not closed under substitution (`not_substitution_closed`); it
  is closed under substitution of flat formulas (`unboundedValid_subst`).
  Its substitution-closed part has a Kripke semantics on finite models
  (`schemValid_iff_frames`); the ◯-free formulas of that part are Medvedev's
  logic of finite problems (`schemValid_iff_finiteProblem`), which is
  Mendler's Theorem 4.10.

The standing list:

| | result | value | where |
|---|---|---|---|
| 1 | cut elimination | does not apply to `CirD`, which is natural deduction with axioms; no sequent calculus for this logic is in any source read, and none was designed.  OPEN, and not a goal | Mendler 2000 §5 asks for a proof system; none is given |
| 2 | finite model property | holds, in two forms in Lean: finite frames for the normal form (`unboundedValid_iff_frames`), and finite constraint models for the substitution-closed part.  The usual form (a finite constraint model of the logic refutes each non-theorem) is a goal, §9 | no source; proved here |
| 3 | deduction theorem | holds: `CirD (insert A Γ) B → CirD Γ (A ↠ B)` (`CirD.ded`) | 1997 paper, Proposition 2.2, for PLL; here for the extension |
| 4 | normalisation | does not apply: no term calculus is defined for the seven schemas | |
| 5 | Church–Rosser | does not apply | |
| 6 | disjunction property | holds (`disjunction_property`) | Mendler 2000, Proposition 4.1(i), from the semantics |
| 7 | existence property | does not apply: a propositional logic | |

Not proved, and not attempted before the campaign: the complexity of the
decision problem; independence of the seven schemas; a cut-free calculus.
(Independence was settled in stage 2: six of the seven are independent,
*wait* is derivable from *bounded*; `statements.md`, G6 and G7.)

**3. What should run, and why?**  A decision of validity exists
(`decUnboundedValid`), by evaluation over all pairs of sets of sets of atoms;
it serves up to three atoms.  Wanted: countermodels that the kernel checks
quickly (a frame and a world for each disjunct of the normal form), and
derivations that the kernel checks (a tree of moves).  There is no proof
search for this calculus, and no published route from a failed search to a
countermodel: completeness is by maximal theories (Zorn).  Who relies on the
answers: the paper's examples, and anyone checking a timing property stated
in PST.

**4. How do people use it?**  Until now: by the Lean lemmas of the namespace
`CirD` (`mp`, `ded`, `or_elim`, `bind`, …), in the completeness proof only.
Mendler uses PST semantically, to specify and compare timing analyses of
combinational circuits (his §3); he gives no derivations.  With the explorer
instance: a derivation a move at a time, an axiom instance as one move.

**5. Which calculi is it related to?**

* PLL: `CirD` extends `LaxND` by axioms; the extension is proper (`¬◯⊥`).
* IPC: the ◯-free theorems are more than IPC's (the schemas *split* and
  *linear* have ◯-free instances).  That they are axiomatised over IPC by
  such instances is Mendler's conjecture (§4.3 of his paper), a goal in §9.
* Medvedev's logic ML: the ◯-free formulas all of whose substitution
  instances are valid (above).
* iLC-h (Studia Logica 2003): PLL with `¬◯⊥` and a linearity schema for
  ∨-free formulas, complete for models in which a step may take infinite
  time.  Its formula (4) is valid here and is not a theorem there, so the
  two logics differ on ∨-free formulas.  (When this record was written the
  validity was a verdict of `decide`, evaluated compiled.  Since PROVED in
  stage 2: `Examples.fm4Derivable`, `Examples.validFm4`, and
  `Examples.fm4NeedsDelay`, in `LaxLogic/PLL/PST/Results/Examples.lean`.)
* LJS (Mendler, Formal Methods in System Design 17, 2000): another language,
  sound only; not compared.
* Inquisitive logics (Ciardelli, Iemhoff and Yang; Punčochář): the same
  shape, a base logic for ∨-free formulas with *split* on top and no closure
  under substitution.  Punčochář's papers could not be got; whether his
  general result covers this logic is not known to the campaign.
* Formalised elsewhere: nothing found.  Looked at: this repository; `qkcd`
  and `lax-logic-private` (no file on stabilisation or Medvedev);
  `leanprover/cslib` by code search for "Medvedev", "stabilisation", "lax
  logic", "inquisitive" on 2026-12-18 (no hit).

## 2. The rules

A judgment is `Γ ⊢ φ`, `Γ` a list of formulas.  The rules are those of
`LaxND`, with one more: an instance of a schema may be asserted.

| rule | asks | leaves |
|---|---|---|
| `iden` | `φ ∈ Γ` | nothing |
| `falsoElim` | | `Γ ⊢ ⊥` |
| `impIntro` | goal `φ ↠ ψ` | `φ :: Γ ⊢ ψ` |
| `impElim` | a formula `φ` | `Γ ⊢ φ ↠ ψ`, `Γ ⊢ φ` |
| `andIntro` | goal `φ ∧ ψ` | `Γ ⊢ φ`, `Γ ⊢ ψ` |
| `andElim1`, `andElim2` | the other conjunct | `Γ ⊢ φ ∧ ψ` |
| `orIntro1`, `orIntro2` | goal `φ ∨ ψ` | `Γ ⊢ φ`, resp. `Γ ⊢ ψ` |
| `orElim` | formulas `φ`, `ψ` | `Γ ⊢ φ ∨ ψ`, `φ :: Γ ⊢ χ`, `ψ :: Γ ⊢ χ` |
| `laxIntro` | goal `◯φ` | `Γ ⊢ φ` |
| `laxElim` | goal `◯ψ`, a formula `φ` | `Γ ⊢ ◯φ`, `φ :: Γ ⊢ ◯ψ` |
| `ax` | the goal is an instance of a schema | nothing |

The schemas (`CAx`), with the names used in Lean:

    1 noFail     ¬◯⊥
    2 orDist     ◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ
    3 split      (A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ)                A ∨-free
    4 linear     [α ↠ β | β ↠ α] D                               α, β flat; D ∨-free
    5 delay      [◯α ↠ ◯β | (◯α ↠ ◯β) ↠ ◯α] D                    α, β flat; D ∨-free
    6 wait       ◯A ↠ [A | std C] D                              A, C, D ∨-free
    7 bounded    (std C ↠ α) ↠ α                                 α flat; C ∨-free

In Lean the calculus is `CirD Γ φ` (`CircuitLogic.lean`, line 82): there is a
list `Δ` of formulas, each in the set `Γ` or an instance of a schema, with
`LaxND Δ φ`.  The family with the rule `ax`, as above, is the campaign's own
(§9, statement `CirNDIff`): it is what the explorer's moves follow.

No rule loses a choice in the sense of a search: there is no search.  The
rules that need data which the goal does not give are `impElim`, `andElim`,
`orElim` and `laxElim`.

## 3. The reading of a judgment

An **execution** gives each signal a Boolean at each time, `Exec S = S → ℕ →
Bool`; `shift V d` is `V` from time `d` on.  A **reading** `lit` gives each
atom a signal and a value: the atom `p` says "signal `(lit p).1` is stable at
`(lit p).2`".  Solutions and what solves what (`LSol`, `LSolves`,
`CircuitsLax.lean` lines 26 and 35) are Mendler's stabilisation bounds and his
relation `V ⊨ c : φ` (§2.2 of his paper), clause for clause:

    p            ()        the signal of p has the value of p at all times
    ⊥            ()        never
    φ ∧ ψ        (c, d)    c solves φ and d solves ψ
    φ ∨ ψ        inl c / inr d
    φ ↠ ψ        f         for all t and c: if c solves φ for shift V t, f c solves ψ for shift V t
    ◯φ           (n, c)    c solves φ for shift V n

`φ` is **valid** (`UnboundedValid`, `CircuitLogic.lean` line 23) if for every
type of signals and every reading one solution serves all executions.  This
is validity in all circuits in the sense of the 1997 paper, §7.2
(`unboundedValid_iff`), where a circuit is a set of executions and the
constraint model has the worlds `(D, t)`, `D` a time-invariant set of
executions of the circuit.

`Γ ⊢ φ` is read: in every such model, a world that forces all of `Γ` forces
`φ` (`cirD_force`).

Two differences from Mendler's text, both recorded as decisions: there is no
constant `true` (it is `⊥ ↠ ⊥`); and atoms are names with a reading, not his
`a = 1` and `a = 0`, so that the exclusion axiom `¬(a = 1 ∧ a = 0)` is not
part of the logic but of a reading (§9, `PSTComplete`).

## 4. The measure, and the truth lemma

The calculus has no search, so there is no measure of termination.  What its
correctness rests on, in place of a source:

* soundness of each schema in the model of all executions: `cax_sound`
  (`CircuitLogic.lean` line 443), with `cirD_sound`;
* the truth lemmas of the completeness proof, for a relatively maximal theory
  `W₀` and the frame of the theories above it: `truth_running`,
  `truth_waiting` (`CircuitFrames.lean` lines 577, 638), giving
  `cirD_of_frames`;
* that every finite frame is the frame of a circuit:
  `frameCircuit_represents`, `force_iff_tr` (`CircuitComplete.lean`).

All are in Lean.  The decision procedure terminates because it is a finite
enumeration (`FrameValid`), not a search.

## 5. The statements

All files are in `LaxLogic/PLL/Semantics/`; axioms `[propext,
Classical.choice, Quot.sound]` unless stated; all PROVED.

| statement | name | file |
|---|---|---|
| `LSolves`-validity in a circuit is forcing in its constraint model (1997, §7.2, stated there without proof) | `circuitValid_iff` | `CircuitsLax.lean` |
| `UnboundedValid φ ↔ ∀ S lit C, CircuitValid lit C φ` | `unboundedValid_iff` | `CircuitLogic.lean` |
| every instance of a schema is forced at every world of the model of all executions | `cax_sound` | `CircuitLogic.lean` |
| `CirD ∅ φ → UnboundedValid φ` | `cirD_sound` | `CircuitLogic.lean` |
| `CirD (insert A Γ) B → CirD Γ (A ↠ B)` | `CirD.ded` | `CircuitFrames.lean` |
| an ∨-free formula true in all frames on its atoms is derivable | `cirD_of_frames` | `CircuitFrames.lean` |
| `CirD Γ φ → CirD Γ (⋁ nf φ)`, and `α ∈ nf φ → CirD Γ α → CirD Γ φ` | `nf_equiv` | `CircuitComplete.lean` |
| `CirD ∅ φ ↔ UnboundedValid φ` | `cirD_iff` | `CircuitComplete.lean` |
| `UnboundedValid φ ↔ ∃ d, ∀ V : Exec String, LSolves pos φ d V` | `unboundedValid_iff_universal` | `CircuitComplete.lean` |
| `UnboundedValid φ ↔ ∃ α ∈ nf φ, FrameValid 𝒱 α`, for `𝒱` containing the atoms of `φ` | `unboundedValid_iff_frames` | `CircuitComplete.lean` |
| `DecidablePred UnboundedValid` | `decUnboundedValid` | `CircuitComplete.lean` |
| `UnboundedValid (φ ∨ ψ) → UnboundedValid φ ∨ UnboundedValid ψ` | `disjunction_property` | `CircuitComplete.lean` |
| for ◯-free `φ`: all substitution instances valid iff `φ` is in Medvedev's logic | `schemValid_iff_finiteProblem` | `CircuitSchematic.lean` |
| the substitution-closed part has no finite axiomatisation by schemas over PLL, given that Medvedev's logic has none over IPC (Maksimova, Skvortsov, Shehtman 1979: a hypothesis of the theorem, not proved here) | `schemValid_not_finitely_axiomatised` | `CircuitSchematic.lean` |
| some instance of *split* with `A` not ∨-free is not valid | `not_substitution_closed` | `CircuitSchematic.lean` |
| validity is preserved by substitution of flat formulas | `unboundedValid_subst` | `CircuitSchematic.lean` |
| all substitution instances valid iff forced in every finite model `upModel 𝒱 v` | `schemValid_iff_frames` | `CircuitSchematicFrames.lean` |

`#axioms_within` pins for these are at the end of each file.

OPEN before the campaign: none of the above.  Outside it: §1, question 2.

## 6. What runs

* `decide (UnboundedValid φ)`: the proved procedure, evaluated.  In the
  kernel it is slow; compiled (`#eval decide …`) it answered the twenty-six
  designed formulas of 2026-12-18 (three atoms at most) in seconds.  A
  compiled evaluation is not a kernel check: verdicts from it are marked so.
* Nothing else.  No certifier, no engine, no negative test: these are the
  campaign's stage 3.

## 7. Against the method's five stages

| stage | for this calculus |
|---|---|
| Survey | this record; the first act's decisions |
| Adopt | no source for the rules.  The family `CirND` and its two-way theorem with `CirD` stand for the rule table; the explorer instance is to be built |
| Prove | soundness, completeness, decidability, the disjunction property and a deduction theorem were proved before the campaign.  The campaign's goals are §9 |
| Run | to be built: countermodels by frames, derivations by moves |
| Explore | to be built |

## 8. What was not exercised

Reading a source for the rules and the rule table beside it; the second
transcription.  The semantics has a source (Mendler's §2.2), and §3 compares
the two clause by clause; that comparison is the operator's and was not made
by a cold reader before this record.  It is among the campaign's checks
(statements read back, stage 2).

## 9. The campaign's goals

Statements as named Lean types: `LaxLogic/PLL/PST/Statements.lean`, committed
before any proof; entries in `statements.md`.  In the order they are taken:

1. **`CirNDIff`**: the family `CirND` with the rule `ax` derives what `CirD`
   derives.  (What the explorer's moves are sound for.)
2. **`PSTComplete`**: for every reading, validity under that reading is
   derivability from the exclusion formulas of the reading.  With Mendler's
   reading this is: PST is PLL with the seven schemas and `¬(a = 1 ∧ a = 0)`.
   His §5 asks for "a complete axiomatization".
3. **`FragmentComplete`, `MendlerConjecture`**: the ◯-free valid formulas are
   those derivable in IPC from ◯-free instances of *split* and *linear*; and
   from Mendler's two schemes of §4.3, with exclusion.
4. **`FiniteModelProperty`**: a formula that is not valid is refuted in a
   finite constraint model in which every valid formula is forced.
5. **`SomehowAdmissible`**: `UnboundedValid (◯φ) → UnboundedValid φ`
   (Mendler's Proposition 4.1(ii)).
6. **`SomehowNotNot`, `ClassicalCollapse`**: `[] ⊢ ◯φ ↠ ¬¬φ`, and
   `¬¬φ ↠ φ ⊢ ◯φ ↠ φ` (his Proposition 4.2).
7. Independence of a schema from the other six, where a proof is at hand:
   *noFail*, *orDist*, *bounded* (by translations of `◯`), *split* (pointwise
   truth in frames), *linear* (a model on a frame that is not a chain).  For
   *delay* and *wait* the campaign has no argument either way: OPEN.

Not goals, with the reason: a cut-free calculus and the complexity of the
decision problem (no route in hand; reported OPEN); Mendler's Theorem 4.5 on
the algebra of one signal and his results on expressiveness, §4.4 (about PST
with one or two signals, not about the calculus); his timing analyses, §3
(applications of the semantics).
