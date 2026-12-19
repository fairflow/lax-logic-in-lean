# PST (the calculus `CirND`): the rule table

Written 2026-12-18 16:06 GMT, at stage 1 (Adopt), from the skill's
`templates/rule-table.md`.

This page lies beside the table of rules of the campaign's record
(`record.md` §2) for anyone who reads the family.  One row for each rule,
in the record's order.  Nothing is retyped from memory: the "as stated"
column is copied from `record.md` §2, and the output of `#rules` and of
`#slime` is pasted as Lean printed it.

Source: none.  The calculus was designed in this repository on 2026-12-17
(`decisions.md`, 14:31, "the paper and its version"): the twelve rules are
those of `LaxND` (`LaxLogic/PLL/ND/NDCore.lean`, natural deduction for PLL
after Fairtlough and Mendler 1997), and the rule `ax` asserts an instance
of one of seven schemas.  What stands in place of a source's figure is the
table of `record.md` §2.

The family: `PLLND.PST.CirND`, with `PLLND.PST.InstOf` for the instances of
the schemas, in `LaxLogic/PLL/PST/Statements.lean`.  The proof system:
`PLLND.PST.sys`, in `LaxLogic/PLL/PST/Explore.lean`.

Checked: fifteen derivations of what the record asserts, 15 of 15 as terms
of the family (`LaxLogic/PLL/PST/ExploreExamples.lean`), every one of the
thirteen rules in at least one of them; the same fifteen through the
explorer by the tactic, each mapped out and equal by `rfl` to its term
(`ExploreTest.lean`, sections 2 and 9).  The second transcription: does not
apply (below).

## Notation

| in the record | in Lean | note |
|---|---|---|
| `Γ ⊢ φ` | `CirND Γ φ` | `Γ : List PLLFormula`.  `CirND` is not registered as a turnstile, so `#rules` prints the application |
| `φ :: Γ ⊢ ψ` | `CirND (φ :: Γ) ψ` | a new hypothesis is the head of the list |
| `↠`, `∧`, `∨`, `◯`, `⊥` | `.ifThen`, `.and`, `.or`, `.somehow`, `.falsePLL` | notation scoped to `PLLND`; `#rules` prints it where that namespace is open |
| `¬A` | `notPLL A` | an abbreviation: `A ↠ ⊥` |
| `std C` | `std C` | an abbreviation: `¬¬C ↠ ◯C` |
| `[X \| Y] D` | `byCases' X Y D` | an abbreviation: `(X ↠ D) ↠ ((Y ↠ D) ↠ D)` |
| ∨-free | `OrFree` | no `∨` |
| flat | `Flat` | `OrFree φ ∧ isIPL φ`: no `∨` and no `◯` |
| ◯-free | `isIPL` | no `◯` |

## The rules

"Asks" and "leaves" are the record's two columns.  In the last column `Γ`
is the list of hypotheses of the goal; a refusal is the text of `step`'s
error.

| # | rule | as stated (`record.md` §2): asks / leaves | the constructor | agrees with `#rules` below? | the move, and what `step` asks and leaves |
|---|---|---|---|---|---|
| 1 | `iden` | asks `φ ∈ Γ` / leaves nothing | `CirND.iden` | yes | `iden`; asks that the goal be among the hypotheses (`decide (φ ∈ Γ)`); leaves nothing.  Refusal: "the goal is not among the hypotheses" |
| 2 | `falsoElim` | asks nothing / leaves `Γ ⊢ ⊥` | `CirND.falsoElim` | yes | `falsoElim`; asks nothing; leaves `Γ ⊢ ⊥`.  The constructor's `φ` is the goal |
| 3 | `impIntro` | asks goal `φ ↠ ψ` / leaves `φ :: Γ ⊢ ψ` | `CirND.impIntro` | yes | `impIntro`; asks that the goal be `φ ↠ ψ`; leaves `φ :: Γ ⊢ ψ`.  Refusal: "the goal is not an implication" |
| 4 | `impElim` | asks a formula `φ` / leaves `Γ ⊢ φ ↠ ψ`, `Γ ⊢ φ` | `CirND.impElim` | yes | `impElim φ`, at a goal `ψ`; asks nothing; leaves `Γ ⊢ φ ↠ ψ`, `Γ ⊢ φ` |
| 5 | `andIntro` | asks goal `φ ∧ ψ` / leaves `Γ ⊢ φ`, `Γ ⊢ ψ` | `CirND.andIntro` | yes | `andIntro`; asks that the goal be `φ ∧ ψ`; leaves `Γ ⊢ φ`, `Γ ⊢ ψ`.  Refusal: "the goal is not a conjunction" |
| 6 | `andElim1` | (one row with `andElim2`) asks the other conjunct / leaves `Γ ⊢ φ ∧ ψ` | `CirND.andElim1` | yes | `andElim1 ψ`, at a goal `φ`; asks nothing; leaves `Γ ⊢ φ ∧ ψ` |
| 7 | `andElim2` | as row 6 | `CirND.andElim2` | yes | `andElim2 φ`, at a goal `ψ`; asks nothing; leaves `Γ ⊢ φ ∧ ψ` |
| 8 | `orIntro1` | (one row with `orIntro2`) asks goal `φ ∨ ψ` / leaves `Γ ⊢ φ`, resp. `Γ ⊢ ψ` | `CirND.orIntro1` | yes | `orIntro1`; asks that the goal be `φ ∨ ψ`; leaves `Γ ⊢ φ`.  Refusal: "the goal is not a disjunction" |
| 9 | `orIntro2` | as row 8 | `CirND.orIntro2` | yes | `orIntro2`; asks that the goal be `φ ∨ ψ`; leaves `Γ ⊢ ψ`.  Refusal: "the goal is not a disjunction" |
| 10 | `orElim` | asks formulas `φ`, `ψ` / leaves `Γ ⊢ φ ∨ ψ`, `φ :: Γ ⊢ χ`, `ψ :: Γ ⊢ χ` | `CirND.orElim` | yes | `orElim φ ψ`, at a goal `χ`; asks nothing; leaves `Γ ⊢ φ ∨ ψ`, `φ :: Γ ⊢ χ`, `ψ :: Γ ⊢ χ` |
| 11 | `laxIntro` | asks goal `◯φ` / leaves `Γ ⊢ φ` | `CirND.laxIntro` | yes | `laxIntro`; asks that the goal be `◯φ`; leaves `Γ ⊢ φ`.  Refusal: "the goal is not of the form ◯φ" |
| 12 | `laxElim` | asks goal `◯ψ`, a formula `φ` / leaves `Γ ⊢ ◯φ`, `φ :: Γ ⊢ ◯ψ` | `CirND.laxElim` | yes | `laxElim φ`; asks that the goal be `◯ψ`; leaves `Γ ⊢ ◯φ`, `φ :: Γ ⊢ ◯ψ`.  Refusal: "the goal is not of the form ◯ψ" |
| 13 | `ax` | asks that the goal be an instance of a schema / leaves nothing | `CirND.ax` | yes | `ax s`, `s` the schema's name; asks `s.inst φ = true`, a Boolean test with `s.inst φ = true ↔ InstOf s φ` PROVED (`inst_iff`); leaves nothing.  Refusal: "the goal is not an instance of *s*: it is not of the form …", or "…: it has the form, and the side condition fails (…)" |

Five moves ask nothing of the goal and so apply at every judgment:
`falsoElim`, `impElim φ`, `andElim1 ψ`, `andElim2 φ`, `orElim φ ψ`.

The output of `#rules PLLND.PST.CirND`, pasted whole (with the notation of
`PLLND` open; in `#rules`, as the output shows, `for` lists a constructor's
explicit arguments that are not premises and `if` its side conditions):

```
PLLND.PST.CirND — 13 rules
iden
    ───────────
    CirND Γ φ
    if   φ ∈ Γ

falsoElim
    CirND Γ ⊥
    ───────────
    CirND Γ φ
    for  φ : PLLFormula

impIntro
    CirND (φ :: Γ) ψ
    ──────────────────
    CirND Γ (φ ↠ ψ)

impElim
    CirND Γ (φ ↠ ψ)      CirND Γ φ
    ────────────────────────────────
    CirND Γ ψ

andIntro
    CirND Γ φ      CirND Γ ψ
    ──────────────────────────
    CirND Γ (φ ∧ ψ)

andElim1
    CirND Γ (φ ∧ ψ)
    ─────────────────
    CirND Γ φ

andElim2
    CirND Γ (φ ∧ ψ)
    ─────────────────
    CirND Γ ψ

orIntro1
    CirND Γ φ
    ─────────────────
    CirND Γ (φ ∨ ψ)

orIntro2
    CirND Γ ψ
    ─────────────────
    CirND Γ (φ ∨ ψ)

orElim
    CirND Γ (φ ∨ ψ)      CirND (φ :: Γ) χ      CirND (ψ :: Γ) χ
    ─────────────────────────────────────────────────────────────
    CirND Γ χ

laxIntro
    CirND Γ φ
    ────────────
    CirND Γ ◯φ

laxElim
    CirND Γ ◯φ      CirND (φ :: Γ) ◯ψ
    ───────────────────────────────────
    CirND Γ ◯ψ

ax
    ───────────
    CirND Γ φ
    for  s : Schema
    if   InstOf s φ
```

## The schemas

The side condition of `ax` is the family `InstOf`, one constructor for each
schema.

| # | schema | as stated (`record.md` §2) | the constructor | agrees with `#rules` below? | the Boolean test in `step` |
|---|---|---|---|---|---|
| 1 | *noFail* | `¬◯⊥` | `InstOf.noFail` | yes | `instNoFail` |
| 2 | *orDist* | `◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ` | `InstOf.orDist` | yes | `instOrDist` |
| 3 | *split* | `(A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ)`; `A` ∨-free | `InstOf.split` | yes | `instSplit` |
| 4 | *linear* | `[α ↠ β \| β ↠ α] D`; `α`, `β` flat; `D` ∨-free | `InstOf.linear` | yes | `instLinear` |
| 5 | *delay* | `[◯α ↠ ◯β \| (◯α ↠ ◯β) ↠ ◯α] D`; `α`, `β` flat; `D` ∨-free | `InstOf.delay` | yes | `instDelay` |
| 6 | *wait* | `◯A ↠ [A \| std C] D`; `A`, `C`, `D` ∨-free | `InstOf.wait` | yes | `instWait` |
| 7 | *bounded* | `(std C ↠ α) ↠ α`; `α` flat; `C` ∨-free | `InstOf.bounded` | yes | `instBounded` |

Each test reads the parameters of the instance off the formula, by a
pattern, compares what is left with what the schema puts there (`decide` of
an equation of formulas), and then tests the side conditions;
`Schema.inst s χ` is the test of `s`, and

    s.inst χ = true ↔ InstOf s χ                    (inst_iff, PROVED)

The output of `#rules PLLND.PST.InstOf`, pasted whole (the notation open):

```
PLLND.PST.InstOf — 7 rules
noFail
    ──────────────────────────────────
    InstOf Schema.noFail (◯⊥).notPLL

orDist
    ───────────────────────────────────────────
    InstOf Schema.orDist (◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ)
    for  φ : PLLFormula,  ψ : PLLFormula

split
    ───────────────────────────────────────────────────────
    InstOf Schema.split ((A ↠ φ ∨ ψ) ↠ (A ↠ φ) ∨ (A ↠ ψ))
    for  φ : PLLFormula,  ψ : PLLFormula
    if   OrFree A

linear
    ───────────────────────────────────────────────────
    InstOf Schema.linear (byCases' (α ↠ β) (β ↠ α) D)
    if   Flat α
         Flat β
         OrFree D

delay
    ─────────────────────────────────────────────────────────────
    InstOf Schema.delay (byCases' (◯α ↠ ◯β) ((◯α ↠ ◯β) ↠ ◯α) D)
    if   Flat α
         Flat β
         OrFree D

wait
    ────────────────────────────────────────────────
    InstOf Schema.wait (◯A ↠ byCases' A (std C) D)
    if   OrFree A
         OrFree C
         OrFree D

bounded
    ─────────────────────────────────────────
    InstOf Schema.bounded ((std C ↠ α) ↠ α)
    if   Flat α
         OrFree C
```

## The functions the rules use

`#rules` prints a definition by its name.  These are the definitions that
occur in the constructors of `InstOf`, copied from the files by `sed -n`
(the line numbers are those of the files on 2026-12-18), not retyped.

`LaxLogic/PLL/Syntax/Formula.lean`, line 19:

```lean
abbrev notPLL (F: PLLFormula) : PLLFormula := ifThen F falsePLL
```

`LaxLogic/PLL/ND/NDCore.lean`, lines 47 to 55:

```lean
/-- A formula is an IPL formula iff it contains no `somehow`. -/
@[simp]
def isIPL : PLLFormula → Prop
  | .prop _     => True
  | .falsePLL   => True
  | .ifThen φ ψ => isIPL φ ∧ isIPL ψ
  | .and φ ψ    => isIPL φ ∧ isIPL ψ
  | .or φ ψ     => isIPL φ ∧ isIPL ψ
  | .somehow _  => False
```

`LaxLogic/PLL/Semantics/CircuitLogic.lean`, lines 40 to 57:

```lean
/-- No `∨`. -/
def OrFree : PLLFormula → Prop
  | .prop _ => True
  | .falsePLL => True
  | .and φ ψ => OrFree φ ∧ OrFree ψ
  | .or _ _ => False
  | .ifThen φ ψ => OrFree φ ∧ OrFree ψ
  | .somehow φ => OrFree φ

/-- No `∨` and no `◯`: a statement about single executions. -/
def Flat (φ : PLLFormula) : Prop := OrFree φ ∧ isIPL φ

/-- `¬¬C ⊃ ◯C`. -/
abbrev std (C : PLLFormula) : PLLFormula := .ifThen (notPLL (notPLL C)) (.somehow C)

/-- `(X ⊃ D) ⊃ (Y ⊃ D) ⊃ D`: the case distinction `X` or `Y`, towards `D`. -/
abbrev byCases' (X Y D : PLLFormula) : PLLFormula :=
  .ifThen (.ifThen X D) (.ifThen (.ifThen Y D) D)
```

`notPLL`, `std` and `byCases'` are abbreviations that unfold to
constructors of `PLLFormula`.  So a conclusion of `InstOf` written with one
is a pattern of constructors: `cases` on a hypothesis `InstOf s χ` takes it
apart (the proof of `inst_iff` does), and `#slime` finds no computed index
(below).

## In the Lean and not in the record's table

| what | why it is there |
|---|---|
| `Schema`, the seven names as a type | `ax` names its schema, and `InstOf` is indexed by it: the record's "an instance of a schema" with the schema given |
| `CirND` is into `Type` | a derivation is data, which the explorer's derivations map out to (`decisions.md`, 14:51, "what 'holds' means") |
| the explicit argument `φ` of `falsoElim`, and `φ`, `ψ` of `InstOf.orDist` and `InstOf.split` | as in `LaxND.falsoElim` and `CAx`; `#rules` lists them under `for` |
| in `Explore.lean`: `CirJ`, `Move`, `Move.rule`, `step`, `sys`; the Boolean tests `orFreeB`, `isIPLB`, `flatB`, `Schema.inst` | the proof system of the explorer and what `step` evaluates; each test has its equivalence PROVED (`orFreeB_iff`, `isIPLB_iff`, `flatB_iff`, `inst_iff`) |

## Side conditions from the prose

| condition | where in the record | which rules | how it is encoded |
|---|---|---|---|
| the goal is among the hypotheses | §2, row `iden` | `iden` | the constructor's hypothesis `φ ∈ Γ` (membership in the list); in `step`, `decide (φ ∈ Γ)` |
| the goal is an instance of a schema | §2, row `ax`, and the list of schemas | `ax` | the constructor's hypothesis `InstOf s φ`; in `step`, `s.inst φ` |
| ∨-free | Notation, and schemas 3 to 7 | `ax`, through `InstOf.split`, `linear`, `delay`, `wait`, `bounded` | hypotheses `OrFree _` of those constructors; in `step`, `orFreeB` |
| flat | Notation, and schemas 4, 5, 7 | `ax`, through `InstOf.linear`, `delay`, `bounded` | hypotheses `Flat _`; in `step`, `flatB` |

## The checks

* `#rules PLLND.PST.CirND`: 13 rules printed; the record's table has 13, in
  eleven rows (`andElim1` with `andElim2`, `orIntro1` with `orIntro2`).
* `#rules PLLND.PST.InstOf`: 7 rules printed; the record lists 7 schemas.
* `#slime` on the two controls (declared in `ExploreTest.lean`): the clean
  one passes, the other is reported, as a warning:

  ```
  PLLND.PST.ExploreTest.CleanControl — 1 indices, 2 constructors, 0 carrying green slime

    clean: nil, cons
  ```

  ```
  warning: PLLND.PST.ExploreTest.SlimedControl — 1 indices, 2 constructors, 1 carrying green slime

    app
      index 1  ms ++ ns
                ↳ computed by  HAppend.hAppend

    clean: nil
  ```

* `#slime PLLND.PST.CirND PLLND.PST.InstOf`: no computed index in either.

  ```
  PLLND.PST.CirND — 2 indices, 13 constructors, 0 carrying green slime

    clean: iden, falsoElim, impIntro, impElim, andIntro, andElim1, andElim2, orIntro1, orIntro2, orElim, laxIntro, laxElim, ax
  PLLND.PST.InstOf — 2 indices, 7 constructors, 0 carrying green slime

    clean: noFail, orDist, split, linear, delay, wait, bounded
  ```

* The skill has `#rules` and `#slime` stay in the file of the family.  That
  file is `Statements.lean`, which stage 1 does not change, so the four
  outputs above are pinned in `ExploreTest.lean` (`#guard_msgs`): a change
  to a constructor of `CirND` or of `InstOf` fails that file.
* Derivations of what the record asserts, as terms of the family
  (`ExploreExamples.lean`, namespace `PLLND.PST.Examples`), each with its
  place in the record and its name in the tests (`ExploreTest.lean`, where
  the tactic builds it again and the map out is equal to the term by
  `rfl`):

  | term | judgment | place in the record | in the tests |
  |---|---|---|---|
  | `lawR φ` | `⊢ φ ↠ ◯φ` | §1 question 1 and §2: the rules are the twelve of `LaxND`, those of the 1997 paper, whose law `◯R` this is | `derR` |
  | `lawM φ` | `⊢ ◯◯φ ↠ ◯φ` | the same; the law `◯M` | `derM` |
  | `lawF φ ψ` | `⊢ (φ ↠ ψ) ↠ (◯φ ↠ ◯ψ)` | the same; the law `◯F` | `derF` |
  | `lawS φ ψ` | `⊢ (◯φ ∧ ◯ψ) ↠ ◯(φ ∧ ψ)` | the same; the brief's last example, and `OSR` of `NDCore.lean` in `LaxND` | `derS` |
  | `axNoFail` | `⊢ ¬◯⊥` | §2, schema 1 | `derNoFail` |
  | `axOrDist` | `⊢ ◯(p ∨ q) ↠ (◯p ∨ ◯q)` | §2, schema 2 | `derOrDist` |
  | `axSplit` | `⊢ (p ↠ (q ∨ r)) ↠ ((p ↠ q) ∨ (p ↠ r))` | §2, schema 3 | `derSplit` |
  | `axLinear` | `⊢ [p ↠ q \| q ↠ p] r` | §2, schema 4 | `derLinear` |
  | `axDelay` | `⊢ [◯p ↠ ◯q \| (◯p ↠ ◯q) ↠ ◯p] r` | §2, schema 5 | `derDelay` |
  | `axWait` | `⊢ ◯p ↠ [p \| std q] r` | §2, schema 6 | `derWait` |
  | `axBounded` | `⊢ (std q ↠ p) ↠ p` | §2, schema 7 | `derBounded` |
  | `somehowNotNot φ` | `⊢ ◯φ ↠ ¬¬φ` | §9, goal 6 | `derNotNot` |
  | `classicalCollapse φ` | `¬¬φ ↠ φ ⊢ ◯φ ↠ φ` | §9, goal 6 | `derCollapse` |
  | `nothingFails φ` | `⊢ ◯⊥ ↠ φ` | §2, schema 1 with `falsoElim` | `derNothingFails` |
  | `orComm φ ψ` | `⊢ ◯(φ ∨ ψ) ↠ ◯(ψ ∨ φ)` | §2, the rules of `∨` | `derOrComm` |

* The proof system against the family, PROVED in `Explore.lean` within
  `[propext, Quot.sound]`: the moves are sound for `CirND` (`soundND`, S1,
  a definition since the family is into `Type`); every derivation of the
  family is one of the proof system (`toDer`, `famToDer`, S2); and the two
  round trips (`mapOut_toDer`, `toDer_mapOut`).  So `step` refuses no
  instance of a rule and accepts nothing that is not one.

## The second transcription

Does not apply: the rules have no source.  There is no figure for a cold
reader to transcribe.  What a second reading can compare is the table of
`record.md` §2 with the output of `#rules` above, which this page does row
by row.

## Divergences

None: there is no source to diverge from, and the family agrees with the
table of `record.md` §2 in every row.

The choices of representation are entries of `decisions.md`, 14:51 ("what
'holds' means"; "the encoding for the explorer").  What stage 1 chose within
them, each little to reverse:

| # | the choice | why |
|---|---|---|
| C1 | the proof system is named `sys` | the brief's recommendation.  A system named `PST` in the namespace `PLLND.PST` is `PLLND.PST.PST`, of which the linter `dupNamespace` warns ("The namespace 'PST' is duplicated in the declaration 'PLLND.PST.PST'") |
| C2 | a move carries formulas, and no number of a hypothesis | the decision of 14:51; `iden` needs no number, and an elimination names the formula it eliminates |
| C3 | a goal is shown with the oldest hypothesis first (`⟨[b, a], c⟩` as `a, b ⊢ c`) | as a sequent is written; a new hypothesis appears next to `⊢` |
| C4 | a refusal of `ax s` says which of the two failed, the form or the side condition | the test of the form alone is `Schema.test false`; it serves the message only, and nothing is proved of it |
| C5 | the moves proposed at a goal (`candidates`) are a part of those that apply | five rules apply at every goal for every formula; what is proposed is in the header of `ExploreTactic.lean` |

## Errors of transcription

None found.  What looked: `#rules` against the record's table, row by row;
`#slime`; fifteen derivations as terms; S1, S2 and the two round trips; the
`#guard`s of `ExploreTest.lean`, section 1, one or two for each rule.

| what | found by | repaired in (commit) | what was built again |
|---|---|---|---|
