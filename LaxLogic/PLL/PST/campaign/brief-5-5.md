# Brief: PST, stage 5, task 5: the ◯-free fragment of Circuit-PLL

Header time from `date`: 2026-12-19 03:47 GMT.  The target, the place of
the files and the rules of the project are in
`LaxLogic/PLL/PST/campaign/decisions.md` (the first entry and the last
five).  The "Rules for every task" of `brief-2-1.md` hold word for word,
with the changes below; read them there first.  Root of the checkout:
`/Users/matthew/Lean/Sources/lax-logic-in-lean/.claude/worktrees/amazing-margulis-3a8d0e`.
Do not change directory.  Another agent works at the same time in
`LaxLogic/PLL/PST/CutFreeO/` and on `campaign/cutfreeo-notes.md`: do not
touch those.

## The logic

Fairtlough and Mendler, Propositional Lax Logic, I&C 1997, §7.1 (the
preprint text: lines 1127 to 1310 of
`/Users/matthew/Downloads/papers/pst-campaign/fairtlough-mendler-pll-1997-preprint.txt`;
read it, it is data).  Circuit-PLL is the theory of the constraint models
`M(I)` of timing diagrams `I` (worlds the Leibniz intervals).  It is a
different logic from St: there an atom is "stable from some time on", here
an atom is "constant 1 on the interval".  The literature report is
`campaign/open-items-literature.md`, Q3.

**This task is its `◯`-free fragment only** (CLAUDE.md rule 8), in the
form F&M's proof of their Proposition 7.3 reduces it to: a *word* is a
non-empty finite list of *states* (finite sets of atoms); `u ⊑ w` iff `u`
is a non-empty factor (contiguous sublist) of `w`; an atom `p` holds at `w`
iff `p` is in every state of `w`; `∧`, `∨` pointwise; `⊥` never;

    w ⊨ M ↠ N   iff   for every non-empty factor u of w, u ⊨ M implies u ⊨ N

and `M` is valid iff it holds at every word.  The reduction from timing
diagrams to words is F&M's argument, not mechanised here: say so in the
statements file's docstring, beside the definition.

## Goals (statements first; each ends PROVED, REFUTED or OPEN)

    E1  soundness of IPC: every ◯-free formula derivable in intuitionistic
        propositional logic (the library's IPLND, or LaxND on isIPL
        formulas) is valid
    E2  validity of F&M's ◯-free schemes: the Gabbay and de Jongh formula
          ((L ↠ M ∨ N) ↠ M ∨ N) ∧ ((M ↠ L ∨ N) ↠ L ∨ N)
            ∧ ((N ↠ L ∨ M) ↠ L ∨ M)  ↠  L ∨ M ∨ N
        Scott's axiom  ((¬¬M ↠ M) ↠ M ∨ ¬M) ↠ ¬M ∨ ¬¬M,
        and ¬¬p ↠ p for atoms p
    E3  split is not valid:  (¬p ↠ q ∨ r) ↠ (¬p ↠ q) ∨ (¬p ↠ r)  fails at
        the word [{q}, {p}, {r}] (the operator's witness, checked by hand)
    E4  not closed under substitution:  ¬¬(p ∨ q) ↠ p ∨ q  fails at
        [{p}, {q}]
    E5  incomparable with the ◯-free fragment of St:  ¬¬p ↠ p  is valid here
        and not in St (`Run.validB` with `decide +kernel`, through
        `Run.validB_iff`, `stComplete`); the split instance of E3 is in St
        and not valid here
    E6  (stretch) decidability of validity (F&M's Proposition 7.3: each
        formula denotes a regular language).  Any route; a bound on the
        length of a refuting word, if one can be proved, is the simplest.
        OPEN if not reached, with what was tried.

E2 is F&M's claim: refute before proving.  Check each scheme on designed
words first (a decidable truth function on a given word, with
`decide +kernel`, at the instances that look most likely to fail: three
or four letters for the Gabbay and de Jongh formula, whose frames are not
trees since two factors of a word share factors).  A scheme that fails is
REFUTED, with its word, and reported: that would be a finding about the
1997 paper, which only the reviewer takes further.

## Order of work and files

1. Statements first, in `LaxLogic/PLL/CircuitPLL/Statements.lean`
   (namespace `PLLND.CircuitPLL`): the semantics and E1 to E6 as named
   propositions; commit that file alone (`git add` with its path,
   `git commit`).  Nothing else is committed by you.
2. The designed cells.
3. Proofs in `LaxLogic/PLL/CircuitPLL/`; build by target,
   `lake build LaxLogic.PLL.CircuitPLL.<File>`; do not add them to the
   lakefile.
4. Notes: `LaxLogic/PLL/PST/campaign/circuitpll-notes.md`.

Axioms: within `[propext, Classical.choice, Quot.sound]`, and
`[propext, Quot.sound]` where it comes for free (the refutations by
`decide +kernel`).  Each file ends with `#axioms_within_file`.

If after about four hours the goals E1 to E5 are not in sight, stop and
report.

Report: each statement displayed, PROVED, REFUTED or OPEN with theorem
name and axioms, the last check's output, anything that looked wrong.
