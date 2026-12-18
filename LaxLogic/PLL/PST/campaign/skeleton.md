# PST: the source's numbered results

The source for the semantics: M. Mendler, "Characterising combinational
timing analyses in intuitionistic modal logic", Logic Journal of the IGPL
8(6), 821–853, 2000, in the author's preliminary version (32 pages; kept at
`/Users/matthew/Downloads/papers/pst-campaign/mendler-igpl-2000-preprint.pdf`).
No LaTeX exists for it, so the numbers below were read from the text
extracted with `pdftotext -layout`, where the symbols `◯`, `⊃` and the Greek
letters are lost; each item was read in its paragraph.  The journal's
numbering may differ.

The calculus has no source (`record.md`).  The paper whose style the
campaign's own paper follows is listed at the end, by section.

"Here" is: what the campaign's Lean has for the item.  PROVED items give the
Lean name; a goal gives its name in `LaxLogic/PLL/PST/Statements.lean`.

| item | page | what it says | here |
|---|---|---|---|
| §2.1 | 4 | the formulas: `true`, `false`, `a = 0`, `a = 1`, `∧`, `∨`, `⊃`, `◯` | `PLLFormula`; no `true`; atoms are names with a reading (decision of 14:51) |
| §2.2, the sets of bounds | 5 | bounds of a formula: one point for atoms, products, sums, functions, `ℕ ×` for `◯` | `LSol` |
| §2.2, the clauses | 6 | `V ⊨ c : φ`, with time shift in the clauses for `⊃` and `◯` | `LSolves`, clause for clause |
| §2.2 | 6 | a behaviour is a time-invariant set of waveforms; `C ⊨ c : φ` | `TimeInvariant`; `∃ d, ∀ V ∈ C, LSolves lit φ d V` (`circuitValid_iff`) |
| Proposition 2.1 | 6 | monotonicity in the behaviour and in the bound | the first half is `force_hered` of the constraint model; the order on bounds is not in Lean.  Not a goal |
| Proposition 2.2 | 7 | elementary formulas have least bounds | not in Lean.  Not a goal (about bounds, not about the calculus) |
| Proposition 2.3 | 8 | the clauses as a predicate-logic formula | the definition of `LSolves`.  Not a goal |
| Proposition 2.6 | 9 | `¬¬φ` and the stationary behaviour (ternary valuations) | not in Lean.  Not a goal |
| Proposition 2.8 | 10 | atoms `a = E` for Boolean expressions `E` | not in Lean.  Not a goal |
| Proposition 2.10 | 11 | the dynamic reading: `◯` as `¬¬`, `∨` as a dynamic disjunction | not in Lean.  Related to the translation used for `FragmentComplete`; not a goal |
| Definitions 3.1 to 3.3, Theorem 3.4 | 12 to 14 | timing models and analyses; correct and exact analyses exist | not in Lean.  Not goals (applications) |
| §4.1 | 22 | PST is closed under modus ponens and contains PLL, properly: `¬◯false` | `cirD_sound`, `cax_sound`; properness is the goal `Independent noFail` |
| Proposition 4.1(i) | 22 | the disjunction property | PROVED, `disjunction_property` |
| Proposition 4.1(ii) | 22 | `◯φ ∈ PST` implies `φ ∈ PST` | goal `SomehowAdmissible` |
| Proposition 4.2 | 23 | with `¬¬φ ⊃ φ`, `◯φ ≡ φ`; by `◯φ ⊃ ¬¬φ ∈ PST` | goals `SomehowNotNot`, `ClassicalCollapse` |
| Definition 4.3, Proposition 4.4 | 23 | constraint frames and their modal Heyting algebras | `ConstraintModel` (`LaxLogic/PLL/Semantics/Kripke.lean`) |
| Theorem 4.5 | 24 | the algebra of PST on one signal is that of the frame `4 × 4 × 2` | not in Lean.  Not a goal |
| Propositions 4.6, 4.7 | 25 | linear behaviours: PST-I with linearity; its substitution-closed part is LC | not in Lean.  Not goals |
| Proposition 4.8 | 25 | constant behaviours, axiomatised over PST-I | not in Lean as stated; constant circuits are in `Circuits.lean` (`constantCircuits_iff_singleton`) |
| Proposition 4.9 | 26 | the substitution-closed part of PST-IC is Medvedev's logic | not in Lean as stated |
| Theorem 4.10 | 26 | the substitution-closed part of PST-I is Medvedev's logic (proof sketched from Miglioli et al. 1989, Theorem 18) | PROVED, `schemValid_iff_finiteProblem`, by another proof |
| the remark after 4.10 | 26 | no finite axiomatisation of that part by structural schemes | PROVED from a named hypothesis, `schemValid_not_finitely_axiomatised` |
| the conjecture after 4.10 | 26 | PST-I is axiomatised by two schemes and exclusion | goal `MendlerConjecture` |
| Proposition 4.11 | 27 | PST is time invariant and closed under sub-behaviours | `force_hered`; not a goal |
| Theorems 4.12, 4.14 | 27, 28 | expressiveness on one signal; s-sequences | not in Lean.  Not goals |
| §5 | 30 | future work: a complete axiomatisation and the complexity of deciding PST; a proof system that also computes bounds is conjectured | axiomatisation: PROVED for the logic without exclusion (`cirD_iff`), goal `PSTComplete` with it.  Complexity: OPEN, not a goal.  Bounds from proofs: OPEN, not a goal |

## The 1997 paper, by section

M. Fairtlough and M. Mendler, "Propositional Lax Logic", Information and
Computation 137(1), 1–33, 1997 (the preprint, 36 pages, kept in the same
folder).

1. Introduction.
2. Propositional Lax Logic: Lemma 2.1; Proposition 2.2 (deduction theorem);
   Theorem 2.3 (Hilbert and Gentzen systems agree); Theorem 2.4 (strong
   conservativity); Theorem 2.5 (strong extensionality); Theorem 2.6 (cut
   elimination); Lemma 2.7; Theorem 2.8 (decidability).
3. Constraint models: Theorem 3.3 (soundness); Theorem 3.5.
4. Completeness: Theorem 4.1 (Goldblatt); Lemmas 4.2, 4.3; Theorem 4.4
   (completeness); Theorem 4.5; Theorem 4.6 (finite model property).
5. Embedding of PLL in classical modal logic: Theorem 5.1.
6. Some abstract constraint models: Propositions 6.1 to 6.5.
7. Two concrete classes of constraint models.  7.1 Combinational circuits I:
   Propositions 7.1 to 7.3.  7.2 Combinational circuits II: Propositions 7.4,
   7.5.
8. Conclusion.  9. Acknowledgements.
