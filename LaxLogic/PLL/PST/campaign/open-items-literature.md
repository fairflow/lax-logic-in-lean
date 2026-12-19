# PST, stage 5, task 0: the literature on the results left OPEN

Started 2026-12-18 23:46 GMT, finished 2026-12-19 00:03 GMT (the clock).
Brief: `brief-5-0.md`.  Not committed.
No Lean, no builds.  Each citation says how it was used:
**[full]** the full text was read (or the part named),
**[abstract]** only the abstract or a publisher's or arXiv page,
**[memory]** from the writer's memory, not checked in this task.
Downloads: `/Users/matthew/Downloads/papers/pst-campaign/`.

Throughout, `St⁰` is the `◯`-free fragment of St (`IpcD IAx`), `nf` the
normal form of `CircuitComplete.lean` (lines 476–482: `nf (φ → ψ) =
choices (nf φ) (nf ψ)`, the inquisitive "resolutions"), and a formula is
*flat* when it is `∨`-free.

## 0. The one finding that places St⁰ in the literature

**[full]** T. Ferguson and V. Punčochář, "Structural completeness and
superintuitionistic inquisitive logics", WoLLIC 2023 (LNCS, volume
13923 [memory]).  Public
copy at `https://www.mathstat.dal.ca/wollic2023/papers/ferguson-puncochar.pdf`,
saved as `ferguson-puncochar-wollic2023.pdf` and `.txt` (the decisions file
had it as "could not be got"; this copy was got).  What it says:

* A *gsi-logic* is a set of formulas containing IPC, not containing `⊥`,
  closed under modus ponens and under substitutions of flat formulas for
  atoms (closure under all substitutions is not required).  It is
  *inquisitive* when it contains every instance of
  *Split* `(α → ψ ∨ χ) → (α → ψ) ∨ (α → χ)`, `α` flat, and has the
  disjunction property.
* InqIL = IPC ⊕ Split is the weakest inquisitive gsi-logic and InqB (=
  InqIL ⊕ `¬¬α → α`, `α` flat) the strongest.
* For every standard (substitution-closed) intermediate logic Λ there is
  exactly one inquisitive gsi-logic that conservatively extends the flat
  fragment of Λ (they cite Punčochář, "A generalization of inquisitive
  semantics", J. Philos. Logic 45, 2016, where these are called
  G-logics; I did not read that paper).  Lemma 5(a): an inquisitive
  gsi-logic Λ is InqIL ⊕ Λ^df, its flat theorems added to InqIL as axioms.
* The disjunctive form theorem (their Theorem 1, proof given): in InqIL
  every formula is equivalent to a disjunction of flat formulas, by the
  same recursion as `nf` (for `→`: `⋁_{f : I→J} ⋀_{i∈I} (βᵢ → γ_{f(i)})`).
* Proposition 4: LC = IPC ⊕ PreLin = IPC ⊕ FullSplit (Split with the
  antecedent unrestricted), after Dummett 1959.
* InqIL and InqB were first studied by Miglioli, Moscato, Ornaghi, Quazza
  and Usberti, "Some results on intermediate constructive logics", NDJFL
  30 (1989), as `Fint` and `Fcl`; the schematic fragment of InqB is
  Medvedev's logic ML (proved there); for InqIL the same is true by
  Grilletti, "Medvedev logic is the logic of finite distributive lattices
  without top element", AiML 14 (2022).  (Both as cited by Ferguson and
  Punčochář; I read neither.)

**Consequence (mine, from the above).**  St⁰ is the inquisitive gsi-logic
over the flat fragment of LC: it contains IPC and Split, has the
disjunction property, its validity is "some member of `nf φ` is a flat LC
theorem", and its flat fragment is that of LC.  In Ferguson and
Punčochář's notation St⁰ = InqIL ⊕ LC^df, sandwiched InqIL ⊆ St⁰ ⊆ InqB.
Since the schematic fragments of InqIL and InqB are both ML, so is that of
St⁰ (schematic fragments are monotone in the logic): this agrees with
Theorem 7.7 of the paper (as the decisions file states it: schematic
validity on `◯`-free formulas is Medvedev's logic) and gives a second
route to it from published results.  The literature's name
for St⁰ would be "the inquisitive extension of LC" (no paper found that
studies this one logic by itself).

## Q1. Complexity

### (a) Propositional inquisitive logic InqB

* **[full]** M. Hannula, J. Kontinen, J. Virtema, H. Vollmer, "Complexity
  of propositional logics in team semantics", arXiv 1504.06135 v2 (5 Jan
  2017; the comments say the main result was generalised and the title
  changed, so this is the version that went to ACM TOCL 19(1), 2018 [the
  TOCL page itself returned 403]).  **It does not treat InqB.**  Its logics
  are propositional independence logic PL[⊥c], inclusion logic PL[⊆] and
  team logic PL[∼] (classical negation `∼`).  Results (Table 1): SAT and VAL
  of PL[∼] and of PL[⊥c, ⊆, ∼] are complete for AEXPTIME(poly),
  alternating exponential time with polynomially many alternations; VAL of
  PL[⊥c] is NEXPTIME-hard and in coNEXPTIME^NP; VAL of PL[⊆] is
  coNP-complete.  The upper bound (Theorem 5) guesses a team (a set of
  assignments, possibly of exponential size) and runs an alternating
  model-checking algorithm whose alternations are bounded by the size of
  the formula.  The lower bound (Theorems 6, 7) extends Orponen's
  characterisation of the exponential hierarchy: AEXPTIME(poly) is
  captured by a polynomial-time oracle machine under a prefix of
  polynomially many quantified oracles (exponentially large sets), and
  that prefix is simulated in PL[∼].  Proposition 4: the intuitionistic
  (inquisitive) disjunction `φ ⩔ ψ = ∼(∼φ ∧ ∼ψ)` and the intuitionistic
  implication `φ ⊸ ψ = (∼φ ⩔ ψ) ⊗ ∼(p ∨ ¬p)` (`⊗` the dual of the split
  disjunction) have polynomial-size translations into PL[∼].  The brief's
  attribution of an InqB result to this paper is not borne out by the
  text: InqB is not studied there.
* **[abstract]** J. Virtema, "Complexity of validity for propositional
  dependence logics", GandALF 2014 (EPTCS 161), journal version Inform.
  and Comput. 253 (2017): validity of propositional dependence logic PD is
  NEXPTIME-complete.
* **[full, abstract and introduction]** M. Hannula, "Validity and
  entailment in modal and propositional dependence logics", LMCS 15(2:4),
  2019 (arXiv 1608.04301 v5): entailment for propositional and modal
  dependence logic is coNEXPTIME^NP-complete; validity of modal
  dependence logic is NEXPTIME-complete; modal logic with *intuitionistic
  disjunction* (no intuitionistic implication) has PSPACE-complete
  entailment, validity and satisfiability.
* **[abstract]** G. Grilletti, I. Ciardelli, "Complexity of the model
  checking problem for inquisitive propositional and modal logic", arXiv
  2403.14260 (2024): model checking (support of a formula at a given
  team) for InqB and InqM is PSPACE-complete.
* **Not found**: a published complexity class for *validity* of InqB
  (with intuitionistic implication).  A search snippet attributes to
  Ciardelli, "Questions as information types", Synthese 195 (2018), the
  statement that the complexity of InqB entailment is open [snippet only;
  the page redirected to a login].
* **What follows from the above (mine).**  (i) InqB validity is
  coNP-hard (its flat fragment is classical logic).  (ii) It is in
  AEXPTIME(poly): `φ` is valid iff the team of all `2ⁿ` valuations
  supports `φ` (support is downward closed); and InqB's connectives are
  exactly the intuitionistic `⩔` and `⊸` of HKVV's Proposition 4, with
  flat atoms and `⊥ = p ∧ ¬p` (supported only by the empty team), so
  InqB validity reduces in polynomial size to PL[∼] validity, which is in
  AEXPTIME(poly) (their Theorem 8).  (iii) Equivalently, the direct
  alternating algorithm guesses a subteam at each implication, with
  alternations bounded by the implication depth.  The gap between coNP and
  AEXPTIME(poly) is, as far as this search found, OPEN.

### (b) Inquisitive extensions of intermediate logics

* The general theory is Punčochář 2016 (above, not read) and Ferguson
  and Punčochář 2023 (read, §0): one inquisitive logic per flat fragment
  of an intermediate logic; InqIL weakest, InqB strongest.
* **[memory]** I. Ciardelli, R. Iemhoff, F. Yang, "Questions and
  dependency in intuitionistic logic", NDJFL 61(1), 2020: InqIL with a
  support semantics on intuitionistic Kripke models (a *state* is a set
  of worlds; `s ⊨ φ → ψ` iff every `t ⊆ R[s]` that supports `φ`
  supports `ψ`; flat formulas are supported iff true at every world of
  the state).
* **[memory]** D. Quadrellaro, "On intermediate inquisitive and
  dependence logics: an algebraic study", APAL 173 (2022), and N.
  Bezhanishvili, G. Grilletti, D. Quadrellaro, "An algebraic approach to
  inquisitive and DNA-logics", RSL 2022: lattices of such logics,
  algebraic completeness.
* **Not found**: any complexity result for an inquisitive extension of
  an intermediate logic, Gödel–Dummett included; nor a paper that treats
  the inquisitive extension of LC by itself.  Ferguson and Punčochář
  (§5, read) relate inquisitive logics to the extensions of LC only
  through the standard closure `C(Λ) = LC ⊕ Λ^df`, the Gödel logics `Gₙ`.

### (c) InqB reduces to St⁰ by `p ↦ ¬¬p`

**Claim.**  For `◯`-free `φ`, with `σ` the substitution `p ↦ ¬¬p`:

    φ ∈ InqB   ⟺   UnboundedValid (σ φ).

This is linear in size.  The argument, in three steps (mine; each step
rests on a textbook fact):

1. `nf` commutes with `σ` up to the shape of `nf (¬¬p)`.  `nf` is defined
   by structural recursion with `nf (prop p) = [prop p]`, and
   `nf (¬¬p)` is a one-element list `[p']` with `p'` IPC-equivalent to
   `¬¬p` (`¬¬p` has no `∨`; `choices` on one-element lists returns one
   element).  So `nf (σ φ)` is `nf φ` with `p'` put for `p`, member by
   member.
2. For flat `α`: `α ∈ CPC ⟺ α[p'/p] ∈ LC`.  Two proofs.  (i) Gödel–Gentzen:
   for `∨`-free `α` the negative translation is `α[¬¬p/p]`, so
   `CPC ⊢ α ⟺ IPC ⊢ α[¬¬p/p]`; and `IPC ⊆ LC ⊆ CPC` with
   `α[¬¬p/p] ≡_CPC α`.  (ii) On a finite chain, `¬¬p` holds at a point
   iff `p` holds at the top, so `¬¬p` is constant on the chain, every flat
   formula in the `¬¬p` is constant too and takes its classical value
   under the valuation of the top; one-point chains give every classical
   valuation.  (The brief's argument; (i) needs no chains.)
3. Validity in InqB is "some resolution is a classical tautology"
   (Ciardelli and Roelofsen, "Inquisitive logic", J. Philos. Logic 40,
   2011 [memory]; the resolutions are `nf`), validity in St⁰ is "some
   member of `nf` is true in all finite chains" (`Run.refutableIff`).
   Steps 1 and 2 match the members one for one.

The same argument shows that InqB reduces by `σ` to *every* inquisitive
gsi-logic (InqIL included), since step 2 holds for any Λ^df between the
flat fragments of IPC and CPC.  Lower bound for St⁰: at least that of
InqB, and coNP-hard directly.  The reduction does not give more than the
(unknown) lower bound of InqB.

### (d) What the technique gives for St

* **The length of `nf`.**  The literal list is longer than doubly
  exponential.  `|nf (φ → ψ)| = |nf ψ| ^ |nf φ|`, so for
  `φ₁ = p ∨ q`, `φ_{k+1} = φ_k → (p ∨ q)` the lengths are 2, 4, 16,
  65536, 2^65536, …: a tower in the depth of left-nested implications,
  for formulas of linear size.  Up to LC-equivalence there are only doubly
  exponentially many flat formulas in `n` atoms (bound below), so the
  "doubly exponential" bound holds for the normal form with duplicates
  removed up to equivalence, measured in the number of atoms.  Any
  procedure that walks the list `nf φ` is non-elementary in the worst
  case; `Run.validB` does (`Run/Decide.lean` line 291:
  `(nf φ).any fun α => …`), so on an invalid formula of the family above
  it visits every member.
* **The technique that avoids the list (mine, from the team-semantic
  upper bounds).**  A flat formula in `n` atoms is LC-valid iff it is true
  at every point of every finite chain whose valuations strictly increase
  along the chain (two adjacent points with the same atoms can be merged:
  the map is a p-morphism).  Such chains have at most `n + 1` points, and
  there are at most `2^{O(n log n)}` of them.  Let `U_n` be their disjoint
  union, `N = |U_n| = 2^{O(n log n)}` points.  Then
  `φ ∈ St⁰ ⟺ the state U_n supports φ` in the support semantics of
  Ciardelli–Iemhoff–Yang above, because support of `φ` at a state is
  "some member of `nf φ` is true at every world of the state" (the
  normal-form theorem for that semantics [memory]).  Model checking support
  by an alternating machine that guesses a substate at each implication
  gives **St⁰ validity in AEXPTIME(poly)** (alternating time `2^{poly(n)}`
  with alternations bounded by the implication depth), hence in EXPSPACE.
  Lower bound: coNP, and at least InqB.  The exact class is OPEN.
* **With `◯`.**  The same argument needs a bound, in the number of
  atoms alone, on the size of a frame that refutes a flat formula of St
  (here a flat formula may contain `◯`).  I did not check whether the
  frames of `CircuitFrames.lean` admit such a contraction; until that is
  shown, the bound for full St is not established by this route.

## Q2. Cut-free calculi

### (a) Calculi for LC

| calculus | kind | cut | completeness | source and how used |
|---|---|---|---|---|
| Sonobe 1975 | multi-succedent LJ₀ plus rules `(LRₙ)`, `n ≥ 1` | "the original calculus has cut-elimination" (BGL) | not read | O. Sonobe, "A Gentzen-type formulation of some intermediate propositional logics", J. Tsuda College 7, 1975, 7–13: **[full]** the rules only, as given in BGL §5.1 (below) |
| Corsi 1989, 1992 | sequent calculus (quantified LC); semantic trees | cut-free | semantic, by trees that build countermodels | G. Corsi, "A cut-free calculus for Dummett's LC quantified", ZML 35, 1989; "Semantic trees for Dummett's logic LC", Studia Logica 51, 1992: **[memory]** |
| Avron 1991, 1996 | hypersequents: HLJ plus the communication rule `(com)` | syntactic cut elimination | via the Hilbert system | A. Avron, "Hypersequents, logical consequence and intermediate logics for concurrency", Ann. Math. Artif. Intell. 4, 1991: **[memory]**; the rule `(com)` and "cut-eliminability is preserved" **[full]** as stated in BGL §5.1, citing Avron's 1996 survey |
| Avellone, Ferrari, Miglioli 1999 | duplication-free tableaux and the sequent calculi they induce, for the interpolable intermediate logics | cut-free | semantic (countermodels) | Logic J. IGPL 7(4), 1999: **[memory]**, and the citation in Fiorino 2012 **[full]** |
| Dyckhoff 1999, G4-LC | multi-succedent, contraction-free, terminating | cut-free | semantic (from AFM) | R. Dyckhoff, "A deterministic terminating sequent calculus for Gödel–Dummett logic", Logic J. IGPL 7(3), 319–326, 1999: **[abstract]**, "a slight variant of a calculus given by Avellone et al.", all rules invertible, so proof search needs no backtracking |
| Larchey-Wendling 2002–2007 | proof search combined with countermodel construction; a graph (cycle) test; matrix computation | decision procedure | countermodels of bounded height | D. Larchey-Wendling (the brief's "Larchey-Goutorbe" is presumably this author), CADE 2002; ENTCS 125(3), 2005; "Graph-based decision for Gödel–Dummett logics", J. Automated Reasoning 38, 2007; "Bounding resource consumption with Gödel–Dummett logics", LPAR 2005, LNAI 3835: **[abstract]** for the last two, **[memory]** for the others |
| Metcalfe, Olivetti, Gabbay | goal-directed hypersequent and labelled calculi, implicational fragment | | | "Goal-directed calculi for Gödel–Dummett logics", CSL 2003; *Proof Theory for Fuzzy Logics*, Springer 2009: **[memory]**; the restriction to the implicational fragment **[full]** as stated in Fiorino 2012 |
| Fiorino 2012 | two terminating tableau calculi with the subformula property; signs for "now" and "at the next world" | | semantic; countermodels of height at most `n+1` for `n` atoms | G. Fiorino, "Terminating calculi for propositional Dummett logic with subformula property", arXiv 1206.4458: **[full]**, introduction and §2 |
| Dyckhoff and Negri 2012 | labelled G3I with a rule for the frame condition "connected" | cut and contraction admissible | countermodels from failed search | "Proof analysis in intermediate logics", Arch. Math. Logic 51, 2012: **[memory]** |
| Lyon 2023/24 | nested sequents with a "linearity" structural rule | cut-free complete (syntactic cut elimination only for the intuitionistic systems, per the abstract) | | T. S. Lyon, arXiv 2306.07550: **[abstract]** |

**BGL.**  **[full, §5.1]** N. Bezhanishvili, S. Ghilardi, F. M.
Lauridsen, "One-step Heyting algebras and hypersequent calculi with the
bounded proof property" (preprint ILLC PP-2015-21; the journal version
J. Logic Comput. 2017 **[memory]**), copy saved as
`bezhanishvili-ghilardi-lauridsen-onestep-heyting.pdf`.  The bounded proof
property (BPP): a sequent of implication degree `≤ n` that is derivable
at all is derivable using only formulas of degree `≤ n`.  Their findings
for LC:

* LJ₀ plus the axiom-rule `(rLC)  ⇒ p → q, q → p` does **not** have the
  BPP (a one-step frame with no one-step extension).
* HLJ plus `(com)` has the BPP and the finite model property (`com` is
  structural, degree 0).
* Sonobe's LJ₀ plus
  
      p₀, p₁ ⇒ q₁, p₂→q₂, …, pₙ→qₙ    …    p₀, pₙ ⇒ qₙ, p₁→q₁, …, pₙ₋₁→qₙ₋₁
      ────────────────────────────────────────────────────────────────── (LRₙ)
                          p₀ ⇒ p₁→q₁, …, pₙ→qₙ
  
  (one premise per implication of the succedent; `LR₁` is the usual
  `→R`) has the BPP and the finite model property.

**Which is simplest to mechanise.**  For this project, none of them as it
stands; see the last section.  Of the published ones, Sonobe's calculus has
the fewest new rules (one family, `LRₙ`) but is multi-succedent, and a
multi-succedent right rule does not sit with PLL's single-succedent `◯`
rules (`◯R`, and `◯L` whose conclusion must be `◯`).  Avron's GLC has the
cleanest syntactic cut elimination but needs hypersequents (a list of
sequents) as the data structure, and `◯` rules for hypersequents would be
new work.  Dyckhoff's G4-LC is the one to take if termination of search
is wanted from the calculus; it is multi-succedent too.  The labelled
calculus of Dyckhoff and Negri needs labels and a relation, i.e. the
semantics inside the syntax.

### (b) Is LC axiomatised over IPC by the instances on subformulas?

**Not found stated in a source in this session.**  BGL's result above is
about the implication *degree*, not about subformulas, and is consistent
with the following, which I prove here (it is short; it should be
machine-checked before it is cited):

**Lemma.**  Let `P(φ)` be the set of atoms and implication subformulas of
`φ`.  Then

    LC ⊢ φ   ⟺   IPC ⊢ ⋀ { (A → B) ∨ (B → A) | A, B ∈ P(φ) } → φ.

*Proof of ⟹ (the other way is trivial).*  Suppose the right side fails.
Take a finite Kripke model `M` generated by a root `r` with `r` forcing
every instance and not `φ`.  Write `U_X` for the set of worlds forcing
`X`.  At `r`, for `A, B ∈ P(φ)`, `r ⊩ A → B` or `r ⊩ B → A`, so
`U_A ⊆ U_B` or `U_B ⊆ U_A`.  By induction every subformula `X` of `φ` has
`U_X` in the chain `L = {U_A | A ∈ P(φ)} ∪ {∅, W}` (for `∧`, `∨` the
value is the smaller or the larger of two members; for `⊥` it is `∅`).
`L` is a finite chain, hence a Heyting algebra with Gödel implication
(`a ⇒ b = W` if `a ⊆ b`, else `b`).  For `A → B ∈ Sub φ`: if `U_A ⊆ U_B`
then `U_{A→B} = W`; otherwise `U_B ⊊ U_A`, and `c = U_{A→B}` lies in `L`
with `c ∩ U_A ⊆ U_B ⊆ c`; `U_A ⊆ c` would give `U_A ⊆ U_B`, so
`c ⊆ U_A`, so `c = c ∩ U_A ⊆ U_B`, so `c = U_B`.  Hence `X ↦ U_X` is the
Gödel evaluation in `L` of the valuation `p ↦ U_p`, and `U_φ ≠ W`.  A
finite chain algebra is the algebra of up-sets of a finite chain, so `φ`
fails in a finite chain and `φ ∉ LC`.  ∎

**The rule form, for the flat stage of the design.**  The same argument,
started from a countermodel of `Γ ∪ o ⇒ C`, gives: a flat sequent
`Γ ⇒ C` is true in all finite chains iff for every orientation `o` (a
choice of `A → B` or `B → A` for each pair from `P(Γ, C)`),
`Γ ∪ o ⊢_IPC C`.  Hence **Lin restricted to pairs from `P(Γ, C)` (atoms
and implication subformulas of the flat sequent) is complete**: apply Lin
once per pair at the root of the flat stage, then cut-free IPC on each
leaf.  The closure this needs is `Sub(Γ, C) ∪ {A → B | A, B ∈ P(Γ, C)}`;
comparisons of `A` with `A → B` are needed only when both are in
`P(Γ, C)`.  The bound is crude (`2^{|P|²}` leaves); a search can instead
guess a total preorder of `P`.

### (c) Inquisitive logic, Kreisel–Putnam, Medvedev

* **[full]** A. Fjellstad, "A proof-theoretic interpolation theorem for
  inquisitive propositional logic", Bulletin of the Section of Logic
  55(1), 49–71, 2026 (open access; saved as
  `fjellstad-bsl-2026-inquisitive-g3ip.pdf`).  **The closest published
  model for the design.**  `g3InqB` is single-succedent `g3ip`
  (Troelstra–Schwichtenberg) plus two rules:
  
        ¬p, Γ ⇒ ⊥                 H → A, Γ ⇒ C    H → B, Γ ⇒ C
        ─────────  Raa-at         ──────────────────────────────  HSplitL
          Γ ⇒ p                       H → A ∨ B, Γ ⇒ C
  
  with `H` any **Harrop** formula (`∨` only inside antecedents of
  implications).  Weakening and contraction height-preserving admissible;
  cut admissible by a syntactic proof (Theorem 4.2), the hard case being
  `→R` against `HSplitL`, solved by tracing `A ∨ B` up the left derivation
  (Lemma 4.1: `∧L`, `→L` permute up).  The subformula property fails
  (`H → A` is not a subformula of `H → A ∨ B`); a subatom property holds.
  Interpolation by Maehara's lemma.  Decidability is sketched (§6), no
  complexity class; extraction of countermodels from failed search is
  left open.  The author reports two cut-free derivations that a flat-only
  Split cannot give, e.g.
  
      ((p ∨ q) → r) → (A ∨ B)  ⇒  (((p ∨ q) → r) → A) ∨ (((p ∨ q) → r) → B)
  
  (stated for the right rule KP-R; see the last section for what it does to
  the operator's design).  Without `Raa-at`, `g3ip + HSplitL` is a calculus
  for InqIL, since IPC ⊕ Split = IPC ⊕ H-Split (Ferguson and Punčochář,
  §0).
* **[abstract]** J. Chen, M. Ma, "Labelled sequent calculus for
  inquisitive logic", LORI 2017 (LNCS 10455): contraction- and cut-free
  labelled calculus GInqL; completeness through the Hilbert system.
* **[abstract]** V. Müller, "On the proof theory of inquisitive logic", MSc
  thesis, ILLC MoL-2023-26: G3-style labelled calculus with the support
  semantics internalised; cut admissible; an intuitionistic variant.
* **[abstract]** S. Frittella, G. Greco, A. Palmigiano, F. Yang, "A
  multi-type calculus for inquisitive logic", WoLLIC 2016 (LNCS 9803),
  arXiv 1604.00936: display-style, multi-type.
* **[abstract]** T. Litak, K. Sano, "Bounded inquisitive logics: sequent
  calculi and schematic validity", arXiv 2507.13946 (2025): cut-free
  labelled calculi for `n`-bounded predicate inquisitive logics.
  **[full, two-page abstract, first page]** M. O. Elliger, T. Litak, "Can
  states be decidable in inquisitive mechanizations?", Rocq Workshop 2025:
  a Rocq formalisation of the Litak–Sano labelled calculus (Autosubst),
  about representing states as `World → bool` or `World → Prop`.  The only
  mechanisation of an inquisitive calculus found.
* Kreisel–Putnam and Medvedev: no cut-free calculus found in this session.
  ML is not finitely axiomatisable (Maksimova, Skvortsov, Shehtman 1979,
  cited in Mendler 2000 **[full, reference list]**) and is now claimed
  undecidable (Q5), so no analytic calculus can be expected for ML itself.
  For KP, **[memory]**: no standard analytic sequent calculus is known to
  me.  Ferrari, Fiorentini and Fiorino were not reached.

### (d) PLL with axioms, and turning axioms into rules

* **[memory]** Fairtlough and Mendler 1997 give a cut-free sequent
  calculus for PLL (single-succedent; `◯R`: `Γ ⇒ A / Γ ⇒ ◯A`;
  `◯L`: `Γ, A ⇒ ◯B / Γ, ◯A ⇒ ◯B`).  **[full, §7.1]** the same paper notes
  that adding `¬◯false` to Circuit-PLL collapses it to classical logic;
  it gives no calculus for an extension.
* **[abstract, via a search snippet]** arXiv 2209.08976 (attributed to
  Iemhoff in this repository's notes): a terminating cut-free calculus
  G4iLL for PLL, used for uniform interpolation.  The repository's memory
  records it as **incomplete** (it misses `◯((◯p→r)→◯p), ◯p→r ⇒ r`).
  **[abstract]** J. Howe, "A permutation-free calculus for lax logic"
  (tech. report, 1998) and "Proof search in lax logic", MSCS 11, 2001
  **[memory]**.
* **No paper found** that extends a cut-free PLL calculus by axioms such
  as `¬◯⊥`.
* Turning axioms into rules, **[memory]**: Negri and von Plato, "Cut
  elimination in the presence of axioms", BSL 4, 1998 (regular rules from
  atomic axioms; geometric rules from frame conditions, the labelled
  method); A. Ciabattoni, N. Galatos, K. Terui, "From axioms to analytic
  rules in nonclassical logics", LICS 2008 (axioms of class N₂ become
  analytic structural sequent rules, P₃ become hypersequent rules;
  prelinearity becomes `com`).  BGL **[full]** state that every P₃ axiom
  over IPC axiomatises a *stable* intermediate logic, and that the
  calculi from CGT have cut elimination and the subformula property.
  Neither method applies as is to axioms with side conditions ("flat"),
  since those are not closed under substitution; Fjellstad's HSplitL is
  the one published example of such an axiom made into an analytic rule.

## Q3. Circuit-PLL (F&M 1997 §7.1)

**[full]** F&M 1997, lines 1127–1310 of the preprint text.  The models
`M(I)` of a timing diagram `I`: worlds the Leibniz intervals `[s, t)`;
`Rᵢ` the subinterval relation; `Rₘ` the final-subinterval relation;
`V(A)` the intervals on which `I(A)` is constantly 1; the fallible worlds
the empty intervals.  Valid in Circuit-PLL but not complete: confluence
`◯(M ∨ N) ⊃ ◯M ∨ ◯N`; `¬◯false ⊃ (M ∨ ¬M)` (as printed, the symbols
partly lost in extraction); Gabbay–de Jongh `D₁`; Scott's axiom (they
cite Kreisel–Putnam 1957); `¬¬A ⊃ A` for atoms only (so the logic is not
closed under substitution).  The `◯`-free fragment equals "regular L*",
`L* + {¬¬A ⊃ A | A atomic}`: both are generated by the Kripke frames of
non-empty finite sequences of bit vectors, ordered by "is a factor of"
(contiguous subword), with an atom true at a word iff true at every letter.
Proposition 7.3: decidable, since every `⟦M⟧` is a regular language.

### (a) Maksimova 1986

**Not obtained** (Springer; `fetch_paper.py` found no open copy).
**[abstract, Springer page via a search snippet]** L. L. Maksimova, "On
maximal intermediate logics with the disjunction property", Studia Logica
45(1), 69–75, 1986: an algebraic equivalent of the disjunction property;
Maksimova's logic ND has exactly one maximal extension with the
disjunction property, namely ML; the logic of finite binary trees is not
maximal among logics with the disjunction property.  **[review]** The
zbMATH review (via the MaRDI portal) adds the open problem "does there
exist a finitely axiomatizable logic which is maximal among the
intermediate logics with DP?"; it does not name L*.

What L* is, its frames and its finite axiomatisability: **not
established here**.  What F&M's text implies (inference, not a source):
L* is the logic of the frames of non-empty finite words under the factor
order (equivalently, the non-empty intervals of a finite chain under
reverse inclusion; frames of branching two, hence `D₁`), with no
condition on the valuation; "regular L*" adds `¬¬A → A` for atoms, which
forces an atom's truth at a word to be its truth at every letter, exactly
as InqB is the "regular" (negative) variant of ML on the frames of
non-empty subsets.  If L* is maximal with the disjunction property, its
finite axiomatisability was open in 1986 by the review above.

### (b) Later work

* **Found nothing** on Circuit-PLL itself, nor on the intermediate logic
  of factor frames of words, in one search each.
* **The inquisitive reading (mine).**  F&M's `⟦M ⊃ N⟧ = {w | ∀u ⊑ w:
  u ∈ ⟦M⟧ ⇒ u ∈ ⟦N⟧}` is the support clause of inquisitive semantics with
  the states restricted to **intervals** (factors) of one sequence of
  valuations; `∨` is the inquisitive one; atoms are flat.  So `◯`-free
  Circuit-PLL is "team semantics where teams are intervals".  Split fails
  because a union of two interval states need not be an interval (this is
  the decisions file's three-step witness: the `¬p`-states are `[1]` and
  `[3]`, and `{1, 3}` is not a state).
* **The nearest literature (classical modal, not intermediate).**
  **[abstract]** L. Bozzelli, A. Molinari, A. Montanari, A. Peron, P. Sala,
  "Satisfiability and model checking for the logic of sub-intervals under
  the homogeneity assumption", LMCS 18(1:24), 2022 (arXiv 2006.04652):
  the Halpern–Shoham logic D (one modality for the sub-interval relation;
  the abstract does not say strict or not), under homogeneity (a letter
  holds on an interval iff at all its points): finite satisfiability over
  finite linear orders and model checking over finite Kripke structures
  are PSPACE-complete.  Through the Gödel–McKinsey–Tarski translation, the
  `◯`-free fragment of Circuit-PLL should embed in the reflexive
  sub-interval logic under homogeneity; whether the PSPACE bound transfers
  depends on the strict/non-strict question and was not checked.

## Q4. A calculus whose proofs compute bounds

* **[full, §5]** Mendler 2000 (IGPL preprint, lines 1674–1699): he
  envisages an algorithm that, given calibrated timing models
  `c₁ : φ₁, …, cₙ : φₙ` and a specification `ψ`, computes a worst-case
  stabilisation bound `c` with `c₁ : φ₁, …, cₙ : φₙ ⊢ c : ψ`; "it might
  be obtained from an intensionally sound and complete proof system for
  PST, or at least the fragment of elementary propositions.  We conjecture
  that such a proof system exists" (one sentence quoted).  He also leaves
  open the complexity of PST and a complete axiomatisation.
* **[abstract]** Fairtlough and Mendler, "Intensional completeness in an
  extension of Gödel/Dummett logic", Studia Logica 73, 51–80, 2003 (copy on
  disk, not re-read here): lax modality over LC with an effort measure on
  Kripke models; for finite linear intensional models the intensional
  theory characterises the model, and effort is recovered from proofs.
* **Not found**: later work that gives the calculus Mendler conjectures,
  for PST or its elementary fragment.  The closest later lines, by
  topic: Larchey-Wendling, "Bounding resource consumption with
  Gödel–Dummett logics" (LPAR 2005) **[abstract]**: resource bounds in
  process calculi via the logics LCₙ, linearly equivalent to countermodel
  search in LCₙ; Mendler's own later work on constructive circuits
  (Mendler, Shiple, Berry 2012, listed as not obtained in the decisions
  file) **[memory]**.  One search only; this item is thin.

## Q5. Medvedev's logic

* **[abstract, arXiv page]** P. Pawlowski, "Medvedev Logic is Not
  Decidable. It is π01-complete. Who Would Have Guessed?", arXiv
  2609.11576 (v1, 10 September 2026; cs.LO, cross-list math.LO).  Claims:
  ML is Π⁰₁-complete under computable many-one reductions, hence not
  recursively enumerable, undecidable, and without a recursively
  enumerable sound and complete calculus.  Method: a reduction from the
  periodic domino (tiling) problem through "Wang–Medvedev pairs" (a finite
  poset of roles with demands); realisable iff the Wang system tiles a
  finite torus; an intuitionistic formula fails on some finite Medvedev
  frame iff the pair is realisable.  The abstract says the work began as
  an attempt to prove decidability, with generative AI systems.
* **[abstract, arXiv page]** R. N. Almeida, S. B. Knudstorp, "Medvedev
  logic is undecidable", arXiv 2609.13359 (v1, 11 September 2026; math.LO,
  cross-list cs.LO; 32 pages).  Claims: ML is undecidable, by reducing the
  periodic tiling problem to non-theoremhood; Skvortsov's logic of infinite
  problems is undecidable too (from the ordinary tiling problem); the two
  logics are distinct, separated by any aperiodic tiling; consequences
  suggested for schematic fragments of propositional dependence logic and
  for internal logics of toposes.  The abstract states that the core idea
  and technical work were obtained with "ChatGPT Sol 5.6" and "formally
  verified in Lean by Claude Opus 5" (the comments field: main result
  obtained via an LLM, methodology section).
* **[secondary, search result]** MathWorld's entries on Medvedev and
  Skvortsov logic (as summarised by the search tool) say that as of 18
  September 2026 no independent specialist verification or peer review had
  been reported.
* **Status for this project**: decidability of ML is *claimed refuted*
  by two independent preprints of September 2026, neither peer reviewed;
  their proofs are not assessed here (as the brief says).  Before this
  campaign states anything, the Lean development of the second paper is
  the thing to look at (it is a machine check, if it covers the
  reduction), and the paper should say "claimed".  Since the schematic
  fragment of St⁰ is ML (Theorem 7.7 of the paper; also §0 above), the
  decidability of *schematic* validity of St would be refuted with it,
  while validity itself stays decidable (`Run.fastDecision`).

## Not obtained

Maksimova 1986 (Springer, no open copy); the ACM TOCL page of Hannula et
al. (403; the arXiv v2 read instead); Ciardelli, "Questions as information
types" (login redirect); Punčochář 2016 (not tried, cited through Ferguson
and Punčochář); Dyckhoff 1999, Avron 1991, Sonobe 1975, Corsi, AFM 1999
(not tried: paywalled or old; described from abstracts, citations and
memory as marked).

## What this changes for the designs

1. **St⁰ has a name and a theory.**  It is the inquisitive extension of
   LC in the sense of Punčochář (2016) and Ferguson–Punčochář (WoLLIC 2023,
   read): the unique logic with Split and the disjunction property whose
   flat fragment is that of LC; St⁰ = InqIL ⊕ LC^df, with InqIL ⊆ St⁰ ⊆
   InqB.  Its schematic fragment is ML by a published sandwich (InqIL and
   InqB both have ML; Miglioli et al. 1989, Grilletti 2022, as cited),
   which agrees with Theorem 7.7 of the paper and should be cited beside
   it.
2. **Base calculus for the `◯`-free fragment: Fjellstad's `g3InqB`
   without `Raa-at`, plus Lin.**  That is single-succedent `g3ip` (the
   core of the operator's design), the rule `HSplitL` for **Harrop**
   antecedents `H` (not only flat ones), and *Lin* for LC.  Reasons: it is
   the one published sequent calculus of this shape for a logic of the
   family, with a syntactic cut-admissibility proof (for `g3ip + Raa-at +
   HSplitL`; that dropping `Raa-at` leaves it intact is to be checked, it
   looks routine); it stays single-succedent, so PLL's `◯R`/`◯L` fit
   beside it later; the published LC calculi (Sonobe, Dyckhoff's G4-LC)
   are multi-succedent and GLC needs hypersequents.  Take from the LC
   literature only the semantic fact in (3), not a calculus.
3. ***Lin* restricted to subformulas is complete** for the flat stage, by
   the Lemma of Q2(b) (proved above, not found in a source; machine-check
   it first, it is the shortest of the proofs): a flat sequent `Γ ⇒ C` is
   LC-valid iff `Γ ∪ o ⊢_IPC C` for every orientation `o` of the pairs
   from **`P(Γ, C)` = atoms and implication subformulas of the sequent**.
   So *Lin* with `α, β ∈ P` of the current flat sequent, then cut-free
   IPC, is complete; `cl` = subformulas plus `{A → B | A, B ∈ P}`.
   Comparisons of `A` with `A → B` are covered when both lie in `P`.  The
   wider `lin` of Mendler (`α, β` any `◯`-free) is not needed.  BGL show
   that the axiom-as-rule `⇒ p→q, q→p` breaks the bounded proof property
   (implication degree), which is consistent with this: each instance
   raises the degree by one.
4. **A designed witness against the operator's rule list (for the
   refutation stage, rule 9).**  The sequent
   
       ((p ∨ q) → r) → (s ∨ t)  ⇒  (((p ∨ q) → r) → s) ∨ (((p ∨ q) → r) → t)
   
   is valid in St⁰ (an instance of H-Split, a theorem of InqIL ⊆ St⁰), and
   I see no derivation in the operator's rules: *Split* needs a flat
   antecedent, `L∨→` acts only on a top-level `(A ∨ A') → B`, *Lin* does
   not touch `∨`, and `→L` on the formula only puts `s ∨ t` in the
   context, from which neither disjunct of the goal follows.  Either take
   `HSplitL`
   (Harrop `H`), or add a rule that rewrites the antecedent of a left
   implication, `((A ∨ A') → B) → D ∈ Γ` with premise
   `(((A → B) ∧ (A' → B)) → D) :: Γ ⇒ C`.  Other places of `∨` inside a
   left formula need the same check (e.g. `(p → s ∨ t) → (q ∨ r)` on the
   left, whose antecedent is not Harrop).  With `HSplitL`, the InqIL part
   (no *Lin*) is complete by Fjellstad's route (cut admissible, so the
   Hilbert axioms and modus ponens are available), and no list of
   `∨`-moving rules is needed for it; how restricted *Lin* interacts with
   that is what C2 must still prove.
5. **Complexity.**  The brief's attribution of an InqB validity result to
   Hannula et al. (TOCL 2018) is not borne out: that paper treats
   independence, inclusion and team logic.  No complexity class for InqB
   validity was found.  What can be said, with arguments given above:
   InqB reduces to St⁰ by `p ↦ ¬¬p` in linear size (Gödel–Gentzen suffices;
   chains are not needed); St⁰ validity is coNP-hard and in AEXPTIME(poly)
   ⊆ EXPSPACE, by model checking support at a universal model of
   `2^{O(n log n)}` chain points.  The literal `nf` list is non-elementary
   (a tower in the left-nesting depth of implications), so any procedure
   that enumerates it is non-elementary; the register should say the class
   is OPEN, with these two bounds on paper.  For full St the upper bound
   needs a contraction lemma for its frames, not checked.
6. **Medvedev.**  Decidability of ML is claimed refuted by two
   independent preprints (September 2026), one with a Lean check by the
   authors' account.  The paper's "open since the 1960s" for schematic
   validity should become "claimed undecidable (two preprints, 2026, not
   peer reviewed)"; the decision not to attempt it stands.
7. **Circuit-PLL.**  Its `◯`-free fragment is inquisitive semantics with
   interval states; Maksimova's L* was not obtained, so its frames and
   axiomatisability remain unconfirmed.  The nearest decidability and
   complexity results are for the Halpern–Shoham sub-interval logic D
   under homogeneity (PSPACE-complete), a classical modal logic; a
   translation would have to be checked before using it.
