import Verso
import VersoManual
import CLPPaper.Src
import CLPPaper.Cite
import PSTPaper.Math
import PSTPaper.Blocks

open Verso.Genre
open Verso.Genre.Manual
open CLPPaper CLPPaper.Cite PaperKit.Math PaperKit.Blocks
open PLLND PLLND.Circuits PLLND.PST

set_option paperkit.notation "pst"
set_option paperkit.pins true

#doc (Manual) "Introduction" =>

The object of this paper is the logic that results when the formulas of
Propositional Lax Logic (PLL) {pcite}`FairtloughMendler1997` are read as
statements about the signals of a digital circuit, and a formula counts as
valid if one stabilisation bound serves it in every execution of every
circuit.  We show that this logic is axiomatised over PLL by six schemas:

{schemas (skip := "wait")}`PLLND.PST.InstOf`

Here $`\varphi` and $`\psi` are arbitrary formulas and the other letters
are restricted as shown, a formula being _flat_ if neither $`\lor` nor
$`\bigcirc` occurs in it.  We call the calculus St.  As a logic it is
unusual in one respect: four of the schemas restrict the formulas that may
be put for their letters.  The set of valid formulas is not closed under
substitution, so that restrictions of some kind cannot be avoided; and its
largest subset that is closed under substitution has no finite
axiomatisation by schemas (Section 8).  In other respects St is well
behaved.  It is sound and complete for the reading just described, it is
decidable, it has the finite model property with respect to the constraint
models of PLL, and it has the disjunction property; it has a sequent
calculus in which cut is admissible (Section 6); and each schema states a
property of executions that can be read off from it (Section 3).

# Lax logic and circuits

PLL is intuitionistic propositional logic with one modality $`\bigcirc`,
for which $`\varphi \twoheadrightarrow \bigcirc\varphi`,
$`\bigcirc\bigcirc\varphi \twoheadrightarrow \bigcirc\varphi` and
$`(\varphi \twoheadrightarrow \psi) \twoheadrightarrow \bigcirc\varphi \twoheadrightarrow \bigcirc\psi`
are postulated.  {cite}`FairtloughMendler1997` introduce it to express
correctness up to constraints, a notion from the verification of hardware:
$`\bigcirc\varphi` says that $`\varphi` holds under some constraint, which
the formula does not name.  The modality was not new.  It is the modality
of {cite}`Curry1952`, a nucleus on a Heyting algebra {pcite}`Macnab1981`,
the geometric modality of {cite}`Goldblatt1981` and the strong monad of
{cite}`Moggi1991`; the introduction of the paper on PLL gives the history.
What that paper adds is a semantics by _constraint models_: Kripke models
with two accessibility relations, one for implication and one for the
modality, and with fallible worlds.  PLL is sound and complete for them and
has the finite model property.

The paper ends with two classes of constraint models built from circuits,
in which a constraint is a constraint on time (its §7).  In the second, a
circuit is a set of waveforms that is closed under shifts in time, the
propositional constants say that a signal is stable at a value, and
$`\bigcirc\varphi` holds when $`\varphi` holds after a bounded delay.
Three of the things said there about this class of models are taken up
here.  The formulas $`\lnot\bigcirc\bot` and
$`\bigcirc(\varphi \lor \psi) \twoheadrightarrow \bigcirc\varphi \lor \bigcirc\psi`
hold in it.  Forcing can be read as the existence of a _stabilisation
bound_: a formula holds in a circuit when one bound serves it in all
waveforms of the circuit, where the bounds of a formula are built from
delays, pairs and functions by recursion on the formula.  And the circuits
in which no signal changes have as their theory the logic of singleton
problems of {cite}`Medvedev1966`.  The logic of the whole class was not
determined.

# Stabilisation theory

{cite}`Mendler2000` takes the reading by bounds as a definition and the
set of all waveforms as the circuit.  The resulting set of formulas is his
_Propositional Stabilisation Theory_, PST.  A typical formula is
$`p \twoheadrightarrow \bigcirc q`, a bounded response: there is a delay
$`d` such that, in every waveform, whenever $`p` has become stable, $`q` is
stable $`d` later.  The order of the quantifiers matters.  The delay is
chosen before the waveform, and this is what separates the modality from
double negation: for a constant $`q`, $`\bigcirc q` says that $`q` is
stable from one time on in all waveforms at once, and $`\lnot\lnot q` that
every waveform reaches a time from which $`q` is stable.  In general

$$`\varphi \;\twoheadrightarrow\; \bigcirc\varphi \;\twoheadrightarrow\; \lnot\lnot\varphi`

holds, and neither implication can be reversed.

Mendler uses PST to specify the timing analyses of combinational circuits
and to compare their exactness; the companion paper {pcite}`Mendler2000a`
develops the analysis itself.  Of PST as a logic he shows, among other
things, that it extends PLL properly and has the disjunction property, that
the modality collapses when the law of double negation is added, and that
the formulas of the $`\bigcirc`-free fragment all of whose substitution
instances belong to PST are the theorems of Medvedev's logic of finite
problems.  That logic has no finite axiomatisation
{pcite}`MaksimovaSkvortsovShehtman1979`, and he remarks that this does not
exclude an axiomatisation of the fragment by schemes that are not closed
under substitution.  He conjectures one, by a variant of the schema of
{cite}`KreiselPutnam1957` and a restricted form of the linearity axiom of
{cite}`Dummett1959`.  A complete axiomatisation of PST, and the complexity
of its decision problem, are named as open at the end of his paper.

# Results

We keep the reading of the propositional constants as a parameter: a
_reading_ says of each constant which signal it speaks of and which value
it gives it.  A formula is _valid_ if it has a bound that serves it in
every execution under every reading.  PST is the theory of one reading, in
which each constant is one of the statements $`a = 1`, $`a = 0`.

* _Semantics_ (Section 2).  Forcing in the circuit models of
  {cite}`FairtloughMendler1997` is the existence of one bound for all
  executions (Theorem 2.7).  This is the fact announced in that paper; with
  it the valid formulas are the formulas forced in all circuit models.
* _Completeness_ (Sections 3 to 5).  The theorems of St are the valid
  formulas (Theorems 4.7 and 5.13).  The completeness proof brings a
  formula into a normal form, a disjunction of $`\lor`-free formulas, shows
  by a canonical model argument that St is complete on $`\lor`-free
  formulas for a class of finite structures, the _frames_, and realises
  every frame by a circuit.  A frame is a finite chain of sets of atoms
  with two kinds of world, running and waiting: at a running world what is
  to come comes within a bounded time, at a waiting world nothing does.
* _Decidability and finite models_ (Section 5).  Validity is decidable:
  there are finitely many frames on the atoms of a formula, and truth in a
  frame is decidable (Theorem 5.15).  The valid formulas have the
  disjunction property, and $`\bigcirc\varphi` is valid only if $`\varphi`
  is (Corollary 5.16).  St has the finite model property: for each finite
  set of atoms there is one finite constraint model in which the formulas
  on those atoms that are forced at every world are exactly the valid ones
  (Theorem 5.17).  Each answer of a second decision carries a certificate that the
  kernel checks: a world of a frame for each member of the normal form when
  the formula is not valid (Theorems 5.18 and 5.19).
* _Complexity_ (Section 5).  An $`\lor`-free formula that is not valid is
  false in a frame with at most $`n + 1` states, $`n` the number of its
  atoms (Theorem 5.20), and a flat formula is a classical tautology if and
  only if St derives it with each atom $`p` replaced by $`\lnot\lnot p`
  (Theorem 5.21).  From these, by an argument on paper that is not
  mechanised, validity of $`\lor`-free formulas is coNP-complete.
* _A calculus without cut_ (Section 6).  Each schema becomes a rule whose
  formulas are drawn from a finite set computed from the end sequent.  The
  resulting sequent calculi, for the fragment without $`\bigcirc` and for
  St, are sound and complete, cut is admissible in them, and derivability
  is decidable (Theorems 6.3 and 6.5).
* _PST_ (Section 7).  The formulas valid under a reading are those
  derivable in St from hypotheses that the reading determines; for
  Mendler's reading these are the axioms $`\lnot(a = 1 \land a = 0)`
  (Theorem 7.2 and Corollary 7.3).  So PST is axiomatised, and it is
  decidable (Theorem 7.4).
* _The fragment without the modality_ (Section 8).  The $`\bigcirc`-free
  theorems of St are those of intuitionistic propositional logic with the
  $`\bigcirc`-free instances of _split_ and _linear_ (Theorem 8.2), and
  Mendler's conjecture holds (Theorem 8.5).  We prove his theorem on
  Medvedev's logic from the frames of Section 5 (Theorem 8.7), and show
  that, if a set of schemas axiomatises over PLL the formulas all of whose
  instances are valid, then the same schemas with the modality erased
  axiomatise Medvedev's logic (Theorem 8.8).  So no finite set of schemas
  does.
* _Independence_ (Section 9).  None of the six schemas is derivable from
  the other five (Theorem 9.2).
* _Special classes of circuits_ (Section 10).  For circuits in which no
  signal changes we prove the identification with the logic of singleton
  problems, in which the translation of the constants turns out to matter.
  In circuits with finitely many executions the modality is definable from
  the other connectives; over all circuits it is not.
* _Circuit-PLL_ (Section 11).  For the logic of the first class of circuit
  models of {cite}`FairtloughMendler1997`, without $`\bigcirc`, in the
  semantics by words to which those authors reduce it: intuitionistic logic
  is sound and the schemes they list are valid (Theorems 11.2 and 11.3),
  _split_ is not, validity is not closed under substitution (Proposition 11.4), the
  logic is incomparable with the fragment of St without $`\bigcirc`
  (Theorem 11.5), and it is decidable (Theorem 11.6).
* _Other calculi_ (Section 12).  St is compared with the calculus iLC-h of
  {cite}`FairtloughMendler2003`, whose proofs compute bounds.  A formula
  shown there to have no uniform bound, when a step may take infinitely
  long, is a theorem of St, by the schema _delay_.

# At a glance

{pinKey}

:::f0table (widths := "0.61 0.11 0.13 0.05")
* * Result
  * Status
  * Pin
  * §
* * Forcing in a circuit model is the existence of one bound for all its executions
  * PROVED
  * {pinsOf}`circuit_force_iff circuitValid_iff unboundedValid_iff`
  * 2
* * Propositions 7.4 and 7.5 of {cite}`FairtloughMendler1997`
  * PROVED
  * {pinsOf}`prop_7_4 prop_7_5`
  * 2
* * Validity is closed under substitution
  * REFUTED
  * {pinsOf}`not_substitution_closed not_somehow_substitution`
  * 2
* * The schema _wait_ of the mechanised proofs is derivable from _bounded_; six schemas are enough
  * PROVED
  * {pinsOf}`waitDerivable sixSchemas`
  * 3
* * Soundness: the theorems of St are valid
  * PROVED
  * {pinsOf}`cirD_sound`
  * 4
* * Completeness: the valid formulas are theorems of St
  * PROVED
  * {pinsOf}`cirD_of_frames stComplete`
  * 5
* * Validity is decidable
  * PROVED
  * {pinsOf}`unboundedValid_iff_frames`
  * 5
* * The disjunction property; $`\bigcirc\varphi` is valid only if $`\varphi` is
  * PROVED
  * {pinsOf}`Circuits.disjunction_property somehowAdmissible`
  * 5
* * The finite model property, with one model for each finite set of atoms
  * PROVED
  * {pinsOf}`canonicalModel finiteModelProperty`
  * 5
* * A formula that is not valid has a certificate that the kernel checks; one of the two sides always answers
  * PROVED
  * {pinsOf}`Run.refutesSound Run.refutableIff Run.fastDecision Run.oneSideAnswers`
  * 5
* * An $`\lor`-free formula with $`n` atoms that is not valid is false in a frame with at most $`n + 1` states; the bound is attained
  * PROVED
  * {pinsOf}`Complexity.Small.smallCountermodels Complexity.Small.countermodelSound Complexity.Cells.deep3_four Complexity.Cells.deep3_three`
  * 5
* * A flat formula is a classical tautology if and only if St derives it with every atom $`p` replaced by $`\lnot\lnot p`, a formula at most five times as large
  * PROVED
  * {pinsOf}`Complexity.Glivenko.negTranslation Complexity.Glivenko.negTranslation_orFree Complexity.Glivenko.negTranslationSize`
  * 5
* * The complexity of validity: coNP-complete for $`\lor`-free formulas, by an argument on paper from the two rows above that is not mechanised; unknown for formulas with $`\lor`
  * OPEN
  * –
  * 5
* * A sequent calculus for the $`\bigcirc`-free fragment, with a rule for each schema: sound, complete, cut admissible, analytic, decidable
  * PROVED
  * {pinsOf}`CutFree.c1 CutFree.c2 CutFree.c3 CutFree.c4 CutFreeO.DecideG.c5`
  * 6
* * A sequent calculus for St, with a rule for each schema: sound, complete, cut admissible, analytic, decidable
  * PROVED
  * {pinsOf}`CutFreeO.d1 CutFreeO.d2_of_oleaf CutFreeO.oleaf CutFreeO.d3_of_oleaf CutFreeO.d4 CutFreeO.Decide.d5`
  * 6
* * Cut on a flat formula is eliminable, for fixed comparison and bound sets
  * PROVED
  * {pinsOf}`CutFreeO.FlatCut.flat_cut`
  * 6
* * PST is St with the axioms $`\lnot(a = 1 \land a = 0)`
  * PROVED
  * {pinsOf}`pstComplete pstCompleteInjective`
  * 7
* * Validity under a reading reduces to validity; PST is decidable
  * PROVED
  * {pinsOf}`validForIff pstLocal`
  * 7
* * The $`\bigcirc`-free theorems of St are those of intuitionistic logic with the $`\bigcirc`-free instances of _split_ and _linear_
  * PROVED
  * {pinsOf}`conservative fragmentComplete`
  * 8
* * Mendler's conjecture: two schemes and exclusion axiomatise the $`\bigcirc`-free fragment of PST
  * PROVED
  * {pinsOf}`mendlerSchemes mendlerConjecture`
  * 8
* * Mendler's second scheme is valid with a modal conclusion
  * REFUTED
  * {pinsOf}`Examples.notValidLinModal`
  * 8
* * The $`\bigcirc`-free formulas all of whose instances are valid are the theorems of Medvedev's logic of finite problems
  * PROVED
  * {pinsOf}`schemValid_iff_finiteProblem instancesIffFiniteProblem mendlerStandard`
  * 8
* * If Medvedev's logic has no finite axiomatisation by schemas, the formulas all of whose instances are valid have none over PLL
  * PROVED
  * {pinsOf}`erase_axiomatises schemValid_not_finitely_axiomatised`
  * 8
* * It is decidable whether all instances of a formula are valid.  Two preprints of September 2026 {pcite}`Pawlowski2026 AlmeidaKnudstorp2026` claim that Medvedev's logic is undecidable, which by Theorem 8.7 would make this undecidable; neither has been peer reviewed
  * OPEN
  * –
  * 12
* * Each of the six schemas is independent of the other five
  * PROVED
  * {pinsOf}`independenceClassified`
  * 9
* * The lattices $`L_n` give the logic of singleton problems, and so do the constant circuits under a translation of the constants
  * PROVED
  * {pinsOf}`lattices_iff_singleton constantCircuits_iff_singleton constantCircuits_iff_singleton_pos`
  * 10
* * The modality is definable from the other connectives in circuits with finitely many executions
  * PROVED
  * {pinsOf}`somehow_eliminable`
  * 10
* * The modality is definable from the other connectives over all circuits
  * REFUTED
  * {pinsOf}`somehow_not_definable`
  * 10
* * In the semantics by words to which {cite}`FairtloughMendler1997` reduce the $`\bigcirc`-free fragment of Circuit-PLL (the reduction is theirs and is not mechanised): intuitionistic logic is sound, and the formulas of Gabbay and de Jongh, of Scott, and $`\lnot\lnot p \twoheadrightarrow p` for atoms are valid
  * PROVED
  * {pinsOf}`CircuitPLL.Results.ipcSound CircuitPLL.Results.laxIPLSound CircuitPLL.Results.gdjValid CircuitPLL.Results.scottValid CircuitPLL.Results.nnAtomValid`
  * 11
* * In that semantics the schema _split_ is valid
  * REFUTED
  * {pinsOf}`CircuitPLL.Results.splitFails CircuitPLL.Results.splitNotValid`
  * 11
* * In that semantics validity is closed under substitution
  * REFUTED
  * {pinsOf}`CircuitPLL.Results.nnOrFails CircuitPLL.Results.notSubstClosed`
  * 11
* * In that semantics the valid formulas and the $`\bigcirc`-free theorems of St are incomparable
  * PROVED
  * {pinsOf}`CircuitPLL.Results.incomparable`
  * 11
* * In that semantics validity is decidable, with a refuting word of length at most $`2^{2^k}`, $`k` the number of subformulas
  * PROVED
  * {pinsOf}`CircuitPLL.Decide.shortRefutation CircuitPLL.Decide.decides`
  * 11
* * Formula (4) of {cite}`FairtloughMendler2003` is a theorem of St, and is not derivable without _delay_
  * PROVED
  * {pinsOf}`Examples.fm4Derivable Examples.fm4NeedsDelay`
  * 12
* * A complete axiomatisation of Circuit-PLL, the logic of §7.1 of {cite}`FairtloughMendler1997`, with or without $`\bigcirc`
  * OPEN
  * –
  * 12
:::

# The mechanisation

Every numbered result of the paper is mechanised in Lean 4, with the
library Mathlib; where a remark is not, the text says so.  A statement
marked PROVED has been checked by Lean's kernel; a statement marked REFUTED
has a negation that has been; an OPEN statement has neither a proof nor a
refutation, and no declaration.  The statements displayed in the text are
printed from the compiled declarations, in the notation of the paper, and
those repeated in Lean's own notation are printed from the same source.
Nothing is assumed: the one result taken from the literature without proof,
the theorem of {cite}`MaksimovaSkvortsovShehtman1979`, enters as a
hypothesis of the statement that uses it.  Two arguments are not
mechanised, and the text says so where they occur: the coNP-completeness
of validity for $`\lor`-free formulas (Section 5), since the mechanisation
has no notion of complexity class, and the reduction of Circuit-PLL to a
semantics by words (Section 11), which is the argument of
{cite}`FairtloughMendler1997`; the results of Section 11 are about that
semantics.

The pin of a result lists the axioms of Lean on which its proof depends.
The semantic theorems use classical logic and the axiom of choice: the
bound of an implication is a function chosen for each bound of the
antecedent (Theorem 2.7), and the worlds of the completeness proof are
maximal sets of formulas.  The derivations in St of Sections 3 and 12
depend on propositional extensionality alone, and the two syntactic
theorems of Section 8, conservativity and the equivalence of the two
axiomatisations of the fragment, do not use choice.  The decision
procedure of Theorem 5.15 is a term that the kernel can run, and the small
examples of Section 5 are decided in that way.  The completeness of the
sequent calculi of Section 6 uses choice, through the frames; their
decision procedures do not.

The proofs in the text are outlines of the mechanised proofs.  Each section
ends with a table of the declarations it rests on.  Results of
{cite}`FairtloughMendler1997`, {cite}`Mendler2000` and
{cite}`FairtloughMendler2003` are cited by the numbers they have in the
authors' preprints of those papers, which are the versions we have used.
