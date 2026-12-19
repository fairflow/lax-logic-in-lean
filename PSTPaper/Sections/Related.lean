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

#doc (Manual) "Related Work and Open Problems" =>

This section says what was known before, what the paper adds to it, and
what it leaves open.

# The circuit models of lax logic

{cite}`FairtloughMendler1997` close with two interpretations of PLL over
circuits (§7).  In the first (§7.1) a constraint model is built from a
single timing diagram, with intervals of time as its worlds.  The theory of
those models is called Circuit-PLL there, and the authors ask whether it
has a complete axiomatisation.  That question is about a different logic.
Section 11 treats its fragment without $`\bigcirc` in the semantics by
words of the authors' proof that the fragment is decidable, and leaves the
question open.  In the second (§7.2) a model is
built from a set of waveforms closed under shifts: these are the circuit
models of Section 2.  For them the earlier paper observes that
$`\lnot\bigcirc\bot` and
$`\bigcirc(\varphi \lor \psi) \twoheadrightarrow \bigcirc\varphi \lor \bigcirc\psi`
hold, states the two propositions on bounded transitions (here
Propositions 2.10 and 2.11), announces the reading of forcing by bounds
(here Theorem 2.7), and identifies the theory of the constant circuits
with Medvedev's logic of singleton problems (here Theorem 10.2, where the
translation of the constants is made explicit).  The two formulas are the
schemas _noFail_ and _orDist_, and correspond to the two frame conditions
of its Theorem 4.5.  Two further remarks of that section, that a single
constant execution validates the classical laws and that a doubly negated
formula is a classical statement about the states in which executions come
to rest, are not mechanised here.

# Stabilisation theory

{cite}`Mendler2000` takes the reading by bounds as the definition.  His
theory PST is the set of formulas, over the constants $`a = 1` and
$`a = 0`, that have one bound for all waveforms; it is used there to
specify timing analyses of combinational circuits and to compare them.  Of
the results of that paper on PST as a logic, the following are mechanised
here, each with a proof from the axiomatisation or from the frames:

* the disjunction property, and that $`\bigcirc\varphi \in \mathrm{PST}`
  implies $`\varphi \in \mathrm{PST}` (his Proposition 4.1; here
  Corollary 5.16 and Proposition 7.5);
* that $`\bigcirc\varphi \twoheadrightarrow \lnot\lnot\varphi` is in PST,
  and that $`\bigcirc` is trivial once $`\lnot\lnot\varphi \twoheadrightarrow \varphi`
  is assumed (his Proposition 4.2 and its proof; here Proposition 3.4);
* that the formulas of the $`\bigcirc`-free fragment all of whose instances
  are in PST are exactly the members of Medvedev's logic of finite problems (his
  Theorem 4.10; here Theorem 8.7), with the consequence, drawn there from
  the theorem of {cite}`MaksimovaSkvortsovShehtman1979`, that these
  formulas have no finite axiomatisation.

The same paper shows that the formulas over one signal form a finite
algebra, which it describes (his Theorem 4.5).  By Theorem 5.17 the
formulas over any finite set of constants form a finite algebra, since two
of them are equivalent exactly when they are forced at the same worlds of
one finite model; we have not compared that model, for one signal, with his
description.  His results on the fragments determined by linear behaviours
and by constant behaviours (his Propositions 4.6 to 4.9) are not mechanised,
except for what Section 10 has on constant circuits.

Two questions of that paper are answered here.  It conjectures an
axiomatisation of the $`\bigcirc`-free fragment by two schemes and the
exclusion axioms: this is Theorem 8.5.  Its conclusion names a complete
axiomatisation of PST, and the complexity of its decision problem, as
future work: Corollary 7.3 is such an axiomatisation, and by Theorem 7.4
the problem is decidable.  Its complexity remains open (below).  For St,
validity of formulas without $`\lor` is coNP-complete, by the argument
after Theorem 5.21, which is not mechanised.  A third, its conjecture of a
proof system complete for bounds, is answered in part in Section 12.  The
companion paper {pcite}`Mendler2000a` gives a proof system that is sound
for a timing interpretation of intuitionistic propositional logic, and
leaves completeness open; we have not compared that system with St.

# Bounds from proofs

Nearest to St among earlier calculi is iLC-h
{pcite}`FairtloughMendler2003`: lax logic without disjunction, with
$`\lnot\bigcirc\bot` and with the linearity schema restricted as _linear_
is here, in which every proof denotes a bound.  It is interpreted over
finite linear Kripke models with a measure of effort on each step, which
may be infinite.  It is sound, and it is complete, in the sense that it
derives the bounds that hold, for the formulas in which $`\bigcirc` occurs
neither to the left of an implication nor under another $`\bigcirc`.  The
authors show that one formula, their (4), has no bound that is uniform
over those models, so that it is not a theorem of iLC-h.  Over executions
every delay is finite, and the same formula is a theorem of St: it follows
in PLL from one instance of _delay_, and it is not derivable in PLL from
instances of the other schemas.  PROVED.

{stmt}`Examples.fm4`

{stmt}`Examples.fm4Derivable`

{stmt}`Examples.validFm4`

{stmt}`Examples.fm4NeedsDelay`

The axioms of iLC-h are theorems of St (a comparison of the two lists of
axioms, which is not mechanised).  So on the formulas without disjunction
St is properly stronger, and _delay_ separates the two calculi on this
formula.  What St does not have is the other half of that paper: a proof
in St shows that a bound exists, and does not compute one.  The
completeness proof of Section 5 is not constructive, since it passes
through maximal sets of formulas.  Section 12 recovers part of it:
derivations in St compute bounds when they use neither _delay_ nor _split_
with an informative antecedent (Theorem 12.11).  Formula (4) is a theorem
only by _delay_, and no bound of it is computed there.
{cite}`Mendler2000` conjectures a proof system for PST that is sound and
complete for the bounds themselves, at least for his elementary formulas.
In the form of uniform validity, over all readings, Section 12 proves the
conjecture for the formulas
$`\bigcirc P_1 \twoheadrightarrow \cdots \twoheadrightarrow \bigcirc P_n \twoheadrightarrow \bigcirc Q`,
by the calculus BND (Theorem 12.16), and refutes completeness of BND for
the elementary formulas (Theorem 12.19).  Whether some calculus is complete
for them is OPEN, and so is the conjecture for Mendler's own reading.  The
fragment of iLC-h on which it is complete and the Horn fragment of BND
differ: $`\bigcirc` occurs to the left of implications in the second and
not in the first.

# Medvedev's logic and inquisitive logic

Medvedev's logic of finite problems
{pcite}`Medvedev1962 Medvedev1966` contains the schema of
{cite}`KreiselPutnam1957` and is not finitely axiomatisable
{pcite}`MaksimovaSkvortsovShehtman1979`.  The logic of singleton problems
was studied by {cite}`MiglioliEtAl1989`: {cite}`FairtloughMendler1997`
refer to them for its axiomatisation, and {cite}`Mendler2000` for the
theorem that Medvedev's logic is the largest substitution-closed logic
inside it.  We have
used that theorem in the form in which it is mechanised here (Section 10).

The logic of singleton problems is now known as inquisitive logic
{pcite}`CiardelliRoelofsen2011`.  The support relation of inquisitive
semantics, between a set of valuations and a formula, is forcing in the
lattices $`L_n` of Section 10 under regular valuations, with the empty set
as the fallible world; this is a comparison of definitions, and is not
part of the mechanisation.  {cite}`CiardelliRoelofsen2011` axiomatise the
logic by the Kreisel–Putnam schema together with
$`\lnot\lnot p \twoheadrightarrow p` for atoms, and show that its
largest substitution-closed sublogic is Medvedev's logic.  The pattern recurs in St: a
logic that is not closed under substitution; a class of formulas that are
true or false of single points (there the disjunction-free formulas, which
behave classically; here the flat formulas, which obey the linearity of
{cite}`Dummett1959`); and the schema _split_ in place of substitution.
Inquisitive logic over intuitionistic Kripke models is axiomatised by
{cite}`CiardelliIemhoffYang2020`, with a schema of the same form, and
{cite}`Holliday2020` translates it into PLL.  Inquisitive extensions of
other logics are studied by {cite}`Puncochar2016`, {cite}`Puncochar2019`
and {cite}`FergusonPuncochar2023`; beside Theorem 8.7 we place the
$`\bigcirc`-free fragment of St between two of the logics of the last.  We
have not determined whether Theorem 8.5 is an instance of results in those
papers, with Dummett's logic as the base.  The modality is what St adds to the pattern: _delay_ and
_bounded_ relate bounded stabilisation to stabilisation.

# Open problems

* _Complexity._  The procedure of Theorem 5.15 examines every frame on the
  atoms of a formula, and their number is doubly exponential in the number
  of atoms.  For formulas without $`\lor`, Theorems 5.20 and 5.21 give
  coNP-completeness by an argument on paper.  With $`\lor` the normal form
  can be exponentially long, and the complexity of validity in St, and in
  PST, is OPEN.
* _Proof search._  The decision procedures of the sequent calculi of
  Section 6 search for derivations up to the number of sequents over a
  finite set of formulas; they show decidability and are not meant to be
  run.  A calculus for St in which backward search terminates without such
  a bound, in the manner of the contraction-free calculus of
  {cite}`Dyckhoff1992` for intuitionistic logic, is OPEN.
* _Bounds from proofs._  A calculus for all of St whose proofs compute
  bounds is OPEN: no realiser is known for _delay_, and for one instance
  of _split_ with an informative antecedent no uniformly valid bound is
  continuous (Theorem 12.12).  A calculus complete for the bounds of
  Mendler's elementary formulas, in the sense of Theorem 12.16, is OPEN;
  by the argument of Section 12, which is on paper, its extraction cannot
  be homogeneous in the delays.  For PST itself, under Mendler's reading,
  the conjecture of {cite}`Mendler2000` is OPEN, on the Horn fragment as
  well.
* _Substitution._  The core of St, the logic of the formulas all of whose
  instances are valid, has a finite Kripke semantics (Section 8), and its
  $`\bigcirc`-free part is Medvedev's logic.  Since its complement is
  recursively enumerable, it has a recursively enumerable axiomatisation
  of some kind exactly when it is decidable.  An axiomatisation of the core relative to Medvedev's logic is
  OPEN as well.  The decidability of Medvedev's logic is an old question.
  Two preprints of September 2026 prove that it is undecidable
  {pcite}`Pawlowski2026 AlmeidaKnudstorp2026`, with formalisations in
  Lean; neither has been peer reviewed.  Section 8 joins the formalisation
  of Almeida and Knudstorp to our ML: their criterion is PROVED for it, the
  reduction from periodic tiling is a program of ours, PROVED correct given
  their Propositions 8.5 and 9.4, and those two hold for our objects by
  their Lean.  With the theorem of Gurevich and Koryakov, not mechanised,
  the core of St is undecidable, by Theorem 8.7, and has no axiomatisation
  of any effective kind.  Pawlowski's repository {pcite}`MedvedevLean2026`
  also treats the side of computability, with Mathlib; we have not
  compared the two constructions.
* _Circuit-PLL._  A complete axiomatisation of the logic of the models of
  single timing diagrams {pcite}`FairtloughMendler1997`, with or without
  $`\bigcirc`, is OPEN.  Section 11 decides the fragment without
  $`\bigcirc` in the semantics by words; the reduction from timing diagrams
  to words, the argument of {cite}`FairtloughMendler1997`, is not
  mechanised, and the logic with $`\bigcirc` is not treated.
* _Other delay models._  Time here is discrete, and a circuit is any set of
  executions closed under shifts.  The logics of narrower classes of
  circuits, such as those built from gates with bounded delays, extend St
  and are not treated.
