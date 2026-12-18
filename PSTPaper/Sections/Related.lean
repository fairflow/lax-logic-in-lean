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
has a complete axiomatisation.  That question is about a different logic,
and nothing in this paper bears on it.  In the second (§7.2) a model is
built from a set of waveforms closed under shifts: these are the circuit
models of Section 2.  For them the earlier paper observes that
$`\lnot\bigcirc\bot` and
$`\bigcirc(\varphi \lor \psi) \twoheadrightarrow \bigcirc\varphi \lor \bigcirc\psi`
hold, states the two propositions on bounded transitions (here
Propositions 2.10 and 2.11), announces the reading of forcing by bounds
(here Theorem 2.7), and identifies the theory of the constant circuits
with Medvedev's logic of singleton problems (here Theorem 9.2, where the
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
  Corollary 5.16 and Proposition 6.5);
* that $`\bigcirc\varphi \twoheadrightarrow \lnot\lnot\varphi` is in PST,
  and that $`\bigcirc` is trivial once $`\lnot\lnot\varphi \twoheadrightarrow \varphi`
  is assumed (his Proposition 4.2 and its proof; here Proposition 3.4);
* that the formulas of the $`\bigcirc`-free fragment all of whose instances
  are in PST are the theorems of Medvedev's logic of finite problems (his
  Theorem 4.10; here Theorem 7.7), with the consequence, drawn there from
  the theorem of {cite}`MaksimovaSkvortsovShehtman1979`, that these
  formulas have no finite axiomatisation.

The same paper shows that the formulas over one signal form a finite
algebra, which it describes (his Theorem 4.5).  By Theorem 5.17 the
formulas over any finite set of constants form a finite algebra, since two
of them are equivalent exactly when they are forced at the same worlds of
one finite model; we have not compared that model, for one signal, with his
description.  His results on the fragments determined by linear behaviours
and by constant behaviours (his Propositions 4.6 to 4.9) are not mechanised,
except for what Section 9 has on constant circuits.

Two questions of that paper are answered here.  It conjectures an
axiomatisation of the $`\bigcirc`-free fragment by two schemes and the
exclusion axioms: this is Theorem 7.5.  Its conclusion names a complete
axiomatisation of PST, and the complexity of its decision problem, as
future work: Corollary 6.3 is such an axiomatisation, and by Theorem 6.4
the problem is decidable.  Its complexity remains open (below).  The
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
through maximal sets of formulas.  {cite}`Mendler2000` conjectures a proof
system for PST that is sound and complete for the bounds themselves.
Nothing here decides that conjecture.

# Medvedev's logic and inquisitive logic

Medvedev's logic of finite problems
{pcite}`Medvedev1962 Medvedev1966` contains the schema of
{cite}`KreiselPutnam1957` and is not finitely axiomatisable
{pcite}`MaksimovaSkvortsovShehtman1979`.  The logic of singleton problems
was studied by {cite}`MiglioliEtAl1989`: {cite}`FairtloughMendler1997`
refer to them for its axiomatisation, and {cite}`Mendler2000` for the
theorem that Medvedev's logic is its substitution-closed part.  We have
used that theorem in the form in which it is mechanised here (Section 9).

The logic of singleton problems is now known as inquisitive logic
{pcite}`CiardelliRoelofsen2011`.  The support relation of inquisitive
semantics, between a set of valuations and a formula, is forcing in the
lattices $`L_n` of Section 9 under regular valuations, with the empty set
as the fallible world; this is a comparison of definitions, and is not
part of the mechanisation.  {cite}`CiardelliRoelofsen2011` axiomatise the
logic by the Kreisel–Putnam schema together with
$`\lnot\lnot p \twoheadrightarrow p` for atoms, and show that its
substitution-closed part is Medvedev's logic.  The pattern recurs in St: a
logic that is not closed under substitution; a class of formulas that are
true or false of single points (there the disjunction-free formulas, which
behave classically; here the flat formulas, which obey the linearity of
{cite}`Dummett1959`); and the schema _split_ in place of substitution.
Inquisitive logic over intuitionistic Kripke models is axiomatised by
{cite}`CiardelliIemhoffYang2020`, with a schema of the same form, and
{cite}`Holliday2020` translates it into PLL.  Inquisitive extensions of
other logics are studied by {cite}`Puncochar2016`, {cite}`Puncochar2019`
and {cite}`FergusonPuncochar2023`.  We have not determined whether
Theorem 7.5 is an instance of results in those papers, with Dummett's logic
as the base.  The modality is what St adds to the pattern: _delay_ and
_bounded_ relate bounded stabilisation to stabilisation.

# Open problems

* _Complexity._  The procedure of Theorem 5.15 examines every frame on the
  atoms of a formula, and their number is doubly exponential in the number
  of atoms.  The complexity of validity in St, and in PST, is OPEN.
* _A calculus without cut._  PLL has a cut-free sequent calculus
  ({ncite}`FairtloughMendler1997`, Theorem 2.6).  St is PLL with axioms; a
  sequent calculus for it in which cut is admissible, or any calculus that
  gives proof search, is OPEN.
* _Bounds from proofs._  A calculus for St whose proofs compute bounds,
  and which is complete for them in the sense of
  {cite}`FairtloughMendler2003` or of the conjecture of
  {cite}`Mendler2000`, is OPEN.
* _Substitution._  The logic of the formulas all of whose instances are
  valid has a finite Kripke semantics (Section 7), and its
  $`\bigcirc`-free part is Medvedev's logic.  Whether it is decidable is
  OPEN here, and so is an axiomatisation of it relative to Medvedev's
  logic.  The decidability of Medvedev's logic is an old question.  Two
  recent preprints announce that it is undecidable
  {pcite}`Pawlowski2026 AlmeidaKnudstorp2026`; we have not
  examined them.  If it is, the logic of this item is undecidable as well,
  by Theorem 7.7.
* _Circuit-PLL._  The question of {cite}`FairtloughMendler1997` about the
  models of single timing diagrams is untouched.
* _Other delay models._  Time here is discrete, and a circuit is any set of
  executions closed under shifts.  The logics of narrower classes of
  circuits, such as those built from gates with bounded delays, extend St
  and are not treated.
