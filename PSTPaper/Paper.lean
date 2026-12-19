import Verso
import VersoManual
import PSTPaper.Sections.Introduction
import PSTPaper.Sections.Semantics
import PSTPaper.Sections.Calculus
import PSTPaper.Sections.Soundness
import PSTPaper.Sections.Completeness
import PSTPaper.Sections.CutFree
import PSTPaper.Sections.Reading
import PSTPaper.Sections.Fragment
import PSTPaper.Sections.Independence
import PSTPaper.Sections.Special
import PSTPaper.Sections.CircuitPLL
import PSTPaper.Sections.Bounds
import PSTPaper.Sections.Related
import PSTPaper.Sections.References
import CLPPaper.Src
import CLPPaper.Layout
import PaperKit.Stamp

open Verso.Genre
open Verso.Genre.Manual
open CLPPaper PaperKit.Stamp

#doc (Manual) "An Axiomatisation of Propositional Stabilisation Theory" =>
%%%
authors := ["Matthew Fairtlough", "Michael Mendler"]
%%%

{paperStamp (number := "V") (name := "Stabilisation")}`PSTPaper/VERSION`

{texSetup}

We investigate the logic of bounded stabilisation in digital circuits.  Its
formulas are those of Propositional Lax Logic (PLL), read over the
waveforms of a set of signals: a formula is valid if one stabilisation
bound serves it in every waveform, and the modality $`\bigcirc` of PLL
expresses stabilisation within a bounded delay, where double negation
expresses stabilisation at some time.  The semantics is that of the second
class of circuit models with which the paper of Fairtlough and Mendler on
PLL ends, and of Mendler's Propositional Stabilisation Theory (PST).  An
axiomatisation of PST, and its decision problem, had been left open.

We present a calculus, St, which adds six axiom schemas to PLL, and prove
it sound and complete for the formulas valid in all circuits, whatever the
propositional constants are taken to say; PST is St with the axioms
$`\lnot(a = 1 \land a = 0)`.  The completeness proof reduces validity to
truth in finitely many finite linear structures with two kinds of world,
which gives a decision procedure, the disjunction property and the finite
model property for the constraint models of PLL; for formulas without
disjunction a refutation can be taken of polynomial size, and classical
logic embeds by double negation of the atoms, from which validity of those
formulas is coNP-complete.  St has a sequent calculus in which each schema
is a rule, with formulas drawn from a finite set computed from the end
sequent; it is sound and complete, cut is admissible, and derivability is
decidable.  St is not closed under
substitution: four of its schemas restrict the formulas that may be
substituted.  Its fragment without the modality is axiomatised over
intuitionistic logic by two of the schemas, which proves a conjecture of
Mendler.  The formulas of that fragment all of whose substitution instances
are valid are exactly the members of Medvedev's logic of finite problems, a
theorem of Mendler which we prove anew.  So Medvedev's logic is the largest
logic inside St that is closed under substitution, and by the theorem of
Maksimova, Skvortsov and Shehtman this core has no finite axiomatisation by
schemas.  Medvedev's logic is $`\Pi^0_1`, and we give the reduction of
Almeida and Knudstorp from periodic tiling to its complement as a program
of ours, proved correct given two of their propositions, which their Lean
proves for our objects; with the theorem of Gurevich and Koryakov, which is
not mechanised, Medvedev's logic and the core of St are undecidable.  What St derives when the rule of substitution is added is a
different logic, the least one containing St: Dummett's LC, with the
modality read as double negation.  Each of
the six schemas is independent of the others.

We conclude with special classes of circuits, among them the constant
circuits, whose theory is Medvedev's logic of singleton problems; with the
fragment without the modality of Circuit-PLL, the logic of the first class
of circuit models of Fairtlough and Mendler, which in the semantics by words
of their decidability proof contains intuitionistic logic, is not closed
under substitution, is incomparable with St and is decidable; with bounds
computed from proofs, where the bounds extracted from derivations in PLL
serve their formulas, and PLL with two rules added for the modality,
which take the later and the earlier of two delays, is complete for the
bounds of the formulas
$`\bigcirc P_1 \twoheadrightarrow \cdots \twoheadrightarrow \bigcirc P_n \twoheadrightarrow \bigcirc Q`,
a case of a conjecture of Mendler, and is not complete for his elementary
formulas; and with a comparison of St and the calculus iLC-h of Fairtlough
and Mendler, in which proofs compute bounds.  The results are mechanised in
Lean 4, with these exceptions: the theorem of Maksimova, Skvortsov and
Shehtman, which enters as a hypothesis; the two propositions of Almeida and
Knudstorp, which enter as hypotheses, and the theorem of Gurevich and
Koryakov; the complexity class, which is argued on paper; the reduction of Circuit-PLL to words, which is Fairtlough
and Mendler's; and two remarks on bounds, which are argued on paper.
The statements displayed in the paper are printed from the checked
development.

{include 0 PSTPaper.Sections.Introduction}
{include 0 PSTPaper.Sections.Semantics}
{include 0 PSTPaper.Sections.Calculus}
{include 0 PSTPaper.Sections.Soundness}
{include 0 PSTPaper.Sections.Completeness}
{include 0 PSTPaper.Sections.CutFree}
{include 0 PSTPaper.Sections.Reading}
{include 0 PSTPaper.Sections.Fragment}
{include 0 PSTPaper.Sections.Independence}
{include 0 PSTPaper.Sections.Special}
{include 0 PSTPaper.Sections.CircuitPLL}
{include 0 PSTPaper.Sections.Bounds}
{include 0 PSTPaper.Sections.Related}
{include 0 PSTPaper.Sections.References}
