import Verso
import VersoManual
import CLPPaper.Src
import CLPPaper.Cite
import CLPPaper.Layout
import PaperKit.Stamp
import PSTPaper.Math
import PSTPaper.Blocks
import LaxLogic.PLL.PST.Undecidability.Results
import LaxLogic.PLL.PST.Effective.Results

open Verso.Genre
open Verso.Genre.Manual
open CLPPaper CLPPaper.Cite PaperKit.Math PaperKit.Blocks PaperKit.Stamp
open PLLND PLLND.Circuits PLLND.PST PLLND.PST.Eff

set_option paperkit.notation "pst"
set_option paperkit.pins true

#doc (Manual) "An Axiomatisation of Propositional Stabilisation Theory: Extended Abstract" =>
%%%
authors := ["Matthew Fairtlough", "Michael Mendler"]
%%%

{paperStamp (number := "V") (name := "Stabilisation, extended abstract")}`PSTAbstract/VERSION`

{texSetup}

Read the formulas of Propositional Lax Logic (PLL)
{pcite}`FairtloughMendler1997` as statements about the signals of a
digital circuit, let the modality $`\bigcirc` say “after a bounded
delay”, and count a formula as valid if one stabilisation bound serves it
in every execution of every circuit.  This is Mendler's Propositional
Stabilisation Theory (PST) {pcite}`Mendler2000`, whose axiomatisation and
decision problem were left open.  We give a calculus, St, of six schemas
over PLL, and prove it sound and complete; St is decidable and has a
cut-free sequent calculus.  St is not closed under substitution.  On
formulas without the modality, its largest substitution-closed part is
Medvedev's logic of finite problems ML, and its closure under substitution
is Dummett's LC.  So a decidable, finitely axiomatised calculus has ML as
its core, and the recent proofs that ML is undecidable
{pcite}`Pawlowski2026 AlmeidaKnudstorp2026` bear directly on it; we have
joined the formalisation of the second to our ML, and made its reduction
from periodic tiling a program of ours in Lean.  Every
result is mechanised in Lean 4, with the exceptions stated, and every
statement displayed below is printed from the checked development.  This
is an extended abstract of the full paper (57 pages); we write PROVED for
a statement the Lean kernel has checked, REFUTED for one it has checked a
countermodel to, and OPEN otherwise.

# The logic

A circuit is a set of executions, each a waveform assigning a value to
every signal at every time; an atom is a statement about the values of the
signals at one time.  The connectives are read intuitionistically over
time, and $`\bigcirc\varphi` holds when $`\varphi` holds from some later
time on, after a delay that is bounded over all executions of the circuit.
A formula is valid when one bound serves it in all executions.  This is
the second class of circuit models with which {cite}`FairtloughMendler1997`
end, and the semantics of PST.  Double negation expresses stabilisation at
some time, and $`\bigcirc` stabilisation within a bound, so that the logic
separates the two.

The valid formulas are not closed under substitution (REFUTED, in Lean, by
a valid formula with an invalid instance).  Any axiomatisation must
therefore restrict what may be put for some of its letters.

# The calculus St

St adds six schemas to PLL:

{schemas (skip := "wait")}`PLLND.PST.InstOf`

A formula is _flat_ if neither $`\lor` nor $`\bigcirc` occurs in it; the
other letters are arbitrary.  The main theorem (PROVED):

{stmt}`stComplete`

The completeness proof reduces validity to truth in finitely many finite
linear structures with two kinds of world.  From it (all PROVED): validity
is decidable, with a certificate the kernel checks on either side; St has
the disjunction property, and $`\bigcirc\varphi` is valid only if
$`\varphi` is; it has the finite model property for the constraint models
of PLL.  For formulas without $`\lor`, a refutation can be taken with at
most $`n + 1` states for $`n` atoms, and classical logic embeds by double
negation of the atoms; from these, validity of such formulas is
coNP-complete, by an argument on paper (OPEN as a mechanised statement).
St has a sequent calculus in which each schema is a rule, with formulas
drawn from a finite set computed from the end sequent: it is sound and
complete, cut is admissible, and derivability is decidable (PROVED).  Each
schema is independent of the other five (PROVED).  PST itself is St with
the axioms $`\lnot(a = 1 \land a = 0)` (PROVED).

# Medvedev's logic as the core of St

Let St₀ be the set of valid formulas without $`\bigcirc`.  It is
axiomatised over intuitionistic logic by the $`\bigcirc`-free instances
of _split_ and _linear_, which proves a conjecture of {cite}`Mendler2000`
(PROVED).  Two substitution-closed logics are determined by St₀.

The _core_ is the set of formulas all of whose substitution instances are
valid: the largest substitution-closed logic inside St₀.  Medvedev's logic
ML is defined in Lean twice, by finite problems {pcite}`Medvedev1962` and
by the frames of nonempty subsets of a finite set, and the two definitions
are proved to agree.  The core is ML (PROVED; this is Mendler's theorem,
proved anew from the frames of the completeness proof):

{stmt}`schemValid_iff_finiteProblem`

The _closure_ is what St derives when the rule of substitution is added:
the least substitution-closed logic containing St₀.  It is Dummett's LC
{pcite}`Dummett1959`, with the modality read as double negation
(PROVED; $`\mathrm{nn}` replaces $`\bigcirc` by $`\lnot\lnot`):

{stmt}`SubstClosure.closure_iff_lc`

So on $`\bigcirc`-free formulas $`\mathrm{ML} \subsetneq \mathrm{St}_0 \subsetneq \mathrm{LC}` (PROVED).  An instance of
_linear_ is in St₀ and not in ML:

{stmt}`SubstClosure.linear_valid_not_ML`

and Dummett's formula is in LC and not in St₀, since St has the
disjunction property:

{stmt}`SubstClosure.dummett_closure_not_valid`

So ML is not what St gives when substitution instances are added; it is
fixed by its semantics, and has no presentation of that kind.  What can be
said about presenting the core is a question of recursion theory, in three
parts.

1. _A finite axiomatisation by schemas._  ML has none
   {pcite}`MaksimovaSkvortsovShehtman1979`, so neither does the core of St
   over PLL.  The theorem of Maksimova, Skvortsov and Shehtman enters the
   Lean as a hypothesis; the implication is PROVED.

2. _An effective axiomatisation of any kind._  ML is co-r.e.: a formula
   outside it fails in some finite frame, which can be found by search
   (the characterisation of the complement is PROVED).  By Craig's
   theorem, a co-r.e. logic has a recursively enumerable axiomatisation
   exactly when it is decidable.  This step is standard recursion theory
   and is not mechanised.

3. _Decidability._  {cite}`Pawlowski2026` and {cite}`AlmeidaKnudstorp2026`
   both reduce periodic tiling to the complement of ML, and both formalise
   the combinatorial core in Lean.  We have joined the second formalisation
   to the ML of this paper, in three steps.

   First, their criterion, proved for our ML directly from its frames,
   without the general correspondence theorem the preprint passes through
   (PROVED): for a finite poset with a least element and a closed domain
   relating upsets only, the canonical formula is outside ML if and only if
   the poset has a Medvedev cover (Theorem 2.16 of
   {cite}`AlmeidaKnudstorp2026`).

   Second, both problems in effective form (PROVED).  ML is $`\Pi^0_1` with
   a decidable matrix: $`\mathit{mlCheckN}(n, \varphi)` decides validity in
   the Medvedev frame on $`n` points, its worlds coded as bit masks, and a
   refutation is a finite object whose check is a program proved sound
   without the axiom of choice.  Periodic tiling,
   $`W \in \mathrm{PER}` (the tile set $`W` tiles a torus), is
   $`\Sigma^0_1` in the same way, without choice.

   {stmt}`Eff.ml_pi1`

   Third, the reduction as a program of ours.  For a tile set $`W`,
   $`P_W` is a partial order on $`19 + 4|W|` points given as a Boolean
   table, $`D_W` a list of pairs of bit masks, $`\rho_W` the canonical
   formula of $`P_W` and $`D_W`, and $`\Phi(W)` the conjunction of
   $`\rho_{W'}` over the nonempty parts $`W'` of $`W`; all are definitions
   without choice.  Their Theorem 10.1 holds for $`\Phi` given their
   Propositions 8.5 and 9.4, which say that a cover of $`P_V` gives a
   tiling, and that a tiling using every tile of $`V`
   ($`V \in \mathrm{PER}_{\mathrm{all}}`) gives a cover (PROVED):

   {stmt}`Tiling.tiling_reduction`

   Their Lean proves the two propositions for their own poset; a file of
   ours that imports it transfers them to $`P_W` and $`D_W`, so that the
   reduction holds for our ML with nothing assumed (PROVED, by a file not
   yet in our repository, since their code carries no licence).  $`\Phi` is
   a program, but not one that can be run: for one tile, $`\rho_W` has
   about $`1.5 \cdot 10^{10}` conjuncts.  Periodic tiling is r.e.-complete
   {pcite}`GurevichKoryakov1972`, so on paper ML is $`\Pi^0_1`-complete,
   the core of St has no effective axiomatisation at all, and St is a
   decidable, finitely axiomatised calculus whose largest
   substitution-closed sublogic is $`\Pi^0_1`-complete.  The theorem of
   Gurevich and Koryakov is not mechanised, and Lean has no notion of a
   computable function, so the undecidability itself is not a Lean
   statement.

# Further results

The full paper also treats special classes of circuits: the constant
circuits, whose logic is Medvedev's logic of singleton problems, and
circuits with finitely many executions, in which the modality is
definable from the other connectives (over all circuits it is not:
REFUTED).  It compares St with the $`\bigcirc`-free fragment of
Circuit-PLL, the logic of the first class of circuit models of
{cite}`FairtloughMendler1997`: in their semantics by words that fragment
contains intuitionistic logic, is not closed under substitution, is
incomparable with St and is decidable.  It extracts stabilisation bounds
from proofs in PLL, shows that PLL with two rules for the modality, taking
the later and the earlier of two delays, is complete for the bounds of the
formulas $`\bigcirc P_1 \twoheadrightarrow \cdots \twoheadrightarrow \bigcirc P_n \twoheadrightarrow \bigcirc Q`,
and that it is not complete for Mendler's elementary formulas.

# The mechanisation

The development for this paper is about 28,000 lines of Lean 4 with
Mathlib, within the axioms propext, Classical.choice and Quot.sound, each
theorem's axioms pinned and checked when it is built.  Where a procedure is
the point, choice is kept out: the decision procedure for St is a term the
kernel runs; the check of a refutation of ML, the matrices of the
$`\Pi^0_1` and $`\Sigma^0_1` forms and the map from tile sets to formulas
are definitions without choice, and the soundness of the check is proved
without it.  The semantic theorems use choice.  Not mechanised: the
theorem of Maksimova, Skvortsov and Shehtman (a hypothesis); Propositions
8.5 and 9.4 of Almeida and Knudstorp (hypotheses in our repository) and the
theorem of Gurevich and Koryakov; the complexity class (on paper); the
reduction of Circuit-PLL to words, which is Fairtlough and Mendler's; and
two remarks on bounds (on paper).

The Lean was written with an AI assistant, Claude (Anthropic), working to
a fixed discipline: each statement is written down, as a Lean type, and
screened against designed countermodels before any proof of it is begun;
a result counts as PROVED only when the kernel has checked it within its
pinned axioms; and the statements in the paper are printed from the
checked development, never typed.  The choices of what to state, and of
which definition is the right one, were made by the first author.

# References

{references}
