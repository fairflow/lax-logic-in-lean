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

#doc (Manual) "The Fragment without the Modality, and Medvedev's Logic" =>

{cite}`FairtloughMendler1997` show that PLL is conservative over
intuitionistic propositional logic (Theorem 2.4).  St is not: its
$`\bigcirc`-free theorems include instances of _split_ and _linear_.  This
section shows that they include nothing else, proves the axiomatisation
that {cite}`Mendler2000` conjectures for the $`\bigcirc`-free fragment of
PST, and proves anew, from the frames of Section 5, his theorem that the
largest logic closed under substitution inside the fragment is Medvedev's
logic of finite problems.  It then shows that the least logic closed under
substitution that contains the fragment, which is what the calculus derives
when the rule of substitution is added, is a different logic: Dummett's LC.
The last subsection says what follows for the axiomatisation and the
decision problem of Medvedev's logic.

# The fragment

*Definition 8.1.*  Let $`\mathsf{I}` be the set of the $`\bigcirc`-free
instances of _split_ and _linear_ in which the formulas restricted by the
schemas are flat.  We write $`\Gamma \vdash_{\mathrm{IPC}+\mathsf{I}} \varphi`
when $`\varphi` is derivable in intuitionistic propositional logic from
$`\Gamma` and members of $`\mathsf{I}`.

{stmt}`IAx`

{stmt}`IpcD`

*Theorem 8.2* (Conservativity).  For $`\bigcirc`-free hypotheses and
conclusion, derivability in St is derivability in
$`\mathrm{IPC}+\mathsf{I}`.  PROVED.

{stmt}`conservative`

{leanStmt conservative}

_Proof._  By an interpretation $`T` of the language in its
$`\bigcirc`-free part: $`T` commutes with the other connectives, and
$`T(\bigcirc\varphi)` is the disjunction of the formulas
$`\lnot\lnot\alpha` for $`\alpha` in the normal form of $`T(\varphi)`,
computed in the fragment.  Under $`T` the two rules of $`\bigcirc` become
derivable rules of $`\mathrm{IPC}+\mathsf{I}`, and the image of every
instance of a schema is derivable there; $`T` is the identity on
$`\bigcirc`-free formulas.  The proof is syntactic and does not use the
completeness theorem.  $`\square`

*Corollary 8.3.*  $`\mathrm{IPC}+\mathsf{I}` is sound and complete for the
$`\bigcirc`-free valid formulas, and with the hypotheses of a reading for
the $`\bigcirc`-free formulas valid under it.  PROVED.

{stmt}`fragmentComplete`

{stmt}`fragmentCompleteFor`

# Mendler's conjecture

{cite}`Mendler2000`, §4.3, conjectures that the $`\bigcirc`-free fragment of
PST is axiomatised over intuitionistic logic by two schemes and exclusion.
The schemes are the following, where $`\gamma` is flat and $`\varphi`,
$`\psi` are $`\bigcirc`-free; we write $`\mathsf{M}` for the set of their
instances.

{stmt}`MAx`

The first scheme is the $`\bigcirc`-free part of _split_.  The second has
the form of a case distinction, like _linear_, with any two formulas for
the cases and a flat conclusion, where _linear_ has flat cases and an
$`\lor`-free conclusion.

*Theorem 8.4.*  The two sets of schemes derive the same formulas.
PROVED.

{stmt}`mendlerSchemes`

*Theorem 8.5* (Mendler's conjecture).  For an injective reading, the
$`\bigcirc`-free formulas valid under it are those derivable in
intuitionistic propositional logic from the two schemes and the exclusion
hypotheses.  PROVED.

{stmt}`mendlerConjecture`

{leanStmt mendlerConjecture}

The second scheme is valid for flat $`\gamma` and arbitrary $`\varphi`,
$`\psi`, with $`\bigcirc` or without.  The condition on $`\gamma` cannot be
dropped: with $`\gamma = (p \twoheadrightarrow q) \lor (q \twoheadrightarrow p)`
the scheme would yield Dummett's linearity formula, which is not valid
(Section 5), and with a modal $`\gamma` it fails for the instance below.
PROVED.

{stmt}`mendlerLinSound`

{stmt}`Examples.lin`

{stmt}`Examples.notValidLinModal`

The countermodel for the last statement is the frame with the states
$`\emptyset \subset \{q, r\} \subset \{p, q, r\}`, of which the first two
have waiting worlds; the instance is false at the waiting world of
$`\emptyset`.

# Substitution and the logic of finite problems

*Definition 8.6.*  A formula is _schematically valid_ if all its
substitution instances are valid.

{stmt}`SchemValid`

The schematically valid formulas are the largest set of valid formulas
closed under substitution: the _logic_ contained in the theory, or its
standard part in the terms of {cite}`Mendler2000`.  We also call this set
the _core_ of St.  It is not obtained by adding substitution instances to
St: what that gives, the _closure_ of St, is a larger logic, determined in
Theorem 8.10 below.  The schemas _noFail_ and _orDist_, which carry no side
condition, belong to the core.  PROVED.

{stmt}`schemValid_noFail`

{stmt}`schemValid_orDist`

Medvedev's logic of finite problems, ML
{pcite}`Medvedev1962 Medvedev1966`, is defined on $`\bigcirc`-free formulas as follows.
A _finite problem_ for each atom $`a` is a nonempty finite set $`F(a)` of
possible solutions with a subset $`X(a)` of actual ones.  The possible
solutions of a conjunction are pairs, those of a disjunction are tagged
solutions of the disjuncts, those of an implication are functions, and
$`\bot` has one possible and no actual solution.  A formula is in ML if for
every $`F` one possible solution of it is actual for every choice of the
$`X(a)`.  Equivalently, ML is the logic of the Kripke frames of the nonempty
subsets of a finite set, ordered by reverse inclusion.  PROVED (the
equivalence).  Both definitions are semantic.  No calculus for ML is used
here, and none with finitely many schemas exists (the last subsection).

{stmt}`FiniteProblemValid`

{stmt}`finiteProblem_iff_kripke`

*Theorem 8.7* ({ncite}`Mendler2000`, Theorem 4.10).  A $`\bigcirc`-free
formula is schematically valid if and only if it is in ML.  The
$`\bigcirc`-free instances are enough; and the same holds under every
reading that gives infinitely many atoms pairwise different signals.
PROVED.

{stmt}`schemValid_iff_finiteProblem`

{stmt}`instancesIffFiniteProblem`

{stmt}`mendlerStandard`

{leanStmt mendlerStandard}

_Proof._  Left to right: the instances of the formula are valid in the
constant circuits, whose logic is that of Medvedev's singleton problems
(Section 10), and a formula all of whose instances hold for singleton
problems is in ML (a theorem of {cite}`MiglioliEtAl1989` that
{cite}`Mendler2000` uses; mechanised here as `finiteProblem_iff_schematic`).
Right to left: fix a substitution $`\sigma`.  The worlds of all frames on
the atoms of $`\varphi[\sigma]` form a finite partial order $`K`.  Let an
atom $`p` hold at a nonempty set $`S \subseteq K` when one member of
$`\mathrm{nf}(\sigma(p))` is true at every point of the set of points that
consists of those all of whose successors are in $`S`, and of a chosen
maximal point above each member of $`S`.  This is a valuation on the frame
of the nonempty subsets of $`K`, for which ML is sound; and at $`S = K` it
gives a member of $`\mathrm{nf}(\varphi[\sigma])` that is true in all
frames.  By Theorem 5.15, $`\varphi[\sigma]` is valid.  $`\square`

The proof that {cite}`Mendler2000` outlines is different: it goes through
a theorem of {cite}`MiglioliEtAl1989` on singleton problems over arbitrary
Kripke models.  The proof above uses the frames of Section 5 and no result
on ML beyond its definition.

The $`\bigcirc`-free fragment of St also has a place among the
inquisitive logics of {cite}`FergusonPuncochar2023`: sets of formulas that
contain intuitionistic logic and the instances of _split_ with a flat
antecedent, are closed under modus ponens and under the substitution of
flat formulas for atoms, do not contain $`\bot`, and have the disjunction
property.  The fragment is one: substituting flat formulas for atoms keeps
flat formulas flat, so that instances of the schemas go to instances, and
the disjunction property follows from Corollary 5.16 with Theorems 5.13
and 8.2.  It therefore lies
between the weakest and the strongest of them: InqIL, intuitionistic logic
with those instances of _split_, and InqB, inquisitive logic.  The
schematic fragments of InqIL and of InqB are both ML, as recorded there, so
the $`\bigcirc`-free case of Theorem 8.7 also follows from published
results.  This comparison is not mechanised.

For formulas with $`\bigcirc`, schematic validity has a Kripke semantics
on the finite constraint frames of Theorem 5.17, now with every valuation
that is hereditary.  PROVED.

{stmt}`schemValid_iff_frames`

*Theorem 8.8.*  If a set of schemas axiomatises the schematically valid
formulas over PLL, the schemas with $`\bigcirc` erased axiomatise ML over
intuitionistic propositional logic.  PROVED.

{stmt}`erase_axiomatises`

# Closure and core

A set of formulas that is not closed under substitution, such as the set of
valid formulas, lies between two logics that are.  Its _core_ is the largest
logic inside it: for St, the schematically valid formulas of Definition 8.6.
Its _closure_ is the least logic containing it: the formulas derivable in
PLL from substitution instances of its members.  The closure is also what an
axiomatisation of the set derives when the rule of substitution is added to
it.  The core is reached by removing every formula that has an invalid
instance, the closure by adding the instances.  Medvedev's logic is the
first of these, not the second, and for St the two are far apart.

*Definition 8.9.*  LC is the logic of {cite}`Dummett1959`: intuitionistic
propositional logic with the instances of

$$`(\varphi \twoheadrightarrow \psi) \lor (\psi \twoheadrightarrow \varphi)`

for $`\bigcirc`-free $`\varphi` and $`\psi`.  We write
$`\mathrm{nn}(\varphi)` for the formula obtained from $`\varphi` by
replacing each $`\bigcirc` by $`\lnot\lnot`.

{stmt}`SubstClosure.LC`

{stmt}`SubstClosure.Closure`

*Theorem 8.10* (The closure).  A formula $`\varphi` is in the closure of
St if and only if $`\mathrm{nn}(\varphi)` is in LC, and a
$`\bigcirc`-free formula if and only if it is in LC.  The closure is what St
derives when the rule of substitution is added.  PROVED.

{stmt}`SubstClosure.closure_iff_lc`

{stmt}`SubstClosure.closure_iff_lc_frag`

{stmt}`SubstClosure.derives_cax_iff_closure`

_Proof._  The instance

$$`((p \twoheadrightarrow q) \twoheadrightarrow r) \twoheadrightarrow ((q \twoheadrightarrow p) \twoheadrightarrow r) \twoheadrightarrow r`

of _linear_ is valid.  Put $`(p \twoheadrightarrow q) \lor (q \twoheadrightarrow p)`
for $`r`: both premises become theorems of intuitionistic logic, so the
closure contains Dummett's formula and, being closed under substitution,
all of LC.  In an instance of _bounded_ with atoms, put
$`\lnot\lnot\varphi \twoheadrightarrow \bigcirc\varphi` for the atom that
stands for the flat formula $`\alpha` and $`\varphi` for the one that
stands for $`C`: the premise becomes an identity,
so the closure contains $`\lnot\lnot\varphi \twoheadrightarrow \bigcirc\varphi`,
and St proves the converse (Proposition 3.4).  So in the closure
$`\bigcirc\varphi` and $`\lnot\lnot\varphi` are interchangeable, and
$`\varphi` is in it when $`\mathrm{nn}(\varphi)` is in LC.  Conversely,
$`\mathrm{nn}` maps the rules of PLL to derivable rules of intuitionistic
logic, and every substitution instance of every schema of St, whatever
formulas are put for its letters, to a theorem of LC: for _split_ and
_linear_ by a case distinction on Dummett's formula, for _orDist_ and
_delay_ on $`\lnot\alpha \lor \lnot\lnot\alpha`, which LC proves, and the
others in intuitionistic logic.  $`\square`

*Corollary 8.11.*  On $`\bigcirc`-free formulas,

$$`\mathrm{ML} \;\subsetneq\; \mathrm{St}_0 \;\subsetneq\; \mathrm{LC}`

where $`\mathrm{St}_0` is the set of valid $`\bigcirc`-free formulas; ML
is its core and LC its closure.  The instance of _linear_ in the proof
above is in $`\mathrm{St}_0` and not in ML, since its instance, Dummett's
formula, is not valid.  Dummett's formula is in LC and not in
$`\mathrm{St}_0`, which has the disjunction property.  PROVED.

{stmt}`SubstClosure.finiteProblem_valid`

{stmt}`SubstClosure.linear_valid_not_ML`

{stmt}`SubstClosure.dummett_closure_not_valid`

So the finite calculus St, with the rule of substitution added,
axiomatises LC, which has a finite axiomatisation and a decision procedure.
ML is reached from St only through a quantifier over all substitutions: a
formula is in ML when every one of its instances is valid.  That
definition is not an axiomatisation.  It enumerates the formulas outside
ML, not those in it.

# Axiomatisation and decision

Three questions about ML are kept apart here.

_A finite axiomatisation closed under substitution_, that is, by finitely
many schemas.  There is none, by the theorem of
{cite}`MaksimovaSkvortsovShehtman1979`.  By Theorem 8.8 the core of St has
none over PLL either.  The Lean statement takes the theorem on ML as a
hypothesis; that theorem is not mechanised.

{leanStmt schemValid_not_finitely_axiomatised}

_An axiomatisation of any kind_: a recursively enumerable set of axioms and
effective rules, closed under substitution or not, with side conditions or
without.  The theorems of such an axiomatisation form a recursively
enumerable set.  The complement of the core of St is recursively
enumerable: a formula is outside the core exactly if some instance is not
valid, and validity is decidable (Theorem 5.15).  PROVED.

{stmt}`not_schemValid_iff`

The complement of ML is recursively enumerable for the same reason, or
from its finite frames.  A set whose complement is recursively enumerable
is itself recursively enumerable only if it is decidable.  So ML has an
axiomatisation of this kind if and only if it is decidable, and the same
holds for the core of St.  This step is standard recursion theory and is
not mechanised.

_Decidability._  Two preprints of September 2026
{pcite}`Pawlowski2026 AlmeidaKnudstorp2026` prove that ML is undecidable,
the first that it is $`\Pi^0_1`-complete, by reducing the periodic tiling
problem to the complement of ML.  Both formalise the combinatorial part of
the proof in Lean: Almeida and Knudstorp in core Lean, with the
canonical-formula criterion for ML as a hypothesis, and a public repository
{pcite}`MedvedevLean2026` for Pawłowski's paper, with Mathlib and with the
periodic domino theorem among its hypotheses.  Neither preprint has been
peer reviewed.  We have joined the first formalisation to the ML of this
paper, in two steps.

The first step is the criterion itself, for our ML (Theorem 2.16 of
{cite}`AlmeidaKnudstorp2026`).  Let $`P` be a finite partial order with
least element $`r`, and $`D` a relation between upsets of $`P`.  Write
$`\mathrm{canon}(P, r, D)` for their canonical formula $`\alpha(P, D)`
(their Definition 2.7), over one atom $`p_a` for each subset $`a` of
$`P`, and $`\mathrm{Cover}(P, D)` for: some finite Medvedev frame carries
a partial map onto $`P` that is monotone with the back condition on its
domain, has as its domain the points whose cone image is principal, is
cofinal, and meets the closed domain condition for $`D`.  Then the
canonical formula is outside ML if and only if $`P` has a cover.  PROVED.

{stmt}`Undec.canon_criterion`

The proof works in the Medvedev frames directly.  A cover gives a
countermodel by the valuation that makes $`p_a` true at a point exactly
when the cone image of the point lies in $`a`; a countermodel gives a cover
by sending a point to $`q` exactly when the meet of the upsets forced there
is the principal upset of $`q`.  The preprint goes through the general
criterion of Bezhanishvili and Bezhanishvili for closed upsets of a frame,
and a normalisation to principal cones (its Theorem 3.3, Lemma 4.1 and
Corollary 4.2); neither is needed here.

The second step uses their Lean, which builds unchanged under our
toolchain.  Its Theorem 10.1 takes the criterion as a hypothesis; with the
criterion above in its place, and their Lemmas 6.1 and 7.1 and
Propositions 8.5 and 9.4, it holds for our ML: a finite set of tiles tiles
a torus if and only if, for some nonempty subset, the canonical formula of
the poset of that subset is not in ML.  PROVED, with the axioms
$`\{\mathsf{propext}, \mathsf{Classical.choice}, \mathsf{Quot.sound}\}`,
by a file that imports their code; their code carries no licence, so that
file is not yet part of our development, and the statement is not printed
here.

The periodic tiling problem is r.e.-complete
{pcite}`GurevichKoryakov1972`, and the map from tile sets to formulas is
computable.  So ML is undecidable, indeed $`\Pi^0_1`-complete, and by
Theorem 8.7 so is the core of St.  Neither the theorem of Gurevich and
Koryakov nor the computability of the map is mechanised, so the
undecidability is not a statement in Lean, and is OPEN in the sense of
this paper.  With the previous paragraph: ML and the core of St have no
axiomatisation of any effective kind, and can be given only by a
definition: by finite problems, by Medvedev frames, or as the core of St.
St and its closure LC remain finitely axiomatised and decidable.

# Supporting declarations

{lemmaTable fragmentComplete fragmentCompleteFor mendlerSchemes mendlerLinDerivable mendlerLinSound Examples.notValidLinModal schemValid_noFail schemValid_orDist finiteProblem_iff_kripke finiteProblem_iff_schematic schemValid_iff_finiteProblem instancesIffFiniteProblem schemValid_iff_frames erase_axiomatises SubstClosure.closure_iff_lc SubstClosure.closure_iff_lc_frag SubstClosure.derives_cax_iff_closure SubstClosure.closure_somehow_nn SubstClosure.finiteProblem_valid SubstClosure.linear_valid_not_ML SubstClosure.dummett_closure_not_valid schemValid_not_finitely_axiomatised not_schemValid_iff Undec.canon_criterion}
