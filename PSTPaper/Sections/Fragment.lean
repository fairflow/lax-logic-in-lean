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
part of the fragment that is closed under substitution is Medvedev's logic of
finite problems.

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
standard part in the terms of {cite}`Mendler2000`.  The schemas _noFail_
and _orDist_, which carry no side condition, belong to it.  PROVED.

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
equivalence).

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

By the theorem of {cite}`MaksimovaSkvortsovShehtman1979`, ML has no finite
axiomatisation by schemas.  So the schematically valid formulas have none
over PLL.  St is a finite calculus because its schemas carry side
conditions: the largest logic inside it that is closed under substitution
has no finite axiomatisation by schemas.  The Lean statement takes the
theorem on ML as a hypothesis; that theorem is not mechanised.

{leanStmt schemValid_not_finitely_axiomatised}

A formula fails to be schematically valid exactly if some instance is not
valid, and validity of an instance is decidable; so the complement is
recursively enumerable.  Whether schematic validity is decidable is OPEN.
For $`\bigcirc`-free formulas the question is the decidability of ML.  Two
preprints of September 2026 {pcite}`Pawlowski2026 AlmeidaKnudstorp2026`
claim that ML is undecidable; neither has been peer reviewed, and we have
not examined their proofs.  If the claim holds, schematic validity is
undecidable, by Theorem 8.7, while validity is decidable (Theorem 5.15).

{stmt}`not_schemValid_iff`

# Supporting declarations

{lemmaTable fragmentComplete fragmentCompleteFor mendlerSchemes mendlerLinDerivable mendlerLinSound Examples.notValidLinModal schemValid_noFail schemValid_orDist finiteProblem_iff_kripke finiteProblem_iff_schematic schemValid_iff_finiteProblem instancesIffFiniteProblem schemValid_iff_frames erase_axiomatises schemValid_not_finitely_axiomatised not_schemValid_iff}
