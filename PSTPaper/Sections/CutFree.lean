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

#doc (Manual) "A Sequent Calculus without Cut" =>

{cite}`FairtloughMendler1997` give PLL a sequent calculus in which cut is
admissible (their Theorem 2.6).  St is PLL with axiom schemas, and a
derivation in St may use instances of the schemas that have nothing to do
with the formula derived.  This section turns each schema into a rule whose
formulas are drawn from a finite set computed from the end sequent.  We do
this first for the $`\bigcirc`-free fragment, the logic
$`\mathrm{IPC}+\mathsf{I}` of Definition 8.1, which by Theorem 8.2 has the
$`\bigcirc`-free theorems of St, and then for St.  Both calculi are sound
and complete; cut is admissible in them; every formula of a derivation lies
in a finite set determined by the end sequent; and derivability is
decidable.

# Sequents and the disjunctive normal form

A _sequent_ $`\Gamma \Rightarrow C` has a list $`\Gamma` of formulas on the
left and one formula on the right.  The rules for the schemas take a
formula with $`\lor` in the context apart by a normal form that follows
Definition 5.1 without its padding: a formula without $`\lor` is its own
normal form.

*Definition 6.1.*  The _disjunctive normal form_ $`\mathit{dnf}(\varphi)`
of a formula is the following list of formulas, read as their disjunction,
where $`\mathit{orFreeB}(\varphi) = 1` says that $`\lor` does not occur in
$`\varphi`.

{stmt}`CutFree.dnf`

{stmt}`CutFree.choicesC`

Its members are $`\lor`-free, and in St, from any hypotheses, a formula
yields the disjunction of its normal form and is yielded by each member.
PROVED.

{stmt}`CutFree.dnf_orFree`

{stmt}`CutFreeO.dnf_equivO`

For flat $`A`, $`B`, $`B'` the normal form of
$`A \twoheadrightarrow B \lor B'` is the list of
$`A \twoheadrightarrow B` and $`A \twoheadrightarrow B'`: a rule that
replaces a formula by the members of its normal form, one in each premise,
contains the schema _split_.

# The fragment without the modality

*Definition 6.2.*  The calculus G has the following rules.  They carry a
fixed list $`K` of flat formulas, the _comparison set_.  A left rule keeps
its principal formula in its premises, so that contraction is built in.

$$`\Gamma \Rightarrow p \quad (p \in \Gamma)
\qquad\qquad
\Gamma \Rightarrow C \quad (\bot \in \Gamma)`

$$`\frac{A, B, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;(A \land B \in \Gamma)
\qquad
\frac{\Gamma \Rightarrow A \quad \Gamma \Rightarrow B}{\Gamma \Rightarrow A \land B}
\qquad
\frac{A, \Gamma \Rightarrow C \quad B, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;(A \lor B \in \Gamma)`

$$`\frac{\Gamma \Rightarrow A}{\Gamma \Rightarrow A \lor B}
\qquad
\frac{\Gamma \Rightarrow B}{\Gamma \Rightarrow A \lor B}
\qquad
\frac{A, \Gamma \Rightarrow B}{\Gamma \Rightarrow A \twoheadrightarrow B}
\qquad
\frac{\Gamma \Rightarrow A \quad B, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;(A \twoheadrightarrow B \in \Gamma)`

$$`\frac{\alpha_1, \Gamma \Rightarrow C \quad \cdots \quad \alpha_n, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;\mathit{Split}
\qquad\qquad
\frac{\alpha \twoheadrightarrow \beta, \Gamma \Rightarrow C \quad \beta \twoheadrightarrow \alpha, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;\mathit{Lin}`

In _Split_ some $`\gamma \in \Gamma` contains $`\lor` and not
$`\bigcirc`, and $`\mathit{dnf}(\gamma)` is the list
$`\alpha_1, \ldots, \alpha_n`.  In _Lin_ the formulas $`\alpha` and
$`\beta` are members of $`K`, and $`\alpha`, $`\beta`, $`C` are flat.
There is no cut rule.  The first nine rules are those of the intuitionistic
sequent calculus G3ip, with the principal formula kept; _Split_ is the
schema _split_ together with the intuitionistic laws that move $`\lor`
outwards, and _Lin_ is the schema _linear_ as a rule.  We write
$`G(\Gamma, C)` when $`\Gamma \Rightarrow C` has a derivation whose
comparison set $`\mathit{linSet}(\Gamma, C)` is computed from the end
sequent: the flat formulas among the subformulas of the end sequent and of
the normal forms of its subformulas that contain $`\lor`.

{stmt}`CutFree.G`

*Theorem 6.3.*  On $`\bigcirc`-free sequents G is sound and complete for
$`\mathrm{IPC}+\mathsf{I}`, and so, by Theorem 8.2, for St; cut is
admissible; every formula of a derivation of $`\Gamma \Rightarrow C` lies
in a finite set $`\mathit{cl}(\Gamma, C)`; and G is decided by a Boolean
function, by a proof that does not use the axiom of choice.  PROVED.

{stmt}`CutFree.C1`

{leanStmt CutFree.c1}

{stmt}`CutFree.C2`

{leanStmt CutFree.c2}

{stmt}`CutFree.C3`

{leanStmt CutFree.c3}

{stmt}`CutFree.C4`

{leanStmt CutFree.c4}

{stmt}`CutFree.C5`

{leanStmt CutFreeO.DecideG.c5}

Here $`\mathit{Within}(P, d)` says that every formula of every sequent of
the derivation $`d` satisfies $`P`, and $`\mathit{cl}(\Gamma, C)` consists
of the subformulas of the end sequent, the subformulas of the normal forms
of those of its subformulas that contain $`\lor`, and the implications
$`\alpha \twoheadrightarrow \beta` between members of
$`\mathit{linSet}(\Gamma, C)`.

_Proof._  Soundness: _Split_ is sound because a $`\bigcirc`-free formula
yields the disjunction of its normal form in $`\mathrm{IPC}+\mathsf{I}`,
and _Lin_ is an instance of _linear_.  Completeness is shown in three
stages.  The left stage applies _Split_ to every formula of the context
that contains $`\lor`.  The right stage decomposes the goal: by the rules
for $`\land` and $`\twoheadrightarrow`, and for $`\lor` by the disjunct
that the disjunction property of flat contexts provides.  The flat stage
treats a sequent $`F \Rightarrow C` with $`F` and $`C` flat: _Lin_ is
applied to every pair of subformulas of the sequent, and at each leaf the
implications added order those subformulas totally.  A chain whose levels
are the subformulas, ordered by derivable implication, then shows that the
leaf is derivable in intuitionistic logic, and cut elimination for the
sequent calculus of PLL gives a derivation without cut, which is a
derivation of G.  Cut: a derivation of $`\Gamma \Rightarrow A` and one of
$`A, \Gamma \Rightarrow C` give derivations in $`\mathrm{IPC}+\mathsf{I}`
by soundness, these give one of $`\Gamma \Rightarrow C` there, and
completeness gives a derivation in G; so cut is admissible by a semantic
argument, not by a reduction of cuts.  The closure: by induction on
derivations, the premises of a rule whose conclusion lies in
$`\mathit{cl}(\Gamma, C)` lie in it.  The decision: backward search for
derivations up to a depth, which is sound and complete for G, and which
stops growing on the sequents inside $`\mathit{cl}(\Gamma, C)` after as
many steps as there are such sequents.  $`\square`

The bound of the search is exponential in the size of
$`\mathit{cl}(\Gamma, C)`: the decision shows that G is decidable, and is
not meant to be run.  In practice G is decided by the frames, through the
decision of Theorem 5.19 applied to the formula
$`\gamma_1 \twoheadrightarrow \cdots \twoheadrightarrow \gamma_n \twoheadrightarrow C`.
PROVED.

{stmt}`CutFree.impChain`

{stmt}`CutFree.decides`

# The calculus for St

*Definition 6.4.*  The calculus H has the rules of G for $`\land`, $`\lor`
and $`\twoheadrightarrow`, the following rules for $`\bigcirc`, and the
rules _Split_, _Lin_, _Delay_, _Bounded_ and _NoFail_.  It carries two
fixed lists, a comparison set $`K` of flat formulas and a _bound set_
$`K'`.

$$`\frac{\Gamma \Rightarrow A}{\Gamma \Rightarrow \bigcirc A}
\qquad
\frac{A, \Gamma \Rightarrow \bigcirc B}{\Gamma \Rightarrow \bigcirc B}\;(\bigcirc A \in \Gamma)
\qquad
\frac{\Gamma \Rightarrow \bigcirc\alpha}{\Gamma \Rightarrow \bigcirc D}\;(\alpha \in \mathit{dnf}(D))`

$$`\frac{\alpha_1, \Gamma \Rightarrow C \quad \cdots \quad \alpha_n, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;\mathit{Split}
\qquad\qquad
\frac{\alpha \twoheadrightarrow \beta, \Gamma \Rightarrow C \quad \beta \twoheadrightarrow \alpha, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;\mathit{Lin}`

$$`\frac{\bigcirc\alpha \twoheadrightarrow \bigcirc\beta, \Gamma \Rightarrow C \quad (\bigcirc\alpha \twoheadrightarrow \bigcirc\beta) \twoheadrightarrow \bigcirc\alpha, \Gamma \Rightarrow C}{\Gamma \Rightarrow C}\;\mathit{Delay}`

$$`\frac{\lnot\lnot c \twoheadrightarrow \bigcirc c, \Gamma \Rightarrow \alpha}{\Gamma \Rightarrow \alpha}\;\mathit{Bounded}
\qquad\qquad
\frac{\Gamma \Rightarrow \bigcirc\bot}{\Gamma \Rightarrow C}\;\mathit{NoFail}`

In the third rule for $`\bigcirc`, $`D` contains $`\lor`.  In _Split_ some
$`\gamma \in \Gamma` contains $`\lor`, with $`\bigcirc` or without, and
$`\mathit{dnf}(\gamma)` is the list $`\alpha_1, \ldots, \alpha_n`.  In
_Lin_ and _Delay_ the formulas $`\alpha` and $`\beta` are flat members of
$`K`, and $`C` is $`\lor`-free.  In _Bounded_, $`c` is an $`\lor`-free
member of $`K'` and $`\alpha` is flat.  There is no cut rule.  The rules
for $`\land`, $`\lor`, $`\twoheadrightarrow` and the first two rules for
$`\bigcirc` are the sequent calculus of PLL of
{cite}`FairtloughMendler1997`, with the principal formula of a left rule
kept.  The third rule for $`\bigcirc` puts $`\lor` under $`\bigcirc`: in St
a formula $`\bigcirc D` is equivalent to the disjunction of the
$`\bigcirc\alpha` for $`\alpha \in \mathit{dnf}(D)`.  _Split_, _Lin_, _Delay_, _Bounded_ and
_NoFail_ are the schemas _split_ (with _orDist_, through the normal form),
_linear_, _delay_, _bounded_ and _noFail_, as rules; _NoFail_ is the left
rule for $`\twoheadrightarrow` applied to $`\lnot\bigcirc\bot`, with its
trivial premise left out.  The schema _wait_ needs no rule, being derivable
from _bounded_ (Section 3).

We write $`H(\Gamma, C)` when $`\Gamma \Rightarrow C` has a derivation with
the sets computed from the end sequent.  The comparison set
$`\mathit{compSet}(\Gamma, C)` consists of the subformulas of
$`\mathit{nn}(\varphi)` for the $`\lor`-free formulas $`\varphi` among the
subformulas of the end sequent and of the normal forms of its subformulas,
where $`\mathit{nn}` writes $`\bigcirc` as double negation; and of $`p`,
$`\lnot p` and $`\bot` for the atoms $`p` of those formulas.  The bound set
$`\mathit{boundSet}(\Gamma, C)` consists of the formulas $`c` for which
$`\bigcirc c` is one of those $`\lor`-free formulas, and of the members of
the comparison set.

{stmt}`nn`

{stmt}`CutFreeO.H`

*Theorem 6.5.*  H is sound and complete for St; cut is admissible; every
formula of a derivation of $`\Gamma \Rightarrow C` lies in a finite set
$`\mathit{clO}(\Gamma, C)`; and H is decided by a Boolean function, by a
proof that does not use the axiom of choice.  PROVED.

{stmt}`CutFreeO.D1`

{leanStmt CutFreeO.d1}

{stmt}`CutFreeO.D2`

{leanStmt CutFreeO.d2_of_oleaf}

{leanStmt CutFreeO.oleaf}

{stmt}`CutFreeO.D3`

{leanStmt CutFreeO.d3_of_oleaf}

{stmt}`CutFreeO.D4`

{leanStmt CutFreeO.d4}

{stmt}`CutFreeO.D5`

{leanStmt CutFreeO.Decide.d5}

The set $`\mathit{clO}(\Gamma, C)` consists of the formulas of
$`\mathit{cl}(\Gamma, C)` other than the comparisons, $`\bigcirc\bot` and
$`\bot`, the comparison set, the formulas that _Lin_ and _Delay_ introduce
for pairs of its members, and $`\lnot\lnot c \twoheadrightarrow \bigcirc c`,
$`\lnot\lnot c`, $`\lnot c`, $`\bigcirc c` for the members $`c` of the bound
set.  $`\mathit{OLeaf}` is the completeness of H for the sequents
$`F \Rightarrow \bigcirc D` in which $`F` and $`D` are $`\lor`-free, the
leaves of the proof below.

_Proof._  Soundness: each rule is a derived rule of St, _Split_ and the
third rule for $`\bigcirc` because a formula and the disjunction of its
normal form are equivalent in St, the other rules for the schemas because
they are instances of the schemas.

Completeness.  The left and right stages of the proof of Theorem 6.3 bring
a sequent derivable in St to leaves $`F \Rightarrow C` with $`F`
$`\lor`-free, now using the third rule for $`\bigcirc` on a goal
$`\bigcirc D` in which $`D` contains $`\lor`, by the disjunction property
of St.  If $`C` is an atom or $`\bot`, _Bounded_ is applied to the bodies
of the subformulas $`\bigcirc c` of $`F`, and _Lin_ to the pairs of
subformulas of the images of the sequent under $`\mathit{nn}`; at each
leaf a chain, as in Theorem 6.3, shows that the leaf, with the formulas
these rules add, is derivable in PLL from $`\lnot\bigcirc\bot`, since on frames without waiting worlds a formula and
its image under $`\mathit{nn}` are true at the same worlds; cut elimination
for PLL then gives a derivation without cut, which is one of H once the
left rule on $`\lnot\bigcirc\bot` is read as _NoFail_.  If $`C` is
$`\bigcirc D`, a frame is built from H itself.  Its nodes are the
saturated sequents above the leaf: sequents $`N \Rightarrow \delta`, with
$`N` inside the closure, that are not derivable and become derivable when
any further formula of the closure is added to $`N`.  A node is running
when $`\delta` is flat and waiting when $`\delta` is $`\bigcirc B`.  _Lin_
in the leaf makes the flat theories of the nodes a chain, _Delay_ in the
leaf, on pairs of atoms of the comparison set or an atom and $`\bot`,
provides the waiting nodes, and _Bounded_ and _NoFail_ relate
$`\bigcirc` to double negation at the running nodes.  A truth lemma shows
that the leaf fails at its node of this frame if it is not derivable in H.
A leaf derivable in St is true in every frame (by Theorem 4.7,
Corollary 2.8 and Corollary 5.12), and so it is derivable in H.

Cut: as for Theorem 6.3, by soundness, the closure of St under cut, and
completeness.  The closure and the decision: as for Theorem 6.3, with
$`\mathit{clO}(\Gamma, C)` for $`\mathit{cl}(\Gamma, C)`.  $`\square`

The proof applies _Lin_ and _Delay_ only in the leaf at which the frame
is built, and _Delay_ only to pairs of atoms of the comparison set, or an
atom and $`\bot`.  Whether the calculus with _Delay_ restricted in this way
is complete is OPEN: the proof suggests that it is, and has not been
adapted to it.  As for G, the bound of
the decision is exponential in the size of $`\mathit{clO}(\Gamma, C)`, and
the decision shows decidability only.

Cut on a flat formula is also eliminable by a reduction of cuts, for any
fixed sets.  We write $`\mathsf{Der}(K, K', \Gamma, C)` for the
derivations of $`\Gamma \Rightarrow C` in H with the sets $`K` and $`K'`.

*Proposition 6.6* (Flat cut).  For fixed sets, if $`\alpha` is flat and
$`\Gamma \Rightarrow \alpha` and $`\alpha, \Gamma \Rightarrow C` are
derivable, so is $`\Gamma \Rightarrow C`.  PROVED.

{stmt}`CutFreeO.FlatCut.flat_cut`

_Proof._  By induction on $`\alpha` and, inside it, on the derivation that
uses $`\alpha`.  A principal $`\alpha` is met only by the axioms and the
left rules for $`\land` and $`\twoheadrightarrow`, and there the derivation
of $`\Gamma \Rightarrow \alpha` is inverted; the inversions pass _Lin_,
_Delay_ and _Bounded_ because the parts of a flat goal are flat.
$`\square`

The proof uses no choice.  It is the tool by which the properties of
saturated sequents are read off in the completeness proof.

# Supporting declarations

{lemmaTable CutFree.dnf CutFree.choicesC CutFree.dnf_orFree CutFreeO.dnf_equivO CutFree.c1 CutFree.c2 CutFree.c3 CutFree.c4 CutFreeO.DecideG.c5 CutFreeO.DecideG.decG_iff CutFree.impChain CutFree.decides nn CutFreeO.d1 CutFreeO.d2_of_oleaf CutFreeO.oleaf CutFreeO.d3_of_oleaf CutFreeO.d4 CutFreeO.Decide.d5 CutFreeO.FlatCut.flat_cut}
