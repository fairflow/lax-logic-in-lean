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

#doc (Manual) "Propositional Stabilisation Theory" =>

The formulas are those of PLL.  This section fixes their interpretation over
the executions of a circuit, in two forms: by stabilisation bounds, after
{cite}`Mendler2000`, and by the constraint models of circuits of
{cite}`FairtloughMendler1997`, §7.2.  The two agree (Theorem 2.7), a fact
stated without proof in the earlier paper.

# Formulas, executions, readings

*Definition 2.1.*  The _formulas_ are built from propositional constants
$`p, q, r, \ldots` and $`\bot` by $`\land`, $`\lor`, $`\twoheadrightarrow`
(implication) and the modality $`\bigcirc`.  We write $`\lnot\varphi` for
$`\varphi \twoheadrightarrow \bot` and $`\top` for $`\bot \twoheadrightarrow \bot`.
$`\mathrm{At}(\varphi)` is the list of the constants of $`\varphi`.  A formula
is _$`\bigcirc`-free_ if $`\bigcirc` does not occur in it, _$`\lor`-free_ if
$`\lor` does not occur in it, and _flat_ if it is both.

*Definition 2.2.*  Let $`S` be a set, of _signals_.  An _execution_ (a
waveform, or timing diagram) is a function
$`V : S \to \mathbb{N} \to \mathbb{B}`; $`V(a, t)` is the value of the signal
$`a` at time $`t`.  The _shift_ of $`V` by $`d` is the execution $`V^{d}` with

{clauses}`Clauses.shift_apply`

A set $`C` of executions is _time-invariant_ if $`V^{d} \in C` for all
$`V \in C` and all $`d`.  A _circuit_ is a time-invariant set of executions:
its possible behaviours.  A _reading_ is a function $`\mathit{lit}` from the
propositional constants to $`S \times \mathbb{B}`.  It reads the constant
$`q` as the atomic statement that the signal $`\pi_1(\mathit{lit}(q))` is
stable at the value $`\pi_2(\mathit{lit}(q))`, where $`\pi_1` and $`\pi_2`
are the two projections.

In {cite}`FairtloughMendler1997` and {cite}`Mendler2000` the propositional
constants are themselves the statements $`a = 1` and $`a = 0`, for signals
$`a`: there the reading is fixed, and no two constants are read alike.  We
keep the reading as a parameter.  Validity under all readings is the logic
axiomatised in Sections 3 to 5; the theory of one reading is obtained from it
in Section 7.

*Definition 2.3* (Stabilisation bounds).  Every formula $`\varphi` has a set
$`|\varphi|` of _bounds_, where $`\mathbf{1}` is a set with one element:

{stmt}`LSol`

That the bound $`c \in |\varphi|` _serves_ $`\varphi` in the execution $`V`
under the reading $`\mathit{lit}`, written
$`V \models_{\mathit{lit}} c : \varphi`, is defined by recursion on
$`\varphi`:

{clauses}`Clauses.solves_prop Clauses.solves_bot Clauses.solves_and Clauses.solves_inl Clauses.solves_inr Clauses.solves_imp Clauses.solves_circ`

A constant holds of an execution when its signal has its value at all times.
A bound of an implication is a function on bounds, which must serve at every
later time.  A bound $`(t, c)` of $`\bigcirc\varphi` is a delay $`t` together
with a bound of $`\varphi` that serves after it.

*Definition 2.4* (Validity).  A formula is _valid under the reading_
$`\mathit{lit}` if one bound serves it in every execution, and _valid_ if it
is valid under every reading, whatever the set of signals:

{stmt}`ValidFor`

{stmt}`UnboundedValid`

The order of the quantifiers is the point of the definition: the bound is
chosen before the execution.  For Mendler's reading, the formulas valid under
it are his theory PST {pcite}`Mendler2000`.

*Lemma 2.5* (Time invariance).  A bound that serves in $`V` serves in every
shift of $`V`.  PROVED.

{stmt}`lsolves_shift`

{leanStmt lsolves_shift}

# Circuits as constraint models

A constraint model {pcite}`FairtloughMendler1997` has a set of worlds with
two preorders $`R_m \subseteq R_i`, a set $`F` of fallible worlds that is
closed upwards along $`R_i`, and a valuation that is hereditary along
$`R_i` and makes every constant true at a fallible world.  Forcing is
intuitionistic along $`R_i` for $`\land`, $`\lor` and $`\twoheadrightarrow`;
$`\bot` is forced exactly at the fallible worlds; and $`w \Vdash \bigcirc\varphi`
when every $`R_i`-successor of $`w` has an $`R_m`-successor that forces
$`\varphi`.  PLL is sound and complete for these models
({ncite}`FairtloughMendler1997`, Theorems 3.3 and 4.4).

*Definition 2.6* ({ncite}`FairtloughMendler1997`, §7.2).  Let $`C` be a set of
executions and $`\mathit{lit}` a reading.  The constraint model
$`\mathcal{M}_{\mathit{lit}}(C)` has

* as worlds the pairs $`(D, s)` of a time-invariant set $`D \subseteq C` and
  a time $`s`;
* $`(D, s) \mathrel{R_i} (E, t)` when $`E \subseteq D` and $`s \le t`;
* $`(D, s) \mathrel{R_m} (E, t)` when $`E = D` and $`s \le t`;
* the constant $`q` true at $`(D, s)` when
  $`V(\pi_1(\mathit{lit}(q)), x) = \pi_2(\mathit{lit}(q))` for all
  $`V \in D` and all $`x \ge s`;
* as fallible worlds the pairs $`(\emptyset, s)`.

We write $`\mathcal{M}, w \Vdash \varphi` for forcing at the world $`w` of
the model $`\mathcal{M}`, and $`C \models_{\mathit{lit}} \varphi` when
$`\varphi` is forced at every world of $`\mathcal{M}_{\mathit{lit}}(C)`:

{stmt}`CircuitValid`

A world $`(D, s)` is a state of knowledge: the behaviours still possible, and
the time that has passed.  Along $`R_i` knowledge grows in both respects;
along $`R_m` only time passes.

*Theorem 2.7* (Forcing and bounds).  A world $`w = (D, s)` forces $`\varphi`
exactly when one bound serves $`\varphi` in every execution of $`D`, shifted
by $`s`.  PROVED.

{stmt}`circuit_force_iff`

{leanStmt circuit_force_iff}

_Proof._  By induction on $`\varphi`.  For an implication
$`\varphi \twoheadrightarrow \psi` forced at $`(D, s)`, and a bound $`c` of
$`\varphi`, let $`D_c` be the set of the executions $`V \in D` such that
$`c` serves $`\varphi` in $`V^{s}`.  By Lemma 2.5 it is time-invariant, so
$`(D_c, s)` is a world above $`(D, s)`; it forces $`\varphi` by the induction
hypothesis, hence $`\psi`, and the induction hypothesis gives one bound
$`f(c)` of $`\psi` for all of $`D_c`.  The function $`f`, chosen by the axiom
of choice, is the bound of the implication.  For $`\bigcirc\varphi`, the
$`R_m`-successors of $`(D, s)` are the worlds $`(D, t)` with $`t \ge s`, and
$`t - s` is the delay.  $`\square`

*Corollary 2.8.*  For a circuit, validity in its model is the existence of
one bound for all its executions; and a formula is valid exactly when it is
valid in the model of every set of executions under every reading.  PROVED.

{stmt}`circuitValid_iff`

{leanStmt circuitValid_iff}

{stmt}`unboundedValid_iff`

{leanStmt unboundedValid_iff}

So the logic of this paper is the logic of the class of all circuit models,
a class of constraint models.  The equivalence of Theorem 2.7 is announced in
{cite}`FairtloughMendler1997`, §7.2, as a fact that can be shown; the
realisability reading it gives is the starting point of {cite}`Mendler2000`.

*Lemma 2.9.*  In a circuit model, $`\bigcirc\varphi` is forced at a world when
$`\varphi` is forced at the same set of executions at some later time.
PROVED.

{stmt}`somehow_iff`

{leanStmt somehow_iff}

# Bounded transitions

For a constant $`q`, an execution $`V` and a time $`t`, write
$`q^{\sharp}_{\mathit{lit}}(V, t)` for the statement that the signal of
$`q` has the value of $`q` from time $`t` on:

{stmt}`Stable`

The next two results are Propositions 7.4 and 7.5 of
{cite}`FairtloughMendler1997`; the proof of the second is omitted there.
The formula $`p \twoheadrightarrow \bigcirc q` states a bounded transition:
there is a delay $`d` such that, in every execution, whenever $`p` has
become stable, $`q` is stable $`d` later.  An implication between two such
formulas is served by a function from delays to delays.  Both PROVED.

*Proposition 2.10.*

{stmt}`prop_7_4`

{leanStmt prop_7_4}

*Proposition 2.11.*

{stmt}`prop_7_5`

{leanStmt prop_7_5}

For a single constant the two modalities of the logic separate bounded from
unbounded stabilisation: $`\bigcirc q` says that $`q` is stable from one time
on in all executions at once, and $`\lnot\lnot q` that every execution
reaches a time from which $`q` is stable.  PROVED.

{stmt}`somehow_atom_iff`

{stmt}`notnot_atom_iff`

# Substitution

The constants are statements about one execution at a time, and compound
formulas are not.  So validity is not closed under substitution.  Write
$`\varphi[\sigma]` for the result of substituting the formulas $`\sigma(a)`
for the constants $`a` of $`\varphi`, and $`\models^{\ast} \varphi` when every
substitution instance of $`\varphi` is valid:

{stmt}`SchemValid`

*Proposition 2.12.*  Validity is closed under the substitution of flat
formulas.  It is not closed under substitution: the formula
$`(p \twoheadrightarrow q \lor r) \twoheadrightarrow (p \twoheadrightarrow q) \lor (p \twoheadrightarrow r)`
is valid and has an instance that is not; and substituting a formula with
$`\bigcirc` for the constant $`q` of the valid formula
$`((\lnot\lnot p \twoheadrightarrow \bigcirc p) \twoheadrightarrow q) \twoheadrightarrow q`
gives a formula that is not valid.  PROVED.

{stmt}`unboundedValid_subst`

{leanStmt unboundedValid_subst}

{stmt}`not_substitution_closed`

{leanStmt not_substitution_closed}

{stmt}`not_somehow_substitution`

{leanStmt not_somehow_substitution}

This is why the axiom schemas of Section 3 carry conditions on the shape of
the formulas that may be substituted in them.  Two logics closed under
substitution are determined by St, the largest inside it and the least
containing it; they are the subject of Section 8.

# Supporting declarations

{lemmaTable TimeInvariant Constant validForIffCircuits circuit_not_somehow_false circuit_somehow_or}

The last two rows say that the schemas $`\lnot\bigcirc\bot` and
$`\bigcirc(\varphi \lor \psi) \twoheadrightarrow \bigcirc\varphi \lor \bigcirc\psi`
hold in every circuit model, as noted in {cite}`FairtloughMendler1997`,
§7.2.
