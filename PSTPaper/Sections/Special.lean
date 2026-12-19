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

#doc (Manual) "Special Classes of Circuits" =>

St is the logic of all circuits.  This section collects what holds in
narrower classes: it mechanises the closing remarks of
{cite}`FairtloughMendler1997`, §7.2, and shows where the modality carries
information and where it does not.

# Constant circuits

A circuit is _constant_ if no signal changes in any of its executions.

{stmt}`Constant`

*Proposition 10.1.*  In a constant circuit $`\bigcirc M` is equivalent to
$`M`.  PROVED.

{stmt}`constant_somehow_iff`

{cite}`FairtloughMendler1997` state that the theory of all constant
circuits is Medvedev's logic of singleton problems, $`\mathrm{ML}_1`: the
logic of finite problems of Section 8 with one possible solution for each
atom.  They obtain it from the lattices
$`L_n = (\wp(\mathbb{B}^n), \supseteq)` with the empty set fallible and
with regular valuations, those in which an atom holds at a set exactly if
it holds at each of its singletons.

*Theorem 10.2.*  A formula is valid in all the lattices $`L_n` under
regular valuations if and only if it is in $`\mathrm{ML}_1`.  A formula is
valid in all constant circuits, under a reading, if and only if its
translation is in $`\mathrm{ML}_1`, where the translation deletes
$`\bigcirc`, writes an atom for each constant that says a signal is $`1`,
and the negation of that atom for a constant that says it is $`0`.
PROVED.

{leanStmt lattices_iff_singleton}

{stmt}`constantCircuits_iff_singleton`

{stmt}`constantCircuits_iff_singleton_pos`

The translation is needed.  Two constants $`a = 1` and $`a = 0` about one
signal are not independent atoms: their conjunction is refuted in every
constant circuit, and $`\lnot(p \land q)` is not in $`\mathrm{ML}_1`.
PROVED.

{stmt}`literal_reading_refuted`

The logic of singleton problems is not closed under substitution, and is
not ML: it contains $`\lnot\lnot p \twoheadrightarrow p` for atoms, and ML
does not.  ML consists of the formulas all of whose instances are in
$`\mathrm{ML}_1`, a theorem of {cite}`MiglioliEtAl1989` in the account of
{cite}`Mendler2000`.  PROVED.

{stmt}`dne_singleton`

{stmt}`dne_not_finiteProblem`

{stmt}`em_not_singleton`

{stmt}`finiteProblem_iff_schematic`

# Circuits with finitely many executions

*Proposition 10.3.*  In a circuit with finitely many executions, $`\bigcirc`
is eliminable: $`\bigcirc q` is equivalent to $`\lnot\lnot q` for atoms,
and every formula is equivalent to a $`\bigcirc`-free one, by one
translation for all such circuits.  PROVED.

{stmt}`somehow_atom_finite`

{stmt}`dnAtoms`

{stmt}`noCirc`

{stmt}`somehow_eliminable`

Finitely many executions stabilise within a common bound if each
stabilises.  The modality has content only where infinitely many
executions have no common bound.

# Unbounded delays

For a choice $`\pi` of final values, let $`\mathit{step}(\pi, n)` be the
execution in which every signal takes its final value at time $`n`, and
$`\mathit{Steps}(\pi)` the set of these executions.  Each stabilises, and
there is no common bound.

{stmt}`step`

{stmt}`Steps`

*Proposition 10.4.*  In a circuit that contains $`\mathit{Steps}(\pi)`,
for an atom $`p` that states a final value: the formula
$`\lnot\lnot p \twoheadrightarrow \bigcirc p` is not valid, and
$`\bigcirc p` is not equivalent to any $`\bigcirc`-free formula, in any
atoms.  PROVED.

{stmt}`notnot_somehow_fails`

{stmt}`somehow_not_definable`

So $`\bigcirc` is a new connective on circuits, and not an abbreviation.
By Theorem 8.2 the $`\bigcirc`-free theorems of St can be derived without
it; it cannot be defined away.

# A unit delay

Let the circuit have an input signal, named $`1`, and an output signal,
named $`0`, the output repeating the input one time unit later; and let
$`a` say that the input is stable at $`1` and $`b` that the output is.

{stmt}`unitDelay`

*Proposition 10.5.*  The unit delay satisfies
$`\bigcirc a \twoheadrightarrow \bigcirc b`, and it does not satisfy
$`(\bigcirc a \twoheadrightarrow \bigcirc b) \twoheadrightarrow \bigcirc(a \twoheadrightarrow b)`.
PROVED.

{stmt}`unitDelay_transition`

{stmt}`unitDelay_refutes`

A bound of $`\bigcirc(a \twoheadrightarrow b)` is a time after which
$`a` gives $`b` without delay, and the unit delay never reaches such a
time.  So the formula is not valid; Section 5 has this from the decision
procedure.

# When the modality is double negation

*Proposition 10.6.*  In a constraint model without fallible worlds in
which $`R_i \subseteq R_m`, $`\bigcirc\varphi` is equivalent to
$`\lnot\lnot\varphi`.  PROVED.

{stmt}`somehow_iff_notnot`

In the circuit models $`R_m` is the passage of time alone, and $`R_i` also
allows the set of executions to shrink.  The difference between the two
relations is the difference between $`\bigcirc` and $`\lnot\lnot`: by
Proposition 3.4, $`\bigcirc\varphi` implies $`\lnot\lnot\varphi` in St,
and the schema _bounded_ says how far the converse holds.

# Supporting declarations

{lemmaTable constant_somehow_iff constant_force_iff lattices_iff_singleton constantCircuits_iff_singleton constantCircuits_iff_singleton_pos literal_reading_refuted dne_singleton dne_not_finiteProblem em_not_singleton kp_finiteProblem somehow_atom_finite somehow_finite somehow_eliminable notnot_somehow_finite notnot_somehow_fails somehow_not_definable somehow_proper unitDelay_transition unitDelay_refutes somehow_iff_notnot}
