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

#doc (Manual) "Soundness" =>

Soundness is proved in the circuit models.  Fix a set $`S` of signals and a
reading $`\mathit{lit}`, and let $`\mathcal{U}_{\mathit{lit}}` be the model
$`\mathcal{M}_{\mathit{lit}}(\mathsf{all})` of the set of all executions.
Every circuit model for $`\mathit{lit}` consists of worlds of
$`\mathcal{U}_{\mathit{lit}}`, with the worlds above them, so by Corollary 2.8
a formula is valid exactly when it is forced at every world of every
$`\mathcal{U}_{\mathit{lit}}`.

# One execution, and unions

*Definition 4.1.*  The _orbit_ of an execution $`V` is the set
$`\mathrm{orb}(V) = \{V^{d} \mid d \in \mathbb{N}\}` of its shifts, the
least circuit that contains $`V`.

A time-invariant subset of an orbit is empty or is the orbit of a shift.  So
the worlds above a world $`(\mathrm{orb}(V), t)` form a chain, apart from
the fallible ones: in one execution, knowledge grows only as time passes.
Three properties of the worlds of an orbit follow.  They hold for all
formulas.  PROVED.

*Lemma 4.2* (One execution).

{stmt}`orb_linear`

{stmt}`orb_std`

The schemas _split_, _linear_ and _bounded_ transfer these properties from
single executions to circuits.  The transfer rests on two closure
properties, which are where the restrictions on the schemas come from.

*Lemma 4.3* (Unions).  An $`\lor`-free formula forced at two worlds is forced
at every world whose executions lie in their union and whose time is not
earlier than theirs.  PROVED.

{stmt}`force_union`

{leanStmt force_union}

_Proof._  By induction on the formula.  For $`\bigcirc\varphi` the two delays
are replaced by the larger; for an implication a world above the union is
split into its parts above the two given worlds.  $`\square`

A disjunction is not closed under unions: $`p \lor q` may hold of two
circuits because $`p` holds in one and $`q` in the other.

*Lemma 4.4* (Orbits).  A flat formula that is forced at every orbit inside a
world, at every later time, is forced at the world.  PROVED.

{stmt}`flat_of_orbits`

{leanStmt flat_of_orbits}

A formula with $`\bigcirc` need not have this property: $`\bigcirc p` holds
in each orbit when every execution stabilises, with a delay of its own.  For
$`\lor`-free formulas with $`\bigcirc` there is the following weaker form,
which is the semantic content of the derived schema _wait_.

*Lemma 4.5.*  An $`\lor`-free formula that is forced at a world after some
delay, and at every orbit inside it without delay, is forced at the world.
PROVED.

{stmt}`force_collapse`

# Sequences of executions

The schema _delay_ needs an argument of a different kind.  For a sequence
$`V_0, V_1, \ldots` of executions and a set $`I` of indices, let
$`\mathit{shiftsOf}(V, I)` be the circuit of all shifts of the executions
$`V_n`, $`n \in I`.

*Lemma 4.6* (Dichotomy).  Let $`\alpha`, $`\beta` be flat.  Every sequence of
executions has an infinite subsequence whose circuit forces
$`\bigcirc\alpha \twoheadrightarrow \bigcirc\beta` at all times, or forces
$`(\bigcirc\alpha \twoheadrightarrow \bigcirc\beta) \twoheadrightarrow \bigcirc\alpha`
at all times.  PROVED.

{stmt}`delay_dichotomy`

{leanStmt delay_dichotomy}

_Proof._  Say that $`V_n` has delay at most $`B` if, whenever $`\alpha` is
forced at $`(\mathrm{orb}(V_n), t)`, $`\beta` is forced at
$`(\mathrm{orb}(V_n), t + B)`.  If for some $`B` infinitely many $`V_n` have
delay at most $`B`, they are the subsequence, and $`B` is the bound that
$`\bigcirc\alpha \twoheadrightarrow \bigcirc\beta` asks for.  Otherwise each
$`B` is the delay of only finitely many $`V_n`; let $`I` be the set of the
$`n` such that $`V_n` does not have delay $`0`, which is infinite.  Suppose
a world inside this circuit forces
$`\bigcirc\alpha \twoheadrightarrow \bigcirc\beta`, with a bound $`B` for the
part of it in which $`\alpha` holds already.  Its executions come from the
finitely many $`V_n` of delay at most $`B`, or else have $`\alpha` already;
and each of those finitely many reaches $`\alpha` at some time, since it
does not have delay $`0`.  The largest of these times is a bound for
$`\bigcirc\alpha`.  $`\square`

The second fact is that a failure of an $`\lor`-free formula is witnessed on
the circuit of a sequence, and that the sequence may be thinned to any
subsequence that the argument needs (`fails_on_sequence` in the
mechanisation).  The proof is by induction on the formula; the case of
$`\bigcirc\varphi` chooses, for each $`n`, an execution in which
$`\varphi` fails after the delay $`n`.

# The theorem

*Theorem 4.7* (Soundness).  Every instance of a schema is forced at every
world of $`\mathcal{U}_{\mathit{lit}}`; what is derivable in St from
hypotheses forced at a world is forced there; and every theorem of St is
valid.  PROVED.

{stmt}`cax_sound`

{stmt}`cirD_force`

{stmt}`cirD_sound`

{leanStmt cirD_sound}

_Proof._  PLL is sound for constraint models
({ncite}`FairtloughMendler1997`, Theorem 3.3), so it is enough to treat the
schemas, at a world $`w = (D, s)`.

_noFail_ and _orDist_ are forced at every world of every circuit model, as
{cite}`FairtloughMendler1997` observe in §7.2 (`circuit_not_somehow_false`
and `circuit_somehow_or` in the table of Section 2).

_split._  Suppose $`w` forces $`A \twoheadrightarrow \varphi \lor \psi` and
neither disjunct of the conclusion.  Then two worlds above $`w` force
$`A`, one without $`\varphi` and one without $`\psi`.  By Theorem 2.7 what a
world $`(E, t)` forces depends only on the executions of $`E` shifted by
$`t`, so both may be taken at the time $`s`.  By Lemma 4.3 the world of
their union at time $`s` forces $`A`, hence $`\varphi` or $`\psi`, and this
is inherited by both: a contradiction.

_linear._  Let $`D_1` be the set of the executions of $`D` whose orbit
forces $`\alpha \twoheadrightarrow \beta` at time $`s`, and $`D_2` the same
for $`\beta \twoheadrightarrow \alpha`.  By Lemma 4.2,
$`D = D_1 \cup D_2`.  By Lemma 4.4, $`(D_1, s)` forces the flat formula
$`\alpha \twoheadrightarrow \beta`, so it forces the conclusion, and
likewise $`(D_2, s)`; by Lemma 4.3 so does $`w`.

_delay._  If the conclusion fails at $`w`, it fails on the circuit of a
sequence inside $`D`, thinned by Lemma 4.6 so that one of the two cases of
the schema is forced there.  But $`w` forces that each case implies the
conclusion.

_bounded._  At every orbit inside $`D`,
$`\lnot\lnot C \twoheadrightarrow \bigcirc C` is forced (Lemma 4.2), so
$`\alpha` is; by Lemma 4.4, $`w` forces $`\alpha`.  $`\square`

The proof for _bounded_ does not use that $`C` is $`\lor`-free.  The
restriction is harmless: the schema is valid for every $`C`, and so, by
completeness, derivable from its restricted form.  PROVED.

{stmt}`boundedSound`

# Supporting declarations

{lemmaTable orb_linear orb_std force_union flat_of_orbits force_collapse cax_sound cirD_force boundedSound}
