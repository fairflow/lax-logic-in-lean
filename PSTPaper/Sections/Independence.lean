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

#doc (Manual) "Independence of the Schemas" =>

No schema of St can be left out.  We compare each with all the others,
the derived schema _wait_ included.

*Definition 9.1.*  A formula is _derivable without_ a schema $`s` if it is
derivable in PLL from instances of the schemas other than $`s`, among the
six of St and _wait_.  The schema $`s` is _independent_ if one of its
instances is not derivable without it.

{stmt}`DerivableWithout`

{stmt}`Independent`

*Theorem 9.2* (Independence).  Each of the six schemas of St is
independent, and _wait_ is not.  PROVED.

{stmt}`independenceClassified`

{leanStmt independenceClassified}

The instances that are not derivable are the following.  PROVED.

{stmt}`noFailIndependent`

{stmt}`orDistIndependent`

{stmt}`boundedIndependent`

{stmt}`splitIndependent`

{stmt}`linearIndependent`

{stmt}`delayIndependent`

The proofs are of two kinds.

# Interpretations of the modality

For a map $`m` on formulas, let the interpretation $`\varphi^{m}` replace
every $`\bigcirc` by $`m`, from the inside out.  If $`m` has the two rules
of $`\bigcirc`, the interpretation carries derivations in PLL to
derivations in PLL.  If moreover it carries every instance of a schema
other than $`s` to a valid formula, then the interpretation of a formula
derivable without $`s` is valid.  For a map $`m` that keeps formulas
$`\lor`-free, the interpretations of _split_ and _linear_ are again
instances of _split_ and _linear_.  Three schemas are separated in this
way.

:::f0table (widths := "0.12 0.14 0.33 0.33")
* * Schema
  * $`m(X)`
  * Instance
  * Its interpretation, not valid
* * _noFail_
  * $`\bot \twoheadrightarrow \bot`
  * $`\lnot\bigcirc\bot`
  * $`\lnot(\bot \twoheadrightarrow \bot)`
* * _orDist_
  * $`\lnot\lnot X`
  * $`\bigcirc(p \lor q) \twoheadrightarrow \bigcirc p \lor \bigcirc q`
  * $`\lnot\lnot(p \lor q) \twoheadrightarrow \lnot\lnot p \lor \lnot\lnot q`
* * _bounded_
  * $`X`
  * $`((\lnot\lnot p \twoheadrightarrow \bigcirc p) \twoheadrightarrow \delta) \twoheadrightarrow \delta`
  * $`((\lnot\lnot p \twoheadrightarrow p) \twoheadrightarrow \delta) \twoheadrightarrow \delta`
:::

In the last row $`\delta` is $`\lnot\lnot p \twoheadrightarrow p`.  The
three maps read $`\bigcirc` as truth, as double negation, and as the
identity.  They show what each schema excludes: the other schemas do not
tell $`\bigcirc` from truth without _noFail_, from double negation without
_orDist_, and from the identity without _bounded_.

# Models

The other three schemas are separated by structures in which every instance
of the remaining schemas holds at every world.

_split._  Truth at a single world of a frame (Definition 5.3) is closed
under the rules of PLL, and every instance of a schema other than _split_
is true at every world of every frame.  The instance of _split_ above is
false at the waiting world of $`\emptyset` in the frame with the states
$`\emptyset \subset \{s\} \subset \{s, t\}`, the first two with waiting
worlds.  Without _split_, a disjunction inside a formula may be decided
differently at different worlds.

_linear._  The model has four points, $`r < m_1, m_2 < t` with $`m_1` and
$`m_2` incomparable, and as its worlds the five nonempty sets of points
closed upwards; $`U \mathrel{R_i} V` is $`V \subseteq U`, and
$`\bigcirc\chi` holds at a world if $`\chi` holds at $`\{t\}`.  An
$`\lor`-free formula that holds at two worlds holds at their union.  The
instance of _linear_ fails at the world of all points, with $`p` true at
$`m_1` and $`t`, $`q` at $`m_2` and $`t`, and $`s` at every point but
$`r`.

_delay._  The model has seven points: a chain
$`c_0 < c_1 < c_2 < c_3` of running points and three waiting points
$`w_0`, $`w_1`, $`w_2`, with $`w_0` below everything, $`w_1 < c_1` and
$`w_2 < c_2`.  Its worlds are the twelve nonempty sets $`U` of points
closed upwards; $`U \mathrel{R_i} V` is $`V \subseteq U`, and
$`U \mathrel{R_m} V` if $`V` is $`U` or the core of $`U`: the point $`c_3`
with the points of $`U` above one of its waiting points.  The atom $`r` is
true from level $`1` on, $`p` from level $`2`, $`q` from level $`3`, where
$`w_i` and $`c_i` have level $`i`.  The model has the shape of that of
Theorem 5.17 for a single frame, except that the waiting points $`w_1` and
$`w_2` are incomparable, which no frame allows.  In it
$`\bigcirc\chi` holds at $`U` exactly if $`\chi` holds at the core of
$`U`; $`\lor`-free formulas are closed under unions; a flat formula holds
at a world exactly if all its points have at least a certain level; and
$`\lnot\lnot C \twoheadrightarrow \bigcirc C` holds at a world without
waiting points.  From these facts every instance of a schema other than
_delay_ holds at every world.  The instance of _delay_ fails at the world
of all seven points.

The models of the last two kinds are finite constraint models in the sense
of {cite}`FairtloughMendler1997`.

# Supporting declarations

{lemmaTable noFailIndependent orDistIndependent boundedIndependent splitIndependent linearIndependent delayIndependent waitNotIndependent notDerivableOfInterp}
