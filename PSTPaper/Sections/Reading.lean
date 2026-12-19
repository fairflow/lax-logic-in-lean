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

#doc (Manual) "Readings: the Theory PST" =>

The valid formulas of Section 2 hold whatever the propositional constants
are taken to say.  In the Propositional Stabilisation Theory of
{cite}`Mendler2000` the constants are the statements $`a = 1` and $`a = 0`,
for the signals $`a`: a fixed reading, under which
$`\lnot(a = 1 \land a = 0)` holds.  This section shows that a reading adds
to St nothing but hypotheses of this kind.

*Definition 7.1.*  For a reading $`\mathit{lit}`, let
$`\mathsf{Excl}_{\mathit{lit}}` be the set of the formulas
$`\lnot(p \land q)` for constants $`p`, $`q` read as statements that give
one signal different values, and $`\mathsf{Same}_{\mathit{lit}}` the set of
the formulas $`p \twoheadrightarrow q` for constants read as the same
statement.

{stmt}`Excl`

{stmt}`Same`

*Theorem 7.2* (Completeness for a reading).  The formulas valid under a
reading are the formulas derivable in St from its hypotheses.  PROVED.

{stmt}`pstComplete`

{leanStmt pstComplete}

_Proof._  Soundness: the hypotheses are forced at every world of
$`\mathcal{U}_{\mathit{lit}}`, so Theorem 4.7 applies at the world of all
executions.  Completeness: let $`\varphi` be valid under $`\mathit{lit}`,
with the bound $`d_0`, and let $`H` be the conjunction of the finitely many
hypotheses on the atoms of $`\varphi`.  We show that
$`H \twoheadrightarrow \varphi` is valid; then it is a theorem of St
(Theorem 5.13), and $`H` is derivable from the hypotheses.  By
Corollary 5.14 it is enough to find a bound for the reading
$`\mathit{pos}`, in which every atom is a signal of its own, and the
constant function with value $`d_0` is one.  For let $`W` be an execution
of the atoms that solves $`H`, shifted by some time.  Because $`W` respects
the hypotheses, there is an execution $`V` of the signals in which, at
every time, each atom of $`\varphi` is stable under $`\mathit{lit}` exactly
if it is stable in $`W`: where an atom on a signal becomes stable in $`W`,
$`V` takes its value from then on and the other value before, and a signal
none of whose atoms becomes stable alternates.  Two executions related in
this way have the same bounds for $`\varphi`, and $`d_0` is a bound for
$`V`.  $`\square`

The hypotheses $`\mathsf{Same}_{\mathit{lit}}` are needed only because a
reading may give two names to one statement.

*Corollary 7.3* (PST).  For an injective reading, the valid formulas are
those derivable in St from the exclusion hypotheses.  PROVED.

{stmt}`pstCompleteInjective`

So PST is axiomatised by PLL, the six schemas of St, and the exclusion
axioms $`\lnot(a = 1 \land a = 0)`.  {cite}`Mendler2000` names a complete
axiomatisation of PST, and the complexity of its decision problem, as work
to be done.

*Theorem 7.4.*  Validity under a reading reduces to validity: a formula is
valid under $`\mathit{lit}` if and only if the implication from the
hypotheses on its atoms is valid, or equivalently is a theorem of St.  So
validity under a reading of signals with decidable equality is decidable.
PROVED.

{stmt}`validForIff`

{stmt}`pstLocal`

*Proposition 7.5* ({ncite}`Mendler2000`, Proposition 4.1).  The formulas
valid under a reading have the disjunction property, and
$`\bigcirc\varphi` is valid under it only if $`\varphi` is.  PROVED.

{stmt}`validForOr`

{stmt}`validForSomehow`

_Proof._  A bound for $`\varphi \lor \psi` names a disjunct.  A bound for
$`\bigcirc\varphi` is a delay $`t` with a bound that solves $`\varphi` for
every execution shifted by $`t`, and every execution is a shift by $`t` of
another.  $`\square`

# Supporting declarations

{lemmaTable pstCompleteInjective validForIff pstLocal Exclusion.decValidFor validForOr validForSomehow}
