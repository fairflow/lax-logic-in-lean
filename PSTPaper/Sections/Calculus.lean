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

#doc (Manual) "The calculus St" =>

The calculus is PLL with six axiom schemas.  It is not closed under
substitution (Proposition 2.12), so each schema says which formulas may be
substituted for its letters.

# PLL

We write $`\Delta \vdash_{\mathrm{PLL}} \varphi` when $`\varphi` is derivable
in PLL from the list $`\Delta` of hypotheses.  PLL is given in
{cite}`FairtloughMendler1997` by a Hilbert system and by a Gentzen sequent
calculus; the mechanisation uses the equivalent system of natural deduction,
which adds to the rules of intuitionistic propositional logic two rules for
the modality:

$$`\frac{\Delta \vdash \varphi}{\Delta \vdash \bigcirc\varphi}
\qquad\qquad
\frac{\Delta \vdash \bigcirc\varphi \qquad \Delta, \varphi \vdash \bigcirc\psi}{\Delta \vdash \bigcirc\psi}`

So $`\bigcirc` is a strong monad: $`\varphi \twoheadrightarrow \bigcirc\varphi`,
$`\bigcirc\bigcirc\varphi \twoheadrightarrow \bigcirc\varphi` and
$`(\varphi \twoheadrightarrow \psi) \twoheadrightarrow \bigcirc\varphi \twoheadrightarrow \bigcirc\psi`
are theorems of PLL.

# The schemas

*Definition 3.1.*  The six _schemas_ of St are the following, where
$`\varphi`, $`\psi` are arbitrary formulas and the other letters are
restricted as shown.

{schemas (skip := "wait")}`PLLND.PST.InstOf`

We write $`\chi \in \mathsf{Ax}_s` when $`\chi` is an instance of the schema
$`s`, and $`\chi \in \mathsf{Ax}` when it is an instance of one of the six.
For a set $`\Gamma` of formulas, $`\varphi` is _derivable in St from_
$`\Gamma` if it is derivable in PLL from finitely many members of $`\Gamma`
and instances of the schemas:

{stmt}`StD`

Each schema states a property of executions.

* _noFail_: no bound serves $`\bot`, after any delay.
* _orDist_: a bound $`(t, c)` of $`\bigcirc(\varphi \lor \psi)` contains a
  bound $`c` of $`\varphi \lor \psi`, which names one of the disjuncts.
  These two schemas are those of Theorem 4.5 of
  {cite}`FairtloughMendler1997`: with the first, PLL is complete for the
  constraint models without fallible worlds, and with the second for those
  in which $`R_m` and $`R_i` are mutually confluent.
* _split_: an $`\lor`-free formula is served, if at all, by a bound that does
  not depend on the execution in any essential way: if it holds of two
  circuits it holds of their union (Lemma 4.3).  So a disjunction that
  follows from it is decided in advance.  For $`A = \lnot B` this is the
  schema of {cite}`KreiselPutnam1957`.
* _linear_: in one execution, of two flat formulas one is true no later than
  the other.  This is the linearity schema of {cite}`Dummett1959`, relativised
  to an $`\lor`-free conclusion $`D`; without that restriction it is not
  valid (Section 5).  In this form it is the axiom of weak linearity of the
  calculus iLC-h of {cite}`FairtloughMendler2003`, whose language has no
  disjunction (Section 12).
* _delay_: for flat $`\alpha` and $`\beta`, either $`\beta` stabilises a
  bounded time after $`\alpha` does, which is
  $`\bigcirc\alpha \twoheadrightarrow \bigcirc\beta`, or the delays between
  them grow without bound along some family of executions, and in such a
  family $`\bigcirc\alpha \twoheadrightarrow \bigcirc\beta` can hold only
  when $`\bigcirc\alpha` does.
* _bounded_: one execution is a circuit by itself, the circuit of its
  shifts, and in it every $`\lor`-free $`C` that stabilises at all does so
  within a bound: $`\lnot\lnot C \twoheadrightarrow \bigcirc C` holds.  A
  flat formula holds in a circuit as soon as it holds in each of its
  executions (Lemma 4.4), so what follows from
  $`\lnot\lnot C \twoheadrightarrow \bigcirc C` and is flat holds
  outright.

The formula $`\lnot\lnot C \twoheadrightarrow \bigcirc C` is not valid: in
a circuit each of whose executions stabilises $`C`, the times of
stabilisation need not be bounded.  It expresses that they are.  Its role
in the completeness proof is to separate the two kinds of world of a finite
frame (Section 5).

# A seventh schema is derivable

The soundness and completeness proofs use one more schema, a case
distinction under a delay: after a delay sufficient for $`A`, either $`A`
holds already or stabilisation is not bounded.

{schemas (only := "wait")}`PLLND.PST.InstOf`

*Proposition 3.2.*  Every instance of _wait_ is derivable in PLL from
instances of _bounded_.  PROVED.

{stmt}`waitDerivable`

{leanStmt waitDerivable}

_Proof._  From $`\bigcirc A` and $`A \twoheadrightarrow D` we have
$`\bigcirc D`, so it is enough to derive, for $`\lor`-free $`D`,

$$`\bigcirc D \twoheadrightarrow ((\lnot\lnot C \twoheadrightarrow \bigcirc C) \twoheadrightarrow D) \twoheadrightarrow D .`

This is by induction on $`D`.  For a constant or $`\bot` it is an instance
of _bounded_.  For $`D_1 \land D_2` it follows from the induction
hypothesis.  For $`X \twoheadrightarrow Y`: from
$`\bigcirc(X \twoheadrightarrow Y)` and $`X` we have $`\bigcirc Y`, from
$`(\lnot\lnot C \twoheadrightarrow \bigcirc C) \twoheadrightarrow (X \twoheadrightarrow Y)`
and $`X` we have
$`(\lnot\lnot C \twoheadrightarrow \bigcirc C) \twoheadrightarrow Y`, and
the induction hypothesis gives $`Y`.  For $`\bigcirc E` the formula
$`\bigcirc\bigcirc E \twoheadrightarrow \bigcirc E` is a theorem of PLL.
$`\square`

*Remark 3.3* (The mechanisation).  The Lean development has two derivability
relations: one with the six schemas of Definition 3.1, and one with _wait_
as a seventh, in which the proofs of Sections 4 and 5 were first carried
out.  By Proposition 3.2 they are the same relation, and both are printed
$`\vdash_{\mathrm{St}}`; each displayed statement is checked for one of
them.  PROVED.

{leanStmt sixSchemas}

# First consequences

The deduction theorem holds, and the rules of PLL lift to derivability from
a set (the table at the end of the section).  Two derivable formulas relate
the modality to double negation.

*Proposition 3.4.*  $`\bigcirc\varphi \twoheadrightarrow \lnot\lnot\varphi`
is derivable; and from the hypothesis
$`\lnot\lnot\varphi \twoheadrightarrow \varphi` the modality is trivial on
$`\varphi`.  PROVED.

{stmt}`somehowNotNot`

{stmt}`classicalCollapse`

The second statement is Proposition 4.2 of {cite}`Mendler2000`: adding the
law of double negation collapses $`\bigcirc\varphi` to $`\varphi`.  The
first uses _noFail_ alone.  Thus

$$`\varphi \;\twoheadrightarrow\; \bigcirc\varphi \;\twoheadrightarrow\; \lnot\lnot\varphi ,`

and neither implication can be reversed: $`\bigcirc p \twoheadrightarrow p`
and $`\lnot\lnot p \twoheadrightarrow \bigcirc p` are not valid (Section 5).
In a circuit, $`p` says that the signal is stable now, $`\bigcirc p` that it
is stable after a delay that does not depend on the execution, and
$`\lnot\lnot p` that it becomes stable in every execution.

# Supporting declarations

{lemmaTable PLLND.PST.Ax CirD.ded CirD.mp CirD.mono CirD.nd CirD.lax CirD.bind instOfIff}
