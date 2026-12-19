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

#doc (Manual) "Bounds" =>

A derivation in St shows that a formula has a bound that serves it in every
execution; it does not compute one, and the completeness proof of Section 5
passes through maximal sets of formulas.  {cite}`Mendler2000` orders the
bounds of a formula (his §2.2), and at the end of his paper (§5) conjectures
a proof system that computes, from bounds $`c_1, \ldots, c_n` of hypotheses
$`\varphi_1, \ldots, \varphi_n`, a worst-case bound $`c` of a conclusion
$`\psi`, and that is sound and complete for the bounds themselves, at least
for a class of formulas he calls elementary.  This section extracts bounds
from derivations in PLL and in St, and gives a calculus, PLL with two rules
added for $`\bigcirc`, that is complete for the bounds of a fragment of Horn
form and not complete for the elementary formulas.

The statements are about _uniform validity_: a bound is uniformly valid if
it serves the formula in every execution under every reading of the
constants.  Mendler's conjecture is about one reading, his, and the forms of
the statements for that reading are not stated in Lean; Proposition 12.6
shows that the least bounds of one reading can lie below the least uniformly
valid ones.

# Bounds and their order

*Definition 12.1* (Order, uniform validity; {ncite}`Mendler2000`, §2.2).
Mendler's order $`c \sqsubseteq d` on the bounds of a formula, written
$`\mathit{Le}(\varphi, c, d)` and read as: $`c` is at least as tight as
$`d`, is trivial on constants and on $`\bot`, and is given on the other
connectives by the clauses

{clauses}`PLLND.PST.Bounds.Clauses.le_and PLLND.PST.Bounds.Clauses.le_inl PLLND.PST.Bounds.Clauses.le_inr PLLND.PST.Bounds.Clauses.le_inl_inr PLLND.PST.Bounds.Clauses.le_inr_inl PLLND.PST.Bounds.Clauses.le_imp PLLND.PST.Bounds.Clauses.le_circ`

so that only the delays of $`\bigcirc` are compared, by $`\le`.  A bound
$`c \in |\varphi|` is _uniformly valid_ for $`\varphi` if it serves
$`\varphi` in every execution under every reading:

{stmt}`Bounds.UValid`

We write $`\mathit{dflt}(\varphi)` for the _default bound_ of $`\varphi`:
delay $`0` at every $`\bigcirc`, the left disjunct at every $`\lor`, and
constant functions.

*Proposition 12.2* ({ncite}`Mendler2000`, Proposition 2.1).  The order is a
preorder, and a bound that is looser than one that serves also serves.
PROVED.

{stmt}`Bounds.LePreorder`

{leanStmt Bounds.lePreorder}

{stmt}`Bounds.BoundMono`

{leanStmt Bounds.boundMono}

The proposition in Mendler's paper is for a set of executions; the form
above, for one execution, gives it by quantifying over the set.

# Extraction from derivations in PLL

*Definition 12.3* (Extraction).  The bounds of a list $`\Gamma` of
hypotheses are given one for each position of the list:

{stmt}`Bounds.Env`

and $`\mathit{Holds}(\mathit{lit}, \Gamma, e, V)` says that each of them
serves its hypothesis:

{clauses}`PLLND.PST.Bounds.Clauses.holds_nil PLLND.PST.Bounds.Clauses.holds_cons`

For a derivation $`p` of $`\Gamma \vdash_{\mathrm{PLL}} \varphi` in natural
deduction (Section 3) and $`e \in \mathit{Env}(\Gamma)`, the bound
$`\mathit{extract}(p, e) \in |\varphi|` is defined by recursion on $`p`.  A
hypothesis is read at its first position in $`\Gamma`; implication
introduction and elimination are abstraction and application; the rules of
$`\land` and $`\lor` pair, project, tag and branch; _ex falso_ gives the
default bound; and the two rules of $`\bigcirc` give the delay $`0` and add
delays:

{clauses}`PLLND.PST.Bounds.Clauses.extract_laxIntro PLLND.PST.Bounds.Clauses.extract_laxElim`

The premises $`\Gamma \vdash_{\mathrm{PLL}} \ldots` of these clauses are
the types of $`p`, $`p_1` and $`p_2`.  The definition does not use choice:
its pin is {pinsOf}`Bounds.extract`.

*Theorem 12.4* (Intensional soundness).  The extracted bound serves the
conclusion wherever the bounds of the hypotheses serve them.  PROVED.

{stmt}`Bounds.ExtractSound`

{leanStmt Bounds.extractSound}

Here $`d` is the derivation of the premise $`\Gamma \vdash_{\mathrm{PLL}} \varphi`.

_Proof._  By induction on the derivation.  For $`\bigcirc`-elimination,
the first premise gives a bound $`(s, c)` of $`\bigcirc\varphi` that serves
in $`V`, so that $`c` serves $`\varphi` in $`V^{s}`; the bounds of the
hypotheses serve in $`V^{s}` too (Lemma 2.5), and the second premise gives
a bound $`(t, d)` of $`\bigcirc\psi` that serves in $`V^{s}`, so that $`d`
serves $`\psi` in $`V^{s+t}`.  $`\square`

# Two delays

The formula $`\bigcirc p \land \bigcirc q \twoheadrightarrow \bigcirc(p \land q)`
separates the bounds that a derivation in PLL computes from the least ones.

{stmt}`Bounds.cell`

{stmt}`Bounds.maxBound`

Here $`\sqcup` is the maximum: $`\mathit{maxBound}` takes the later of the
two delays.

*Proposition 12.5* (The least bound).  $`\mathit{maxBound}` is uniformly
valid, and for $`p \ne q` it is the least uniformly valid bound; it is also
the least bound valid under any one reading that puts $`p` and $`q` on two
different signals.  PROVED.

{stmt}`Bounds.CellMaxValid`

{leanStmt Bounds.cellMaxValid}

{stmt}`Bounds.CellMaxLeast`

{leanStmt Bounds.cellMaxLeast}

{stmt}`Bounds.CellMaxLeastFor`

{leanStmt Bounds.cellMaxLeastFor}

_Proof._  Validity: after the later of the two delays both constants hold
(a bound that serves at one time serves at every later time).  Leastness:
given a valid $`c` and delays $`s`, $`t`, take the execution in which the
signal of $`p` takes the value that the reading gives $`p` at time $`s` and
not before, and every other signal has the value that the reading gives
$`q`, throughout.  The hypotheses hold with the delays $`s` and $`t`, and
$`p \land q` does not hold before $`s`; so the delay of $`c` is at least
$`s`, and by symmetry at least $`t`.  $`\square`

*Proposition 12.6* (Injective readings).  The statement of Proposition 12.5
for every injective reading is REFUTED.

{stmt}`Bounds.CellMaxLeastInjective`

{leanStmt Bounds.not_cellMaxLeastInjective}

The reading $`\mathit{litAB}` reads $`a` as $`a = 1` and $`b` as $`a = 0`:

{stmt}`Bounds.litAB`

It is injective, and under it $`\bigcirc a \land \bigcirc b` holds in no
execution, since the signal $`a` cannot stabilise at both values; so every
bound of the formula is valid under it, among them the bound with constant
delay $`0`, which is not above $`\mathit{maxBound}`.  This is the situation
of Mendler's reading, whose constants $`a = 1` and $`a = 0` speak of one
signal.

*Theorem 12.7* (PLL adds delays).  The derivation of the formula in PLL
that eliminates the two hypotheses one after the other extracts the sum of
the delays; and for $`p \ne q` no derivation in PLL extracts a bound below
$`\mathit{maxBound}`.  PROVED.

{stmt}`Bounds.cellND`

{stmt}`Bounds.CellExtractSum`

{leanStmt Bounds.cellExtractSum}

{stmt}`Bounds.CellLaxNDAboveMax`

{leanStmt Bounds.cellLaxNDAboveMax}

In the first display $`\mathit{extract}(\mathit{cellND}(p, q), \mathit{unit})`
is applied to the bounds $`(s, \mathit{unit})` and $`(t, \mathit{unit})` of
the two hypotheses; in the second $`d` is the derivation of the premise.

_Proof._  Extraction from PLL is additive: if at every $`\bigcirc` the
delays of a third bound of the hypotheses are the sums of those of two
others, the same holds of the three extracted bounds, by induction on the
derivation ($`\mathit{extract\_r3}` in the table below), since the rules of
$`\bigcirc` give $`0` and add.  Let $`f` be the bound extracted from a
derivation of the formula.  By Theorem 12.4 and Proposition 12.5, $`f` takes
the delays $`(1, 0)` and $`(0, 1)` to delays at least $`1`; by additivity
it takes $`(1, 1)` to a delay at least $`2`, above $`\max(1, 1) = 1`.
$`\square`

*Proposition 12.8* ({ncite}`Mendler2000`, the example after
Proposition 2.2).  For $`\bigcirc\bigcirc a` the bounds $`(0, (10, \mathit{unit}))` and
$`(10, (0, \mathit{unit}))` both serve in one execution, and no bound below
both does.  PROVED.

{stmt}`Bounds.circCirc`

{stmt}`Bounds.MendlerNoMeet`

{leanStmt Bounds.mendlerNoMeet}

The execution is the one in which $`a` holds from time $`10` on.  A bound
below both has delay $`0` at each $`\bigcirc`, and $`a` does not hold at
time $`0`.  Mendler's Proposition 2.2 says that the bounds that serve an
elementary formula (Definition 12.17) in a set of executions form a
complete lower semilattice; $`\bigcirc\bigcirc a` is not elementary, and
his example shows that the restriction is needed.  The proposition itself
is not mechanised.

# Realisers for the schemas

To extract bounds from derivations in St, each instance of a schema needs a
bound.  The _non-informative_ formulas, for which a bound carries no
information, are those in which neither $`\lor` nor $`\bigcirc` occurs
outside the antecedents of implications; constants and $`\bot` are
non-informative, and

{clauses}`PLLND.PST.Bounds.Clauses.noninf_and PLLND.PST.Bounds.Clauses.noninf_or PLLND.PST.Bounds.Clauses.noninf_imp PLLND.PST.Bounds.Clauses.noninf_circ`

*Definition 12.9* (Realisers).  For each schema $`s` and formula
$`\varphi`, a bound $`\mathit{rz}(s, \varphi) \in |\varphi|` is defined
without choice, by cases on $`s`; its pin is {pinsOf}`Bounds.rz`.

{stmt}`Bounds.rz`

For _noFail_, _delay_ and _bounded_ it is the default bound.  For _orDist_
it moves the delay of $`\bigcirc(\varphi \lor \psi)` to the disjunct that the
bound names.  For _split_ it takes the side that the argument takes at the
default bound of the antecedent $`A`.  For _linear_ it is the join of the
two cases, each at the default bound, the join taking the later delay at
every $`\bigcirc`.  For _wait_ it is the bound of the conclusion delayed by
the delay of $`\bigcirc A`.  A schema instance is _realisable_ if it is not
an instance of _delay_, and, if it is an instance of _split_, its
antecedent $`A` is non-informative ($`\mathit{splitAnte}(\varphi)` is that
antecedent):

{stmt}`Bounds.Realisable`

*Theorem 12.10* (Realisers).  The realiser of every realisable instance of
a schema, _wait_ included, is uniformly valid.  PROVED.

{stmt}`Bounds.RealiserSound`

{leanStmt Bounds.realiserSound}

_Proof._  By cases on the schema.  For _split_, the bounds of a
non-informative formula all serve where one does
($`\mathit{noninf\_irrel}`), so the default bound of $`A` stands for any.
For _linear_, of two flat formulas one holds no later than the other along
one execution ($`\mathit{flat\_linear}`), and the join serves in both cases
($`\mathit{le\_join}` and Proposition 12.2).  For _bounded_ and _wait_,
$`\lnot\lnot C \twoheadrightarrow \bigcirc C` has a bound in every execution
($`\mathit{std\_exists}`, which uses choice).  For _bounded_ this gives
$`\alpha`, whose bound is trivial since $`\alpha` is flat.  For _wait_ it
gives a bound of the $`\lor`-free conclusion now, and a bound that serves
from time $`n` on, delayed by $`n`, then serves now
($`\mathit{delay\_sound}`).  $`\square`

We write $`\Gamma \vdash^{\mathrm{nd}}_{\mathrm{St}} \varphi` for
derivability in natural deduction for PLL with one more rule,
$`\mathit{ax}(s)`, which asserts an instance of the schema $`s`, one of the
six or _wait_.  Its extraction $`\mathit{extractC}` is $`\mathit{extract}`
with the clause $`\mathit{extractC}(\mathit{ax}(s), e) = \mathit{rz}(s, \varphi)`
for an instance $`\varphi`, and $`\mathit{AxOK}(d)` says that every instance
asserted in $`d` is realisable.

*Theorem 12.11* (Extraction from St).  For a derivation in St whose schema
instances are realisable, the extracted bound serves the conclusion
wherever the bounds of the hypotheses serve them.  PROVED.

{stmt}`Bounds.ExtractCSound`

{leanStmt Bounds.extractCSound}

The proof is that of Theorem 12.4, with Theorem 12.10 for the rule
$`\mathit{ax}`.  So derivations in St that use neither _delay_ nor _split_
with an informative antecedent compute bounds.

*Theorem 12.12* (_split_ with an informative antecedent).  For the instance
$`(\bigcirc a \twoheadrightarrow p \lor q) \twoheadrightarrow (\bigcirc a \twoheadrightarrow p) \lor (\bigcirc a \twoheadrightarrow q)`
of _split_, the existence of a uniformly valid bound whose choice of
disjunct is continuous in the argument is REFUTED.

{stmt}`Bounds.splitArg`

{stmt}`Bounds.splitCell`

{stmt}`Bounds.SplitContinuousRealiser`

{leanStmt Bounds.not_splitContinuousRealiser}

Continuity is for pointwise convergence: if the arguments $`F(N)` agree with
$`F'` at each point from some $`N_0` on, the tag of $`r(F(N))` is
eventually that of $`r(F')`, where $`\mathit{isLeft}` says whether a bound
of a disjunction takes the left disjunct.

_Proof._  Let $`F(N)` take the right disjunct when the delay of its argument
is at least $`N`, and the left one otherwise; the $`F(N)` converge pointwise
to $`F'`, which always takes the left disjunct.  In the execution in which
$`a` holds from time $`N` on, $`p` from time $`1` on, and every other
constant always, $`F(N)` is a bound of the argument, and a bound that
answers $`\bigcirc a \twoheadrightarrow p` fails there, since $`p` does not
hold at time $`0`; so $`r(F(N))` takes the right disjunct.  In the
execution in which $`a` and $`p` hold always and $`q` never, $`r(F')` must
take the left disjunct.  This contradicts continuity.  $`\square`

A bound given by a definition without choice is a computable function of
its argument, and a computable function on these arguments is continuous in
this sense, since it consults its argument at finitely many points.  So
this instance of _split_ has no realiser defined without choice.  The last
two sentences are an argument on paper: the Lean statement is the one
displayed.  For _delay_, $`\mathit{rz}(\mathit{delay}, \varphi)` is a
placeholder and no instance is realisable; whether _delay_ has realisers is
OPEN.  Formula (4) of {cite}`FairtloughMendler2003` is a theorem of St only
by _delay_ (Section 13), and no bound of it is computed here.

# A calculus for bounds

*Definition 12.13* (The calculus BND).  BND is natural deduction for PLL
with two more rules for $`\bigcirc`:

$$`\frac{\Gamma \vdash \bigcirc\varphi \qquad \Gamma \vdash \bigcirc\psi}{\Gamma \vdash \bigcirc(\varphi \land \psi)}\;\mathit{join}
\qquad\qquad
\frac{\Gamma \vdash \bigcirc\varphi \qquad \Gamma \vdash \bigcirc\varphi}{\Gamma \vdash \bigcirc\varphi}\;\mathit{race}`

{leanStmt Bounds.BND.join}

{leanStmt Bounds.BND.race}

Its extraction $`\mathit{bext}` is $`\mathit{extract}` on the rules of PLL,
and on the two new rules takes the later and the earlier of the two delays,
the first on a tie:

{clauses}`PLLND.PST.Bounds.Clauses.bext_join PLLND.PST.Bounds.Clauses.bext_race`

The rules derive nothing new: _join_ is an application of the derivation of
$`\mathit{cell}(p, q)` above, generalised to formulas, and _race_ keeps
either premise.  What they change is the bound: in PLL the derivation of
_join_ adds the delays (Theorem 12.7).  This remark is not stated in Lean.

*Theorem 12.14* (Soundness of BND).  PROVED.

{stmt}`Bounds.BNDSound`

{leanStmt Bounds.bNDSound}

Here $`d` ranges over the derivations of $`\Gamma \vdash \varphi` in BND.
For _join_, both premises serve after the later delay, because a bound that
serves at one time serves at every later time; for _race_, the bound
extracted is the bound of one of the premises.

*Definition 12.15* (The Horn fragment).  For lists $`P_1, \ldots, P_n` and
$`Q` of constants, each read as a conjunction (the empty list as $`\top`),

{stmt}`Bounds.top`

{stmt}`Bounds.conjA`

{stmt}`Bounds.hornF`

{stmt}`Bounds.horn`

so that $`\mathit{horn}(\mathit{Ps}, Q)` is
$`\bigcirc P_1 \twoheadrightarrow \cdots \twoheadrightarrow \bigcirc P_n \twoheadrightarrow \bigcirc Q`.

*Theorem 12.16* (Completeness of BND for the Horn fragment).  For pairwise
distinct $`P_1, \ldots, P_n`, every uniformly valid bound of
$`\mathit{horn}(\mathit{Ps}, Q)` lies above the bound extracted from some
derivation in BND.  PROVED.

{stmt}`Bounds.HornComplete`

{leanStmt Bounds.hornComplete}

_Proof._  Let $`c` be uniformly valid, $`e` give the delays $`s_1, \ldots, s_n`
of the hypotheses, and $`m` be the delay of $`c` at $`e`.  For each
$`q \in Q` some $`P_i` contains $`q` and has $`s_i \le m`: otherwise, in
the execution in which $`q` holds from time $`m + 1` on and every other
constant always, the hypotheses hold with their delays and $`\bigcirc Q`
fails with the delay $`m`, against the validity of $`c`
($`\mathit{horn\_sem}`).  A _race_ over the
hypotheses that contain $`q` derives $`\bigcirc q` with the least of their
delays ($`\mathit{exists\_race}`), and a _join_ over $`q \in Q` derives
$`\bigcirc Q` with the greatest of these ($`\mathit{exists\_join}`), which
is at most $`m`.  $`\square`

When the formula has a uniformly valid bound at all, every $`q \in Q` lies
in some $`P_i`, the derivation built in the proof does not depend on $`c`,
and its bound is

$$`(s_1, \ldots, s_n) \;\mapsto\; \max_{q \in Q}\; \min\,\{\, s_i \mid q \in P_i \,\}`

which is therefore the least uniformly valid bound.  This is read from the
proof, and is not stated in Lean.  The hypotheses are pairwise
distinct because the rule of hypothesis names a formula and not a position
of the list, so that a derivation sees the bound of the first occurrence of
a repeated hypothesis only.

# Elementary formulas

*Definition 12.17* (Elementary formulas; {ncite}`Mendler2000`, §2.2).  A
formula is _elementary_ if $`\bigcirc` occurs in it, outside the
antecedents of implications, only over non-informative formulas, and $`\lor`
does not occur outside those antecedents.  Constants and $`\bot` are
elementary, and

{clauses}`PLLND.PST.Bounds.Clauses.elementary_and PLLND.PST.Bounds.Clauses.elementary_or PLLND.PST.Bounds.Clauses.elementary_imp PLLND.PST.Bounds.Clauses.elementary_circ`

As a grammar, with $`\varphi` arbitrary,
$`\chi ::= p \mid \bot \mid \chi \land \chi \mid \varphi \twoheadrightarrow \chi`
are the non-informative formulas and
$`\psi ::= p \mid \bot \mid \psi \land \psi \mid \varphi \twoheadrightarrow \psi \mid \bigcirc\chi`
the elementary ones.  This reading of Mendler's definition, from his text
and from his Proposition 2.2, is ours.  The formulas of the Horn fragment
are elementary, by these clauses; this is not stated in Lean as a lemma.

*Proposition 12.18* (A least bound one step early).  The formula
$`\bigcirc a \twoheadrightarrow \bigcirc(((b \twoheadrightarrow a) \twoheadrightarrow b) \twoheadrightarrow b)`
is elementary, and its least uniformly valid bound is
$`s \mapsto s - 1`, with subtraction truncated at $`0`.  PROVED.

{stmt}`Bounds.peirceBA`

{stmt}`Bounds.predCell`

{stmt}`Bounds.predBound`

{stmt}`Bounds.predCell_elementary`

{stmt}`Bounds.PredCellValid`

{leanStmt Bounds.predCellValid}

{stmt}`Bounds.PredCellLeast`

{leanStmt Bounds.predCellLeast}

_Proof._  Let $`a` hold from time $`s` on.  At time $`s - 1` Peirce's
formula holds already: either $`b` holds from then on, or
$`b \twoheadrightarrow a` holds then, since $`a` holds at every later time,
and then $`(b \twoheadrightarrow a) \twoheadrightarrow b` gives $`b`.  For
$`s \ge 2` it can fail at time $`s - 2`: in the execution in which $`a`
holds from $`s` on and $`b` from $`s - 1` on,
$`(b \twoheadrightarrow a) \twoheadrightarrow b` holds at time $`s - 2` and
$`b` does not.  $`\square`

*Theorem 12.19* (Elementary formulas).  The completeness of BND for the
elementary formulas, in the sense of Theorem 12.16, is REFUTED, by the
formula of Proposition 12.18.

{stmt}`Bounds.ElementaryComplete`

{leanStmt Bounds.not_elementaryComplete}

_Proof._  Extraction in BND is homogeneous: if every delay of a second
bound of the hypotheses is twice the corresponding delay of a first, the
same holds of the extracted bounds ($`\mathit{bext\_rh2}`), since $`0`,
$`+`, $`\max` and $`\min` commute with doubling.  Let $`f` be the bound
extracted from a derivation of the formula, and suppose
$`f \sqsubseteq (s \mapsto s - 1)`.  Then $`f` takes the delay $`1` to $`0`,
and by homogeneity the delay $`2` to $`0`; but by Theorem 12.14 $`f` is
uniformly valid, and by Proposition 12.18 it takes $`2` to at least $`1`.
$`\square`

# What is settled

In the form of uniform validity, the conjecture of {cite}`Mendler2000` on
bounds is PROVED for the Horn fragment, by BND (Theorems 12.14 and 12.16),
and its instance for BND on the elementary formulas is REFUTED
(Theorem 12.19).  The
argument of Theorem 12.19 applies to every calculus whose extraction is
homogeneous in the delays: such a calculus is not complete for the
elementary formulas.  That general statement is an argument on paper; the
Lean statement is the one for BND.  The obstacle is discrete time: one
step before $`a` stabilises, Peirce's formula already holds, and the least
bound $`s \mapsto s - 1` is not homogeneous.  A calculus complete for the
elementary formulas would need a rule whose extraction is not homogeneous,
such as one that subtracts a step; whether one exists is OPEN.  For St,
Theorem 12.11 computes bounds from the derivations that avoid _delay_ and
_split_ with an informative antecedent; for one instance of the latter no
uniformly valid bound is continuous (Theorem 12.12), and that a realiser
defined without choice is continuous is an argument on paper.  So a
calculus for all of St whose proofs compute bounds is OPEN, and so is a
realiser for _delay_.  For PST itself, under Mendler's reading, the
conjecture is OPEN on the Horn fragment as well: the statements above are
for uniform validity.

# Supporting declarations

{lemmaTable Bounds.lsolves_later Bounds.holds_shift Bounds.look_sound Bounds.late Bounds.cell_delay_ge Bounds.pos Bounds.extract_r3 Bounds.noninf_irrel Bounds.flat_linear Bounds.le_join Bounds.std_exists Bounds.delay_sound Bounds.splitF Bounds.lsolves_conjA Bounds.horn_sem Bounds.exists_race Bounds.exists_join Bounds.predExec Bounds.bext_rh2}
