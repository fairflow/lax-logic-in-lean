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

#doc (Manual) "Completeness and Decidability" =>

The proof of completeness has three steps.  A formula is brought into a
normal form, a disjunction of $`\lor`-free formulas.  For $`\lor`-free
formulas St is complete for a class of finite structures, the _frames_, by a
canonical model argument.  And every frame is realised by a circuit.  The
frames then give a decision procedure.

# Normal forms

*Definition 5.1.*  The _normal form_ $`\mathrm{nf}(\varphi)` of a formula is
a list of formulas, read as their disjunction.

{clauses}`Clauses.nf_prop Clauses.nf_bot Clauses.nf_and Clauses.nf_or Clauses.nf_circ Clauses.nf_imp Clauses.choices_nil Clauses.choices_cons`

So the normal form of an implication has one member for each way of
choosing, for every member $`\alpha` of $`\mathrm{nf}(\varphi)`, a member
$`\beta` of $`\mathrm{nf}(\psi)`: the conjunction of the implications
$`\alpha \twoheadrightarrow \beta`.

*Lemma 5.2.*  The normal form is not empty; its members are $`\lor`-free and
have no atoms that $`\varphi` lacks; and in St, from any hypotheses,
$`\varphi` yields the disjunction of its normal form and is yielded by each
member.  PROVED.

{stmt}`nf_ne`

{stmt}`nf_orFree`

{stmt}`nf_atoms`

{stmt}`nf_equiv`

{leanStmt nf_equiv}

_Proof._  By induction on $`\varphi`.  The schema _orDist_ moves a
disjunction out of $`\bigcirc`, and _split_ moves one out of the consequent
of an implication whose antecedent is $`\lor`-free; _noFail_ covers the
empty disjunction.  $`\square`

# Frames

*Definition 5.3.*  A _frame_ is a pair $`(\mathcal{C}, \mathcal{E})` of
finite sets of finite sets of atoms, such that $`\mathcal{C}` is a chain
under inclusion and $`\mathcal{E} \subseteq \mathcal{C}`.

{stmt}`IsFrame`

The members of $`\mathcal{C}` are the _states_; a state is the set of the
atoms that have come true.  The frame has a _running world_ $`(1, X)` for
each state $`X`, and a _waiting world_ $`(0, X)` for each
$`X \in \mathcal{E}`.  Truth of a formula at a world is defined by
recursion.

{clauses}`Clauses.tr_prop Clauses.tr_bot Clauses.tr_and Clauses.tr_or Clauses.tr_imp_running Clauses.tr_imp_waiting Clauses.tr_circ_running Clauses.tr_circ_waiting`

A formula is _true in the frame_ if it is true at every world.

{stmt}`TrueIn`

At a running world everything that is to come comes within a bounded time,
so $`\bigcirc\varphi` looks ahead to a later state.  At a waiting world
nothing comes within a bounded time, and $`\bigcirc\varphi` says no more
than $`\varphi`.  Order the worlds by $`(m, X) \le (n, Y)` when
$`X \subseteq Y` and $`m = 1` implies $`n = 1`: a waiting world may start to
run, and a running world does not go back to waiting.

*Lemma 5.4* (Monotonicity).  Truth is preserved along the order of the
worlds.  PROVED.

{stmt}`Tr.mono`

# Canonical worlds

*Definition 5.5.*  A set $`W` of formulas _avoids_ $`\delta` if it does not
derive $`\delta` in St and every proper extension does.  It is a _world_ if
it avoids some $`\lor`-free formula.  A world is _running_ if it contains
$`\lnot\lnot C \twoheadrightarrow \bigcirc C` for every $`\lor`-free $`C`,
and _waiting_ if it contains $`A` whenever it contains $`\bigcirc A`, for
$`\lor`-free $`A`.

{stmt}`Avoids`

{stmt}`World`

{stmt}`Running`

{stmt}`Waiting`

A world is closed under derivability and is consistent.  Primeness is not
asked for: the formula avoided is $`\lor`-free, and the worlds are used for
$`\lor`-free formulas only.

*Lemma 5.6* (Worlds).  PROVED.

* Every set that does not derive $`\delta` extends to one that avoids
  $`\delta`.

* If a world derives
  $`(A \twoheadrightarrow D) \twoheadrightarrow (B \twoheadrightarrow D) \twoheadrightarrow D`
  for every $`\lor`-free $`D`, it contains $`A` or $`B`.

* A world decides between $`A \twoheadrightarrow B` and
  $`B \twoheadrightarrow A`, for flat $`A`, $`B` (by _linear_).

* A world is running or waiting (by the derived schema _wait_).

* An implication with $`\lor`-free consequent that is not in a world fails
  at a world above it.

{stmt}`exists_avoids`

{stmt}`World.cases`

{stmt}`World.linear`

{stmt}`World.running_or_waiting`

{stmt}`World.imp_counter`

The second item is why the schemas _linear_, _delay_ and _wait_ have the
form of a case distinction with an $`\lor`-free conclusion $`D`: take for
$`D` the formula that the world avoids.

Fix a world $`W_0` and a finite set $`\mathcal{V}` of atoms.  For a world
$`W \supseteq W_0` let $`\mathit{pts}(\mathcal{V}, W)` be the set of the
atoms of $`\mathcal{V}` in $`W`.  The _canonical frame_ has as its states
the sets $`\mathit{pts}(\mathcal{V}, W)` of the worlds
$`W \supseteq W_0`, and as the states of its waiting worlds those of the
waiting worlds $`W \supseteq W_0`; we write
$`\mathit{canC}(\mathcal{V}, W_0)` and $`\mathit{canE}(\mathcal{V}, W_0)`.

*Lemma 5.7* (The canonical frame).  PROVED.

* Flat formulas need no assumption of boundedness (by _bounded_).

* Of two worlds above $`W_0`, one contains every flat formula of the other;
  so the canonical frame is a frame.

* Every world above $`W_0` has the atoms of a running world above it.

* If $`U`, $`V` are waiting worlds above $`W_0` and $`U` has every atom of
  $`V`, a waiting world above $`V` has exactly the atoms of $`U`
  (by _delay_).

{stmt}`drop_std`

{stmt}`flat_total`

{stmt}`can_isFrame`

{stmt}`exists_running`

{stmt}`exists_waiting`

*Lemma 5.8* (Truth).  For an $`\lor`-free formula $`A` with atoms in
$`\mathcal{V}`, membership in a running world above $`W_0` is truth at its
running world of the canonical frame, and membership in a waiting world is
truth at its waiting world.  PROVED.

{stmt}`truth_running`

{stmt}`truth_waiting`

*Theorem 5.9* (Completeness for frames).  An $`\lor`-free formula with
atoms in $`\mathcal{V}` that is true in every frame on $`\mathcal{V}` is a
theorem of St.  PROVED.

{stmt}`cirD_of_frames`

{leanStmt cirD_of_frames}

_Proof._  If $`A` is not a theorem, some world $`W_0` avoids $`A`
(Lemma 5.6).  It is running or waiting, and by Lemma 5.8 $`A` is false at
its world of the canonical frame.  $`\square`

# Frames as circuits

Let the signals be the atoms, and let $`\mathit{pos}` be the reading in
which the atom $`p` says that the signal $`p` is stable at $`1`.

*Definition 5.10.*  The _circuit of a frame_
$`(\mathcal{C}, \mathcal{E})` is the set of all shifts of the executions
$`V_0, V_1, \ldots`, where $`V_n` passes through the states of
$`\mathcal{C}` in increasing order, stays for $`n + 1` time units in each
state of $`\mathcal{E}` and for one unit in each other state, and remains
in the last state.  A signal has the value $`1` in $`V_n` at the times at
which $`V_n` is in a state that contains it.

So an execution of the circuit is in one state at each time, the state
grows, every state is passed through, and the time spent in a state is
unbounded over the circuit exactly for the states of $`\mathcal{E}` (and
for the last state).

*Lemma 5.11.*  Let $`E` be a time-invariant set of executions of the
circuit of a frame, and $`s` a time.  An $`\lor`-free formula is forced at
$`(E, s)` if and only if it is true at the running world of each state
that some execution of $`E` is in at time $`s`, and at the waiting world
of each state of $`\mathcal{E}` in which executions of $`E` are at time
$`s` and remain for arbitrarily long.  PROVED (`force_iff_tr`, for every
circuit with nine listed properties, and `frameCircuit_represents`, which
shows that the circuit of a frame has them).

*Corollary 5.12.*  An $`\lor`-free formula forced at the world
$`(\mathsf{all}, 0)` of $`\mathcal{U}_{\mathit{pos}}` is true in every
frame.  PROVED.

{stmt}`trueIn_of_force`

# Completeness

*Theorem 5.13* (Completeness).  The theorems of St are the valid formulas.
PROVED.

{stmt}`stComplete`

{leanStmt stComplete}

_Proof._  Soundness is Theorem 4.7.  Let $`\varphi` be valid.  Then it is
forced at $`(\mathsf{all}, 0)` in $`\mathcal{U}_{\mathit{pos}}`
(Corollary 2.8), and so is the disjunction of its normal form (Lemma 5.2
and Theorem 4.7).  A disjunction is forced at a world only if a disjunct
is: some $`\alpha \in \mathrm{nf}(\varphi)` is forced there.  By
Corollary 5.12, $`\alpha` is true in every frame; by Theorem 5.9 it is a
theorem; by Lemma 5.2 so is $`\varphi`.  $`\square`

The proof used one set of signals and one reading only.

*Corollary 5.14.*  A formula is valid if and only if it has a bound that
solves it for every execution of the signals $`\mathit{At}(\varphi)` under
the reading $`\mathit{pos}`.  PROVED.

{stmt}`unboundedValid_iff_universal`

*Theorem 5.15* (Decidability).  A formula with atoms in $`\mathcal{V}` is
valid if and only if a member of its normal form is true in all frames on
$`\mathcal{V}`.  There are finitely many such frames, and truth in a frame
is decidable, so validity is decidable.  PROVED.

{stmt}`FrameValid`

{stmt}`unboundedValid_iff_frames`

{leanStmt decUnboundedValid}

The decision procedure is a term of Lean's logic, and the kernel can run
it.  For formulas on one or two atoms it answers in seconds; on three
atoms it needs gigabytes of memory, since it goes through all pairs of
sets of states.  The following are decided in this way (`by decide`).
PROVED.

{stmt}`Examples.notValidSomehowElim`

{stmt}`Examples.notValidStd`

{stmt}`Examples.validNotNotStd`

{stmt}`Examples.notValidSomehowImp`

{stmt}`Examples.notValidEM`

{stmt}`Examples.notValidWEM`

{stmt}`Examples.notValidLinear`

*Corollary 5.16.*  The valid formulas have the disjunction property, and
$`\bigcirc\varphi` is valid only if $`\varphi` is.  PROVED.

{stmt}`Circuits.disjunction_property`

{stmt}`somehowAdmissible`

These are (i) and (ii) of Proposition 4.1 of {cite}`Mendler2000`, for the
logic of all circuits.  Both follow from Corollary 5.14: for one reading
they are immediate from the definition of validity (Section 7).

# The finite model property

{cite}`FairtloughMendler1997` prove that PLL has the finite model property
(Theorem 4.6).  St has it too, and for a formula on given atoms one finite
model is enough.  Call a world of a frame on $`\mathcal{V}`, together with
its frame, a _point_ if no waiting world of the frame is in the last
state; order the points of one frame as its worlds.  Let
$`\mathcal{K}_{\mathcal{V}}` be the constraint model whose worlds are the
nonempty sets $`U` of points that are closed under later points, with
$`U \mathrel{R_i} V` when $`V \subseteq U`, with $`U \mathrel{R_m} V` when
$`V` is $`U` or the set of the points of $`U` that are maximal or lie
above a waiting point of $`U`, and with no fallible world; an atom holds at
$`U` if it is true at every point of $`U`.

*Theorem 5.17* (Finite model property).  A formula with atoms in
$`\mathcal{V}` is valid if and only if it is forced at every world of
$`\mathcal{K}_{\mathcal{V}}`; and a formula that is not valid fails at a
world of a finite constraint model in which every valid formula is forced
everywhere.  PROVED.

{stmt}`canonicalModel`

{stmt}`finiteModelProperty`

{leanStmt finiteModelProperty}

# Certificates against validity

The procedure of Theorem 5.15 is too slow for the kernel beyond small
formulas.  A second decision, with a certificate for each answer, is
faster.  A _certificate_ for a formula $`\varphi` is a list of worlds of
frames, written as finite data, one for each member of the normal form of
$`\varphi`, in order; a Boolean function checks that each is a world of a
frame at which its member is false.  What a certificate shows is that no
member of the normal form is true in all frames.

{stmt}`Run.refutable_iff_frames`

*Theorem 5.18* (Certificates).  The check of a certificate is sound for
that property, by a proof that uses no axiom beyond propositional
extensionality and quotients; the property is the failure of validity; and
a formula that is not valid has a certificate.  So a formula with a
certificate has no derivation in St.  PROVED.

{stmt}`Run.refutes_sound`

{stmt}`Run.refutable_iff`

{stmt}`Run.refutes_complete`

{stmt}`Run.refutes_noDerivation`

The other side is a Boolean function that runs through the frames on the
atoms of each member of the normal form, and no others.

*Theorem 5.19* (A decision that the kernel runs).  It decides validity,
and for every formula one of the two sides answers: the formula is
derivable and the decision says so, or a certificate exists and the
formula is not derivable.  PROVED.

{stmt}`Run.validB_iff`

{stmt}`Run.one_side_answers`

A program outside the logic (written in Lean, not trusted) searches the
frames and prints the certificates; the kernel checks each one.  On a
corpus of fifty formulas, twenty-eight valid and twenty-two not, every
answer is a theorem.  The kernel runs the decision on formulas of up to
three atoms, and not on four within eight gigabytes of memory; it checks
certificates of up to four thousand worlds, in time linear in their size.
For instance, the one world of the frame of states $`\emptyset \subset \{p\}`
in which $`\emptyset` is running refutes $`\bigcirc p \twoheadrightarrow p`:

{stmt}`Run.Corpus.exSomehowElim_refutable`

# The complexity of validity

For $`\lor`-free formulas the frames of Theorem 5.15 can be taken small.

*Theorem 5.20* (Small countermodels).  An $`\lor`-free formula with $`n`
distinct atoms that is not valid is false in a frame whose states are sets
of its atoms and which has at most $`n + 1` states; and an $`\lor`-free
formula that is false in some frame is not valid.  PROVED.

{stmt}`Complexity.SmallCountermodels`

{leanStmt Complexity.Small.smallCountermodels}

{stmt}`Complexity.CountermodelSound`

{leanStmt Complexity.Small.countermodelSound}

_Proof._  By Theorem 5.9 and Theorem 5.13, a formula that is not valid is
false in a frame whose states are sets of its atoms; the states form a
chain, and distinct members of a chain of subsets of an $`n`-element set
have distinct sizes.  The second part is Corollary 5.12, with
Corollary 2.8.  $`\square`

The bound $`n + 1` is attained.  With
$`F(A, x) = ((x \twoheadrightarrow A) \twoheadrightarrow x) \twoheadrightarrow x`,
the formula $`F(F(F(\bot, p), q), r)` on three atoms is not valid, is false
at the root of the frame with the four states
$`\emptyset \subset \{r\} \subset \{r, q\} \subset \{r, q, p\}` and no
waiting world, and is true in every frame on its atoms with at most three
states.  The three facts are decided by the kernel, by the Boolean
functions of Theorem 5.19 ($`\mathit{trueInB}(C, E, \varphi)` decides truth in
the frame with the states $`C` and the waiting states $`E`, and
$`\mathit{chains}` lists the chains of a list of states).  PROVED.

{stmt}`Complexity.Cells.peirceStep`

{stmt}`Complexity.Cells.deep3`

{stmt}`Complexity.Cells.deep3_not_valid`

{stmt}`Complexity.Cells.deep3_four`

{stmt}`Complexity.Cells.deep3_three`

Classical validity reduces to validity in St by double negation of the
atoms, in the manner of Glivenko's theorem.  Let $`\varphi^{N}` be
$`\varphi` with every atom $`p` replaced by $`\lnot\lnot p`, and let a
_tautology_ be a formula true under every valuation in the two truth values,
$`\bigcirc` being read as the identity.

{stmt}`Complexity.nnAtoms`

{stmt}`Complexity.cval`

{stmt}`Complexity.Tautology`

*Theorem 5.21* (Negative translation).  For a flat formula $`\varphi`, and
more generally for an $`\lor`-free one, $`\varphi^{N}` is a theorem of St if
and only if $`\varphi` is a tautology; and $`\varphi^{N}` is at most five
times as large as $`\varphi`, the size of a formula being the number of its
nodes.  PROVED.

{stmt}`Complexity.NegTranslation`

{leanStmt Complexity.Glivenko.negTranslation}

{stmt}`Complexity.Glivenko.negTranslation_orFree`

{stmt}`Complexity.size`

{stmt}`Complexity.Glivenko.size_nnAtoms`

{stmt}`Complexity.NegTranslationSize`

{leanStmt Complexity.Glivenko.negTranslationSize}

_Proof._  In a frame whose largest state is $`T`, at every world
$`\lnot p` is true exactly when $`p \notin T`, since the running world of
$`T` lies above every world; so $`\lnot\lnot p` is true exactly when
$`p \in T`, and by induction on $`\varphi`, $`\varphi^{N}` is true at a
world exactly when $`\varphi` is true under the valuation $`T`.  So
$`\varphi^{N}` is true in every frame when $`\varphi` is a tautology, and is
then a theorem by Theorem 5.9; conversely, a theorem is true in the frame
with the single state $`\{p \mid v(p)\}` for each valuation $`v`.  The size
is $`\varphi` with four nodes added for each occurrence of an atom.
$`\square`

The hypothesis that $`\varphi` have no $`\lor` is needed: $`p \lor \lnot p`
is a tautology, and its translation is not valid.  PROVED.

{stmt}`Complexity.Cells.exclMid_taut`

{stmt}`Complexity.Cells.exclMid_nn_not_valid`

The two theorems give the complexity of validity for $`\lor`-free
formulas, by an argument that is not mechanised: the mechanisation has no
notion of complexity class, and in its register the statement is OPEN.
Validity of $`\lor`-free formulas is coNP-complete.  It is in coNP: by
Theorem 5.20 a formula that is not valid has a refutation of size
polynomial in the formula, a frame of at most $`n + 1` states with its
waiting states, and truth in a frame is computed in time polynomial in the
frame and the formula, by the clauses of Definition 5.3, one subformula at
a time.  It is coNP-hard: by the theorem of {cite}`Cook1971` the classical tautologies form
a coNP-complete set, and so do those built from $`\twoheadrightarrow`,
$`\land` and $`\bot`, since $`A \lor B` may be written
$`(A \twoheadrightarrow \bot) \twoheadrightarrow B`; and by Theorem 5.21 the map $`\varphi \mapsto \varphi^{N}`, computed in
linear time, reduces it to validity.  For formulas with $`\lor` the normal
form can be exponentially long, and the complexity of validity is OPEN.

# Supporting declarations

{lemmaTable nf_ne nf_orFree nf_atoms Tr.mono exists_avoids World.cases World.linear World.running_or_waiting World.imp_counter drop_std flat_total can_isFrame exists_running exists_waiting truth_running truth_waiting force_iff_tr frameCircuit_represents trueIn_of_force exists_derivable cirD_iff unboundedValid_iff_universal unboundedValid_iff_frames Circuits.disjunction_property somehowAdmissible canonicalModel Examples.notValidSomehowElim Examples.notValidStd Examples.validNotNotStd Examples.notValidSomehowImp Examples.notValidEM Examples.notValidWEM Examples.notValidLinear Complexity.Small.smallCountermodels Complexity.Small.countermodelSound Complexity.Cells.deep3_not_valid Complexity.Cells.deep3_four Complexity.Cells.deep3_three Complexity.nnAtoms Complexity.Glivenko.negTranslation Complexity.Glivenko.negTranslation_orFree Complexity.Glivenko.size_nnAtoms Complexity.Glivenko.negTranslationSize Complexity.Cells.exclMid_nn_not_valid}
