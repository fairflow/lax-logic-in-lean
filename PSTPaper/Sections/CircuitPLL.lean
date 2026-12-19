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

#doc (Manual) "Circuit-PLL without the Modality" =>

The first class of circuit models of {cite}`FairtloughMendler1997` (§7.1)
is built from a single timing diagram: the worlds are intervals of time,
and an atom holds on an interval when its signal is constantly $`1` there.
The theory of these models is called Circuit-PLL there; the authors list
formulas that are valid in it, among them some that are not closed under
substitution, and ask whether it has a complete axiomatisation.
Circuit-PLL is a different logic from St, in which an atom says that its
signal is stable from some time on.  This section treats its fragment
without $`\bigcirc`.

In the proof of their Proposition 7.3, which shows the fragment decidable,
{cite}`FairtloughMendler1997` reduce validity in the models of timing
diagrams to a semantics on words.  We mechanise that semantics.  The
reduction itself, that a $`\bigcirc`-free formula is valid in the models of
all timing diagrams if and only if it is valid on words, is their argument,
and it is not mechanised: the results of this section are about
Circuit-PLL only through it.

# Words

*Definition 11.1.*  A _word_ is a nonempty finite list of _states_, a state
being a finite set of atoms.  A _factor_ of a word is a nonempty contiguous
part of it.  An atom holds at a word if it is in every state of the word;
$`\land` and $`\lor` are read at each word, and $`\bot` holds at none; an
implication holds at a word if at every factor of the word at which the
antecedent holds the consequent holds too.  A $`\bigcirc`-free formula is
_valid_ if it holds at every word.

{stmt}`CircuitPLL.Holds`

{stmt}`CircuitPLL.CValid`

Here $`\mathit{IsInfix}(u, x)` says that $`u` is a contiguous part of $`x`.
The clause for $`\bigcirc` is a placeholder that makes the definition
total; every statement below is about $`\bigcirc`-free formulas.  The words,
ordered by the relation of being a factor, form a Kripke frame, and truth
is persistent along it.  A word of length at least two has two maximal
proper factors: the word without its first state, and the word without its
last.

*Theorem 11.2* (Soundness of intuitionistic logic).  The $`\bigcirc`-free
theorems of intuitionistic propositional logic, and of PLL, are valid.
PROVED.

{stmt}`CircuitPLL.IPCSound`

{leanStmt CircuitPLL.Results.ipcSound}

{stmt}`CircuitPLL.LaxIPLSound`

The second statement follows from the first, PLL being conservative over
intuitionistic logic ({ncite}`FairtloughMendler1997`, Theorem 2.4).

# The schemes of Fairtlough and Mendler

{cite}`FairtloughMendler1997` name, as valid in Circuit-PLL, the
following $`\bigcirc`-free formulas: the formula of Gabbay and de Jongh in
three variables, Scott's formula, and $`\lnot\lnot p \twoheadrightarrow p`
for atoms $`p`.

{stmt}`CircuitPLL.gdj`

{stmt}`CircuitPLL.scott`

{stmt}`CircuitPLL.nnAtom`

*Theorem 11.3.*  For $`\bigcirc`-free $`L`, $`M`, $`N`, these formulas are
valid.  PROVED.

{stmt}`CircuitPLL.GdJValid`

{leanStmt CircuitPLL.Results.gdjValid}

{stmt}`CircuitPLL.ScottValid`

{leanStmt CircuitPLL.Results.scottValid}

{stmt}`CircuitPLL.NNAtomValid`

{leanStmt CircuitPLL.Results.nnAtomValid}

_Proof._  For the formula of Gabbay and de Jongh, take a shortest word
$`x` at which the antecedent holds and $`L \lor M \lor N` does not.  There
are proper factors at which $`L` holds and $`M \lor N` does not, at which
$`M` holds and $`L \lor N` does not, and at which $`N` holds and
$`L \lor M` does not; each lies in one of the two maximal proper factors of
$`x`, at which $`L \lor M \lor N` holds by minimality, and persistence gives
a contradiction in each case.  For Scott's formula: if
$`\lnot M \lor \lnot\lnot M` fails at $`x`, two adjacent states $`c`, $`d`
of $`x` differ in whether $`M` holds at them; at the factor $`c\,d` the
antecedent fails, and so it fails at $`x`.  An atom $`p` satisfies $`\lnot\lnot p` at a word exactly
when it is in every state.  $`\square`

# Split and substitution

*Proposition 11.4.*  The schema _split_ is not valid: an instance of it
fails at the word $`\{q\}\,\{p\}\,\{r\}`.  And validity is not closed under
substitution: $`\lnot\lnot p \twoheadrightarrow p` is valid, and its
instance $`\lnot\lnot(p \lor q) \twoheadrightarrow p \lor q` fails at the
word $`\{p\}\,\{q\}`.  PROVED.

{stmt}`CircuitPLL.splitPQR`

{stmt}`CircuitPLL.SplitFails`

{stmt}`CircuitPLL.SplitNotValid`

{stmt}`CircuitPLL.nnOr`

{stmt}`CircuitPLL.NNOrFails`

{stmt}`CircuitPLL.NotSubstClosed`

At the word $`\{q\}\,\{p\}\,\{r\}`, $`\lnot p` holds at the factors
$`\{q\}` and $`\{r\}` and at no other, and each of them has one of the
disjuncts $`q`, $`r`; neither disjunct holds at both.  The two failures are
decided by the kernel.

*Theorem 11.5* (Incomparability).  On $`\bigcirc`-free formulas,
validity on words and derivability in St are incomparable:
$`\lnot\lnot p \twoheadrightarrow p` is valid on words and is not a theorem
of St, and the instance of _split_ above is a theorem of St and is not
valid on words.  PROVED.

{stmt}`CircuitPLL.Incomparable`

{leanStmt CircuitPLL.Results.incomparable}

# Decidability

*Theorem 11.6* (Decidability).  A $`\bigcirc`-free formula that is not
valid fails at a word over its atoms whose length is at most
$`2^{2^k}`, where $`k` is the number of its subformulas, counted with
repetition; and validity is decided by a Boolean function that checks the
words up to that length.  PROVED.

{stmt}`CircuitPLL.Decide.bound`

{stmt}`CircuitPLL.ShortRefutation`

{leanStmt CircuitPLL.Decide.shortRefutation}

{stmt}`CircuitPLL.Decide.cvalidB`

{stmt}`CircuitPLL.Decides`

{leanStmt CircuitPLL.Decide.decides}

_Proof._  Call the set of subformulas of $`\varphi` that hold at a word its
_profile_.  The profile of a word of length at least two is determined by
the profiles of its two maximal proper factors, and equals the profile of
the word without its first state when that profile is contained in the
profile of the word without its last.  Let the _type_ of a word be the set
of the profiles of its nonempty final segments.  Two words with the same
type keep the same type when the same word is appended to both, and the
profile of a word is the least member of its type.  So the part of a
refuting word between two prefixes with the same type can be cut out, and
a shortest refuting word has at most as many prefixes as there are sets of
profiles.  $`\square`

This is the argument of {cite}`FairtloughMendler1997` that the set of words
at which a formula holds is a regular language, in the form of a right
congruence of finite index; that the set is regular in the sense of
automata theory is not stated in Lean.  The bound is a tower of
exponentials, and the decision is not meant to be run.

A complete axiomatisation of Circuit-PLL, with or without $`\bigcirc`,
remains OPEN.  {cite}`FairtloughMendler1997` describe the
$`\bigcirc`-free fragment as the intermediate logic of the frames of words
under the factor relation, extended by $`\lnot\lnot p \twoheadrightarrow p`
for atoms $`p`; we have found no axiomatisation of that logic in the
literature.

# Supporting declarations

{lemmaTable CircuitPLL.CValid CircuitPLL.Results.ipcSound CircuitPLL.Results.laxIPLSound CircuitPLL.Results.gdjValid CircuitPLL.Results.scottValid CircuitPLL.Results.nnAtomValid CircuitPLL.Results.splitFails CircuitPLL.Results.splitNotValid CircuitPLL.Results.nnOrFails CircuitPLL.Results.notSubstClosed CircuitPLL.Results.nnAtom_not_St CircuitPLL.Results.splitPQR_St CircuitPLL.Results.incomparable CircuitPLL.Decide.bound CircuitPLL.Decide.shortRefutation CircuitPLL.Decide.decides}
