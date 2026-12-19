# PST: notes on the method

Each place where the skill `calculus-campaign` was wrong, silent or unclear,
and what was done there.  Kept to what would change the skill's text.

1. **Both shorter paths at once.**  "Two shorter paths" treats "already
   mechanised" and "designed, not adopted" as alternatives.  Here both hold:
   the calculus was designed in this repository and proved sound and
   complete a day before the campaign.  Done: one `record.md`, with the
   template's §4 (the measure and the truth lemma) answered as "no search;
   correctness rests on these three lemmas", and a section added (§9) for
   the campaign's goals, which the template has no place for.

2. **A semantics with a source, a calculus with none.**  The first act asks
   for "the paper, and the version to be read", one paper.  Here the
   semantics has a source (Mendler 2000) and the rules have none.  Done:
   the first entry of `decisions.md` names the source by what it is the
   source of, and `skeleton.md` lists the numbered results of the paper
   that has the semantics.

3. **The target was open problems of the source.**  "What a campaign
   proves" takes goals from what the literature proves.  Here the standing
   results were already in Lean, and the goals worth having were what the
   source leaves open (an axiomatisation; a conjecture).  The text has no
   rule for an open problem of the source as a goal.  Done: entered as
   goals with the source's item cited as "left open at", screened like any
   statement.

4. **A summary of the session said a message had been sent that had not.**
   The first act's notice to the reviewer was written into `decisions.md`
   with a time before it was sent; the session's context was then
   summarised, and the summary recorded the notice as sent.  The session's
   record showed no such message.  Done: sent, and the entry corrected from
   the record.  For the text: "Told to the reviewer" is filled only after
   the message is in the output, as the template of `decisions.md` already
   says; the operator did not follow it.  A check that would catch it: on
   resuming from a summary, look in the session's record for the message
   before relying on the entry.

5. **A paper was asked for with the campaign.**  The command asked for the
   campaign "and write the paper".  The skill has the tutorial page and the
   closing page, and no place for a paper.  Done: the paper is a
   deliverable beside the closing page, built with the skill `verso-paper`,
   every statement in it a pin; the closing page points at it.

6. **A certifier whose soundness for "what holds" needs an axiom the
   project's list does not allow.**  `reference/certify.md` §3 takes the
   certifier against what holds to be `Certifier Judg Model (fun j => P j →
   False)`, with `P` derivability or validity, and `lean-certify` holds
   every certifier to `Harness.config.axioms`.  Here the passage from a
   finite countermodel to "not valid" is the completeness theorem, which
   uses `Classical.choice`, and the one configuration of the repository is
   another campaign's.  The text is silent.  Done: the certifier certifies
   the finite statement itself (`Refutable`: no member of the normal form
   is true in all frames), within `[propext, Quot.sound]`; the tie to
   validity and to derivability is a theorem of its own (R2, R5), stated
   beside it.  The library's `engine` was not used.  For the text: say
   that `Holds` may be the finite statement the check establishes, with
   the bridge a theorem of Prove, and that this is the form to take when
   the bridge is classical.

7. **Measure the axioms of a check when it is stated, not when it is
   proved.**  Stage 3, step 1 asks that `Holds`, the certificate and the
   type of soundness be "displayed and screened" before the proof.  The
   first form of the check here used Mathlib's `List.toFinset`, which has
   `Classical.choice` in its *definition*: no proof of soundness could have
   been within the certifier's list.  `#print axioms` on the check and on
   `Holds`, run with the screen, showed it in a minute; found after the
   proof, it would have cost the proof.  For the text: add the measurement
   to step 1.

8. **The tutorial page's script is the library's, and a host repository
   pins the library.**  `reference/explore.md` §11 gives the page's format
   through `scripts/tutorial_pins.py` and `#statement`.  A calculus that
   stays inside a project of its own (the third layout) builds against the
   commit of `proof-tools` that project pins; here that commit has neither
   the script nor the command, and the newer command needs
   `Certify.axiomsOf`, also absent.  Done: a stand-in in the campaign's own
   files (labelled `#guard_msgs` tests, and a script that writes the
   page's blocks from them and checks them).  For the text: say what a
   campaign does when the pinned library is older than the format.

9. **A background build whose command ends in `; echo "exit $?"` always
   exits 0.**  The operator read the environment's notice ("exit code 0")
   as the build's result once, and announced a success that was a failure.
   Done: the last lines of the log are read, never the notice.  Not the
   skill's text; a habit worth a line under rule 4 ("read your own check's
   output").

10. **The check of an agent's result can wait behind other work.**  The
    explorer's agent reported at 16:23; the operator checked its files at
    17:14, after the paper.  Nothing rested on them meanwhile, so nothing
    was lost; but the files stood unbuilt in the tree for fifty minutes,
    and a fault in them would have been found that much later.  For the
    text: rule 5 says to build an agent's result before anything is
    recorded; it could say "as it arrives".

## From the agent of stage 1 (the explorer instance), 2026-12-18

Its notes on the skill, as it gave them, shortened.

* **K1.** `reference/explore.md` §5 asks that `candidates` propose every
  move that could apply.  Where a rule takes a formula that the goal does
  not give (`impElim φ`, `orElim φ ψ`, `laxElim φ`), infinitely many moves
  apply.  The text does not say what to propose then.  Done: a finite part
  (formulas from the hypotheses and the goal, and the schemas whose
  instance the goal is), and the file says which.
* **K2.** §6: a comment on the line below a pattern line is taken into the
  offered line.  Said for the exercises file; it also bites in the tests.
* **K3.** §10: in one `#guard_msgs` block the `trace:` messages come after
  all the `info:` messages, not in the order of the source.  Not said.
* **K4.** §4 and §12 on S2: the template has `Nonempty` only.  With the
  library's `Der.mapOut_map` and `Att.cert_inj` the map from the family to
  the explorer and both round trips were short.  One idiom cost time:
  `Der.mapOutAll_cons` rewrites only once the premises are a literal list
  (`dsimp only [Move.rule]` between two `simp only`).
* **K5.** §12, "compare longer derivations through a function on them":
  the idiom is not given.  It is `moves_inj (eq_of_beq (by decide
  +kernel))`, because `Cert S` has a lawful `BEq` and no `DecidableEq`.
* **K6.** `reference/adopt.md` §3, "leave both commands in the file, after
  the family": no answer where the family's file is frozen.  Done: `#rules`
  and `#slime` are pinned in the tests.
* **K7.** The rule-table template assumes a source.  On the designed path
  its column "as printed", the second transcription and the kinds of
  divergence have no object.  Done: the record's account of the rules as
  "as stated", and `#rules` pasted whole.

Its findings about the library (`proof-tools` at `3fa25c0`; nothing was
changed, rule 7):

* **L1.** The package's build products in this checkout were older than
  its sources, and `lake env lean` does not look at freshness: the first
  errors were unknown identifiers of the library.  The agent rebuilt them
  (`decisions.md`, 17:34).
* **L2.** The tactic's query says "n moves apply" and "no move applies"
  where it means the candidates.  At `◯p ⊢ p` several moves apply and none
  is a candidate.
* **L3.** No tactic applies a `Tac` at the goal in front of it: the
  judgment is typed again for `apply_script`.
* **L4.** A macro over the tactic's alias needs `set_option hygiene false`.
* **L5.** Dot notation for a move fails where the system is not yet
  determined; `(S := sys)` or a type ascription cures it.
* **L6.** `Explore.Cert S` has `BEq` and no `DecidableEq`.
* **L7.** `rfl` between a script's verdict and a term runs out of
  heartbeats; with a tree's verdict it goes through.
* **L8.** A goal shows the last name of the system's constant (`Att sys
  …`); the name is in pinned messages.

## From the agent of stage 4 (the tutorial), 2026-12-18

Its notes on the skill and on the library's guide, shortened.

* **T1.** `reference/explore.md` §11 is silent on an output of several
  messages (a query, a suggestion, the goals).  Done: `label#k` is message
  `k` of a pin.  `#guard_msgs` lists the `info:` messages before the
  `trace:` messages, so `k` is not the order of the lines of the proof.
* **T2.** "The lines of a proof by `apply_move` are the lines of a script"
  is unclear where `at k` is used: the script of a derivation is read off
  its tree, left to right, and every line of it is at goal 0.  The page
  says so and pins both orders.
* **T3.** §10 and §11 ask for a non-theorem "taken as far as it goes", with
  the refusal shown.  In natural deduction no move is refused at a
  non-theorem: five rules apply at every goal.  What the explorer shows is
  "no proposed move applies", and an attempt that comes back to a goal it
  has had.  The page's part 6 rests on the semantic theorem instead.
* **T4.** A query at a goal with no proposed move is an error, so it cannot
  stand in a file that must elaborate; on the page it is a pin.
* **T5.** A goal `Explore.Der sys j` is printed as the raw term until the
  first move, and as a judgment after.  Neither text says so.
* **T6.** What `#check` prints depends on the namespaces open, so a pinned
  statement is not what a reader sees in a file with other `open` lines.
* **T7.** The library's guide does not say that the judgment, the move and
  a script must be closed terms.

What the library lacks for a tutorial of this calculus (nothing was
changed): a printer of a script through `Explorable.showMove` (`Move` has
no `Repr`; each file declares five lines for it); a tactic that applies a
`Tac` at the goal in front of it; a query that says "no proposed move
applies; these rules apply at every goal" in place of "no move applies",
which a new user reads as "no derivation"; a form of the query that is not
an error; a delaborator for a `Der` goal before the first move.

## The operator's notes after stage 3 (Opus 5.5), 2026-12-18

11. **A pin that passes under `lake env lean` can fail under `lake build`.**
    The lakefile sets Lean options for the library (Mathlib's, among them
    `pp.unicode.fun`) that `lake env lean FILE` does not.  A `#print` of a
    `fun` printed `=>` one way and `↦` the other.  Done: the pin sets the
    option itself (`set_option pp.unicode.fun true in`).  For the text: in
    `reference/explore.md` §10, check every pin by `lake build` of its
    module, not only by elaborating the file.
12. **An agent stopped from outside.**  The first agent of stage 3 was
    stopped at the reviewer's word (credits) before it reported.  Its files
    were committed as left, with a note (`PAUSED.md`), and a second agent was
    told to check them first.  It found one real fault the first agent's own
    log had shown and not acted on (the comparison file of `pstrun` did not
    elaborate).  For the text: rule 5 could say what to do with the files of
    an agent that did not report.

13. **A citation in a brief, written from memory, was wrong** (2026-12-19,
    stage 5).  `brief-5-0.md` attributed a result on the complexity of
    inquisitive logic to Hannula, Kontinen, Virtema and Vollmer (ACM TOCL
    2018).  The literature agent read that paper: it treats independence,
    inclusion and team logic, not InqB, and no complexity class for InqB
    validity was found.  The brief asked the agent to check it, which is
    how it was caught.  For the text: a brief marks each citation it gives
    from memory as such, so the agent checks it rather than builds on it.

14. **Times written without the clock** (2026-12-19, stage 5).  The
    operator wrote "03:40 GMT (the clock)" in the headers of `brief-5-3.md`
    and `brief-5-4.md` without running `date`; the commit is 03:31, and the
    agent of task 4 noticed that its own start, 03:37, came before the
    brief's stated time.  The correction itself first carried a second
    unclocked time.  Both fixed from `date`.  For the text: the briefs'
    template could carry the header line as a command's output (`date`
    pasted by the writer), not as a time typed by hand.  The same slip
    came back three times the same night (04:12 in `statements.md`, 04:58
    in `decisions.md`, 04:59 in `brief-5-8.md`, all minutes after a `date`
    that said otherwise, each caught and fixed).  A rule in the text did
    not stop it; the remedy is mechanical: write the time into the file
    with the command that writes the file (`$(date ...)` in the heredoc),
    never by hand.
