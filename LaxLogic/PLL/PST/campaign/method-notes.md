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
