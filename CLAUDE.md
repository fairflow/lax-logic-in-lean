# lax-logic-in-lean — instructions for Claude Code

Keep this file SHORT and stable. Detail lives in `HANDOFF.md` (standing
handover, append dated §s, never rewrite), `docs/next-session.md` (live
threads), `docs/calculus-map.md` (THE provenance reference: read it before
asserting which proof system a result belongs to), `TOOLS.md` (the tool
register, rule 4) and `METHOD.md` (the conjecture → statement → test →
proof pipeline, rule 7).

## Core rules

General and tool rules (Lean verdicts, worktrees, lake, gates, delivery)
live in the rulebook, fairflow/gtd `rules/`, and are shown when you use
the tool. This file holds this repo's own rules and marks what it refines.


1. **Machine-checked mandate** (refines lean-1, lean-2, lean-3 of the gtd
   rulebook: PROVED / REFUTED / OPEN, no sorried theorems). Here the axiom
   pin is `#axioms_within`, built on `collectAxioms`, the only sound
   oracle; pins in `docs/pins.md`. `sorry` bodies only in `wip/` blueprint
   files by explicit direction.
2. **Register.** Standard proof-theoretic language; lemmas as displayed
   formulas; no invented jargon.
3. **The reference set is R.** The open-ended ρ-catalogue is the only
   reference set for classes, tables and presentation; a cell outside
   every known class is written ∉R.
4. **Tools.** `TOOLS.md` is the register of the recommended tools, each
   with a version cell; consult it before reaching for one and update it
   in the same commit as any behavioural change. Never drive discovery
   through the decidability theorem (`decideFuel`): its bounds are
   infeasible.
5. **Branches** (refines push-1; worktree rules are lake-1 and wt-2 of the
   rulebook). `claude/…` branches are LOCAL ONLY, never pushed (a cloud
   session asks Matthew before pushing its assigned branch); a campaign pushes with
   `scripts/campaign-push.sh <branch>` (explicit refspec; the pre-push
   hook in `scripts/hooks/` enforces it, install with
   `scripts/install-hooks.sh`).
6. **Delivery** (refines ring-4, ring-5: inline short content, documents
   tracked and pushed). Publish a document as an Artifact ONLY if the same
   document is tracked in git; otherwise deliver a link to the pushed
   file, with a reminder to pull before viewing.
7. **Proof requests** follow `METHOD.md`: formal statement first; a
   refutation stage by rule 9; only a surviving statement gets a proof
   build; a disproof is a result and starts the next refinement cycle.
8. **Fragment first.** Every result of a modal route is proved for the
   ◯-free fragment FIRST (the IPC instance, where the theorem is textbook
   and design faults show at a tenth of the cost), then for PLL.
9. **No brute-force refutation campaigns.** A refutation stage is
   answered from the structure of the rules with a few DESIGNED witness
   cells (two or three per case), never by enumerating a formula space or
   replaying a corpus against a new design. Extensional sweeps exist only
   for cell-level campaigns over a statement already fixed (the tables
   and databases), per `METHOD.md` §2.

## Discipline

- Verdicts are three-valued, `pass`/`fail`/`flag`; `fail` only on a
  certificate; a `flag` is re-run at a raised budget, never dropped.
- Never build a simpset or table from an unproved cell (`RwRule.ok`, the
  DB's `ok`; keep their pins).
- Runs are bounded (heavy-1) and `lake exe` follows lake-2; compiled code
  is wanted for search (Matthew, 2026-10-21). (refines lake-2) Builds of
  the family module cost 25 minutes: test bodies on
  an `unsafe` copy and edges on the bench before paying for one.
