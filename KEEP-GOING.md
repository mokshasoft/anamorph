# Keep-going mode

How an agent works when the user says "keep going", or leaves the session to run (lunch, overnight).
The mode is on only when the user turns it on, and off when the user says so; in an ordinary
session, checking in is fine.

## 1. The only stops

Work continues until one of these, and nothing else:

1. **The plan is finished**: every item of the current plan (`plans/`) done, its gates green, and
   the plan's closing steps carried through up to the user's approval.
2. **A principled blocker**: a question whose answer changes what gets built, which neither the
   plan, its recorded decisions nor the goal settles.

A principled blocker is floated to the user, after every piece of work it does not block is done,
as:

- **the fork**: what has to be decided, and why the plan and its decisions do not already settle
  it;
- **the options**, each with whether it is the principled answer and why, what it costs in
  assurance, in output quality and in work, and whether it touches what the tool emits or is proof
  only;
- **a recommendation**: the option to take, and why;
- the question itself in its own final paragraph.

It is never "should I keep going?", "should I do A then B, or B then A?", "want me to do X next?", or
a status report in place of the next step.

## 2. Not stops

None of these ends a turn or asks a question:

- a finished sub-task, item or "clean boundary";
- the size of what is left: a large, multi-session proof, a long cascade, a big blast radius;
- the length of the session, or how much has already been done;
- choosing which of several required tasks comes first: pick by the plan and start;
- a measurement, a corpus run or a gate that takes long: start it in the background, work on what
  it does not touch, and read it when it ends;
- an ordinary obstacle: a type error, a stuck reduction, a missing import, a failed `refl`;
- a job killed for memory: wait about 10 minutes and run it again (§4).

## 3. How the work moves

- Take the principled fix over the smallest diff, and at a design fork the option with the highest
  assurance. A wrong semantics is changed, not worked around. Record the decision in the plan.
- Test before proving: look for a counterexample (corpus metrics, a prototype, a random test)
  before a long proof, and add a test for each bug found.
- Statements first, then proofs. Once a template is validated, apply it to every remaining case.
- Commit when green, and push each commit at once: the remote is the backup. No session or
  provenance trailer in commit messages.
- Keep the development fast. Green means the cheapest checks that settle the change: per-file
  checks of what changed, the tests it affects, round trips of only the programs whose output
  changed. The full gate runs only where it really matters: when a branch merges. Never before an
  ordinary commit, never "to be safe".
- `HANDOFF.md` (untracked, never committed) gets its RESUME block rewritten after every milestone:
  committed state, what is running, the exact next steps. The session can end at any moment.
- Report as a ledger against the plan at the end or at a real blocker, not along the way.

## 4. The machine

- Every Agda or agda2hs run is capped (a systemd user scope of 3.3 GB, the heap 600 MB below it, as
  `formal/check.sh` does), so two sessions share the machine. Memory pressure between them is
  normal, not a reason to stop. Processes the agent did not start are never stopped.
- A job killed for memory is rerun after about 10 minutes, without asking. Finished modules keep
  their interfaces, so the rerun resumes.
- A module killed on a clear machine, or needing more than the cap, is a performance problem in the
  patch: rework it (no `with`, no `where` blocks, implicits written out, `using` on module
  applications, big facts as module parameters rather than definitions). Splitting a file is the
  last resort.
- Check per file while developing and before a commit; the full gate only at a merge (§3).
- Output worth keeping (logs, corpus runs, intermediate results) goes in the agent's own temporary
  directory or the project, never under `/tmp`.

## 5. The reminder

When the mode is turned on, the agent starts a session cron job that prompts it again every 30
minutes (Claude Code's `CronCreate`, on off-minutes such as `13,43 * * * *`), so that a turn that
ended early is picked up. Its prompt says: keep-going mode is on until the user turns it off; read
`HANDOFF.md`'s RESUME block and this file; continue the next unfinished item; commit when green and
push at once; stop only at the stops of §1; if work is already in progress, just continue it; never
delete this job unless the user says the mode is off.

- The job lives only in its session. When a session is resumed or restarted with the mode on, the
  agent creates it again (after `CronList`, so there is only one).
- Only the user ends it: when the user says keep-going mode is off, the agent deletes it
  (`CronDelete`). A recurring job expires after 30 days; the agent renews it if the mode is still
  on.
