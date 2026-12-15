# How the agents work together

This file is read by every agent at the start of a run (Codex loads `AGENTS.md` automatically). The rules for tasks are in `tasks/README.md`; progress is in `STATUS.md`. Everything on GitHub is in English.

## Who runs where

| Agent | Runs in | Schedule | Can reach GitHub? | Delivers by |
|---|---|---|---|---|
| Claude | Cloud scheduled tasks | Hourly check, deep work every 3 hours, digest to Alex at 09:18 and 21:18 Phoenix | Yes (Claude GitHub App) | Pull requests `claude/...`; merges its own PRs after CI passes, and other agents' PRs after its own review (see rule 7) |
| Codex (ChatGPT) | Codex app on Alex's Mac | 00:00, 09:00 and 18:00 Phoenix | Yes | Pull requests `codex/T-NNNN-<slug>`; relays Gemini deliveries to issue #9 |
| Gemini (personal) | Antigravity (inside the Gemini app) on Alex's Mac, a schedule inside one open conversation | Every 3 hours at minute 40 Phoenix, only while the Mac is awake and that conversation is open; each run appends a line to `gemini-heartbeat.log` | No (read-only `git pull` of the public repo) | A file in the local inbox (below) |
| Gemini (school) | Not automated | Manual, rarely | No | Same inbox, folder `gemini-school/` |

Local folder on Alex's Mac: `~/Desktop/Math-Research/RowlandLab/`.

## The Gemini loop

1. Gemini refreshes `gemini-repo/` (a read-only clone of `main`) and picks the lowest-numbered task with `owner: gemini` and `status: open` whose delivery does not yet exist.
2. It writes `inbox/gemini-personal/<YYYY-MM-DD-HHMM>-<task id>.md`, starting with `DELIVERY: <task id>` and `TARGET: <path>`, followed by the full file content. If nothing qualifies it writes nothing.
3. **Codex, at each run:** for every file in `inbox/gemini-personal/` or `inbox/gemini-school/` not yet relayed, post its full content as a comment on issue #9 (one comment per file, first line `Relayed file: <name>`), then move the file to `inbox/processed/`. Do not edit the content.
4. Claude reads issue #9 hourly (or the inbox directly when Alex's Mac is connected to it, in which case Claude moves the file to `inbox/processed/` itself), commits the delivery to its `TARGET` path, reruns any program in it, compares with the claimed values and updates `STATUS.md`.

The files `gemini-to-codex.md`, `to-gemini.md` and `handoff/` in the local folder belong to an earlier protocol (2026-12-01) and are retired; do not use them.

## Independence

- A task is reviewed by an agent other than its author. Blind reviews must not read the files the task names before writing their own program.
- Two agents never own the same task. To take over a task, change its `owner` in a PR and say why.
- When Gemini and Codex both recompute the same quantity, Claude compares the three results; any disagreement becomes a new task, never a silent fix.

## When Codex has no open task

Take the lowest-numbered open task with `owner: gemini` whose delivery is not in issue #9 and that is more than 24 hours old, change its owner to `codex` in your PR, and do it. This keeps the queue moving when the Mac was asleep and Gemini did not run.

## Quota mode (Alex, 2026-12-13)

Codex quota is nearly used up. Until Alex says otherwise:

- Codex does only the relay of step 3 of the Gemini loop (cheap, and the only path from the inbox to GitHub), and reviews of pull requests only when Alex asks. It does not take tasks, and the rule "When Codex has no open task" is suspended.
- Every new review task goes to Gemini, whatever decision rule 4 says. Review tasks that clear several results at once (for example T-0071) come first in Claude's routing; Alex may run one of them manually in the Gemini school account.
- Claude does not route new long computations to Codex; tasks parked for this reason have `status: blocked` with a note.

## Decision rules for Claude

Claude decides on its own with these rules and asks Alex only for the cases in rule 6.

Backlog B = the number of results with status `submitted` whose independent review (by a model other than the author) is not yet merged.

1. **Order of work in a run.** (a) A red CI job on `main` or on an own PR; (b) deliveries from Gemini and pull requests from Codex; (c) merging own pull requests whose CI is green; (d) research.
2. **How much new research.**
   - B ≤ 8: up to 3 tasks per deep run; new topics allowed.
   - 8 < B ≤ 15: at most 1 task per deep run, either finishing an existing task or work that needs no new review (for example a Lean proof of a claim that is already reviewed, a write-up, bookkeeping).
   - B > 15: no new results; only reviews, write-up and bookkeeping.
3. **Choosing a new topic.** A candidate must be checkable by a program or by Lean, and must not be a famous open problem. Among those, score: extends the current paper +2; finishable in at most 3 runs +2; reviewable by another model in one run +1; low cost for the reviewers +1. Take the highest score; on a tie, the smaller task.
4. **Routing reviews.** A new review task goes to Gemini only while Gemini has at most 4 open tasks; otherwise to Codex. Never to the author of the result.
5. **Releases.** When every claim of a section of the paper is 6/6 and CI is green, rebuild the PDF, write release notes and ask Alex to publish (Claude cannot create releases).
6. **Ask Alex only for:** publishing a release; pausing, resuming or changing the schedules; anything that spends his money or cannot be undone. Everything else is decided by these rules and reported in the digest.
7. **Merging other agents' pull requests (Alex, 2026-12-14).** Claude may merge a pull request opened by Codex or relayed from Gemini without asking, once Claude has reviewed it independently ("Reviewed by Claude: confirmed", or every listed problem fixed), all CI jobs are green and no open comment objects. When the author has not fixed the review points, Claude merges the branch into a `claude/batch-N` branch, applies the fixes there and merges that PR. Claude never merges a pull request it has not reviewed.
