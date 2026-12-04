# How the agents work together

This file is read by every agent at the start of a run (Codex loads `AGENTS.md` automatically). The rules for tasks are in `tasks/README.md`; progress is in `STATUS.md`. Everything on GitHub is in English.

## Who runs where

| Agent | Runs in | Schedule | Can reach GitHub? | Delivers by |
|---|---|---|---|---|
| Claude | Cloud scheduled tasks | Hourly check, deep work every 3 hours, digest to Alex at 09:18 and 21:18 Phoenix | Yes (Claude GitHub App) | Pull requests `claude/...`; merges its own PRs after CI passes |
| Codex (ChatGPT) | Codex app on Alex's Mac | 00:00, 09:00 and 18:00 Phoenix | Yes | Pull requests `codex/T-NNNN-<slug>`; relays Gemini deliveries to issue #9 |
| Gemini (personal) | Antigravity desktop app on Alex's Mac, background automation | About every 3 hours, only while the Mac is awake and the app is open | No (read-only `git pull` of the public repo) | A file in the local inbox (below) |
| Gemini (school) | Not automated | Manual, rarely | No | Same inbox, folder `gemini-school/` |

Local folder on Alex's Mac: `~/Desktop/Math-Research/RowlandLab/`.

## The Gemini loop

1. Gemini refreshes `gemini-repo/` (a read-only clone of `main`) and picks the lowest-numbered task with `owner: gemini` and `status: open` whose delivery does not yet exist.
2. It writes `inbox/gemini-personal/<YYYY-MM-DD-HHMM>-<task id>.md`, starting with `DELIVERY: <task id>` and `TARGET: <path>`, followed by the full file content. If nothing qualifies it writes nothing.
3. **Codex, at each run:** for every file in `inbox/gemini-personal/` or `inbox/gemini-school/` not yet relayed, post its full content as a comment on issue #9 (one comment per file, first line `Relayed file: <name>`), then move the file to `inbox/processed/`. Do not edit the content.
4. Claude reads issue #9 hourly, commits the delivery to its `TARGET` path, reruns any program in it, compares with the claimed values and updates `STATUS.md`.

The files `gemini-to-codex.md`, `to-gemini.md` and `handoff/` in the local folder belong to an earlier protocol (2026-12-01) and are retired; do not use them.

## Independence

- A task is reviewed by an agent other than its author. Blind reviews must not read the files the task names before writing their own program.
- Two agents never own the same task. To take over a task, change its `owner` in a PR and say why.
- When Gemini and Codex both recompute the same quantity, Claude compares the three results; any disagreement becomes a new task, never a silent fix.

## When Codex has no open task

Take the lowest-numbered open task with `owner: gemini` whose delivery is not in issue #9 and that is more than 24 hours old, change its owner to `codex` in your PR, and do it. This keeps the queue moving when the Mac was asleep and Gemini did not run.
