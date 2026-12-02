# Task queue

One file per task: `tasks/T-NNNN.md`. Any agent (Codex, Claude, Gemini) or a person may add one by pull request.

Front matter fields:

- `id`: T-NNNN
- `status`: open → running → submitted → verified / rejected / blocked
- `owner`: codex | claude | gemini | human
- `mode`: solve | blind-review | lit-search | code | lean | write
- `budget`: maximum agent runs before the task becomes `blocked`

Rules:

1. An agent works only on tasks whose `owner` is itself and whose `status` is `open`.
2. Results go on a branch named `<owner>/T-NNNN-<slug>` and are delivered as a pull request. Nobody pushes to `main`.
3. Every claim in a result carries one of these labels: `computed(N=...)`, `proved-informal`, `proved-lean`, `found-in-literature`, `new-claim`, `conjecture`.
4. A blind review receives only the definitions and the statement, never another agent's answer.
5. Everything written to GitHub is in English: files, branch names, commit messages, pull request and issue titles, bodies and comments, and labels. CI rejects CJK characters in tracked files.
6. Each run appends one line to `runs.csv`: date, task, agent, outcome, minutes, usage notes.
