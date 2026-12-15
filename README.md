# Residue patterns in the Rowland prime-generating recurrence

Alex Zamir

Starting at 5, add one less than the least prime factor at each step: 5, 9, 11, 21, 23, 45, 47, … (OEIS A190894). This repository studies which patterns of consecutive residues modulo small numbers this orbit produces, and when the last one first appears. Every result is either checked by the Lean 4 proof kernel or replayed by a script in continuous integration, and every result was reviewed by a second AI model.

## Results

| Release | Paper | Main results |
|---|---|---|
| Draft after v2.0.0 (13 December 2026) | [Residue windows of the Rowland shortcut orbit for small moduli, current draft](paper/residue-windows.pdf) ([source](paper/residue-windows.md)) | Adds Proposition 7f (two more families of excluded length-4 windows) with exact projection criteria proved in Lean, and lengths 5 to 7 for the smallest moduli; independent reviews of these additions are pending (see `STATUS.md`) |
| v2.0.0 (4 December 2026) | [Residue windows of the Rowland shortcut orbit for small moduli](https://github.com/alexzamir267-pixel/rowland-mod15/releases/download/v2.0.0/residue-windows.pdf) | One-step transitions mod m are exactly an explicit graph E(m); 13 window sets determined exactly with their first-coverage states; 63 triples mod 5 by a projection from mod 15; a family of excluded length-4 windows |
| v1.0.0 (30 November 2026) | [Two-step residue patterns modulo 15](Rowland-Mod15.pdf) | Exactly 157 triples of consecutive residues mod 15 occur; the last, (14, 2, 5), first ends at state 2,866 |

**Separate preprint.** [Separated Repeated Prime Blocks in Rowland's Recurrence](paper/separated-blocks.pdf) ([LaTeX source](paper/separated-blocks.tex)) constructs, for every length L, a word of L distinct odd primes repeated with one prime in between, for suitable starting values; it bears on the question in the remark following Corollary 3.4 of Chamizo, Raboso and Ruiz-Cabello (no priority claim).

Each claim in the papers carries a label: `proved-lean` (checked by the Lean 4 kernel), `proved-informal` (a written proof), `computed(N=...)` (an exact finite computation), or `conjecture`. Results whose independent review is still pending are marked in the text.

## Reproduce

Python 3.8 or newer, standard library only:

```sh
python3 verify.py                     # mod 15 theorem: states=2866 edges=38 triples=157 previous=156 last=(14,2,5)
python3 families/check_families.py    # window theorems verified: 14; open rows checked: 5
python3 mod105/check_mod105.py        # edges=1198 sieve_first_full=508247 orbit_states=2866 orbit_edges=688
bash lean/checks/run.sh               # all Lean proofs (Lean 4.24.0, core only, no sorry)
```

The full list of commands with expected outputs is in Section 9 of the v2.0.0 paper. All of them run on every commit in `.github/workflows/verify.yml`. The orbit is rebuilt from `certificate.json` (2,866 states) and `certificate_ext.json` (5,000 states), which hold primality certificates for every least prime factor.

## Repository layout

**Results** (what a reader needs):

- `paper/`, `Rowland-Mod15.pdf`: the papers.
- `verify.py`, `certificate.json`, `certificate_ext.json`: the certified orbit.
- `lean/`: Lean 4 proofs.
- `onestep/`, `mod105/`, `families/`, `lift/`, `window/`, `admissible/`, `sepblocks/`: checkers, each with a `NOTE.md` stating its claims.
- `lit/`: literature check.

**Lab** (how the results were produced; not needed to read or check them):

- `AGENTS.md`: how Claude, Codex and Gemini work together.
- `tasks/`: the task queue, one file per task, and `tasks/runs.csv`, a log of agent runs.
- `reviews/`: independent reviews and recomputations by a model other than the author.
- `STATUS.md`: progress on every task.

## How this was made

The work was done by AI models (OpenAI Codex, Anthropic Claude, Google Gemini) through the task queue above, directed by Alex Zamir. Each result is produced by one model and reviewed or recomputed by another; Section 11 of the v2.0.0 paper lists who did what. No result is claimed to be new; see Section 8 of the paper for related work.
