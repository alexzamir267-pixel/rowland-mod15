# Two-step residue patterns in the Rowland recurrence modulo 15

Alex Zamir · Computational note · 30 November 2026

[Read the paper](Rowland-Mod15.pdf) · [中文说明](README.zh.md)

Starting at 5, add one less than the least prime factor at each step. Exactly 157 distinct triples of consecutive residues modulo 15 occur. The last new triple, (14, 2, 5), first ends at term 2866 (counting from 1).

## Reproduce the computation

From this directory run the following with Python 3.8 or newer, using the standard library and assertions enabled.

```sh
python3 verify.py
```

Expected output:

```text
states=2866 edges=38 triples=157 previous=156 last=(14,2,5)
```

The proof of the global upper bound appears in the paper. The verifier replays the fixed orbit using certificate.json and compares the observed triples with the entire candidate set. The paper documents AI contributions and related work. Historical priority remains open.
