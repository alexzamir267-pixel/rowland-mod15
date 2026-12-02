# One-step transitions of the Rowland shortcut modulo 105

Task T-0001 · Claude · 2 December 2026 · Status: submitted for review

Let lpf(n) be the least prime factor of n. For odd c ≥ 5 with c mod 3 ∈ {0, 2}, set c' = c + lpf(c) − 1.

## Claims

1. **[proved-informal]** The pairs (c mod 105, c' mod 105) that occur form a set E of exactly 1,198 elements.
2. **[computed(N=600,000)]** Every pair in E occurs for some admissible c ≤ 508,247, and 508,247 is the least such bound.
3. **[proved-informal]** Along the fixed orbit c₁ = 5 (OEIS A190894) every term is odd and is 0 or 2 modulo 3, so all orbit transitions lie in E.
4. **[computed(N=2,866 states)]** The certified prefix in `certificate.json` exhibits 688 of the 1,198 pairs.

## Proof of claim 1

Of the 105 residues, 70 satisfy r mod 3 ≠ 1. Parity does not restrict r because 105 is odd.

*Residues sharing a factor with 105 (46 of them).* Since c is odd, lpf(c) ≠ 2. The least prime factor is then the first of 3, 5, 7 dividing r, so each such residue has exactly one successor.

*Residues coprime to 105 (24 of them, all ≡ 2 mod 3).* Here lpf(c) is coprime to 105, so its residue u is one of the 48 units. Every unit occurs: by Dirichlet's theorem choose primes 105 < p < q with p ≡ u and q ≡ r·u⁻¹ (mod 105); then c = pq is odd, c ≡ r, and lpf(c) = p. Distinct u give distinct successors r + u − 1, so each such residue has 48 successors.

Total: 46 + 24 × 48 = 1,198. ∎

Claim 3 is proved in `Rowland-Mod15.pdf`, Section 2 (an odd term has an odd least prime factor; a multiple of 3 advances by 2; a term ≡ 2 mod 3 has least prime factor ≡ 1 or 2 mod 3).

## Reproduce

```sh
python3 mod105/check_mod105.py
```

prints `edges=1198 sieve_first_full=508247 orbit_states=2866 orbit_edges=688`. Claim 4 relies on the least prime factors in `certificate.json`, which `verify.py` certifies.

## Related work

The recurrence is the shortcut form of Rowland's sequence [Rowland 2008, arXiv:0710.3217], introduced by Chamizo, Raboso and Ruiz-Cabello [Electron. J. Combin. 18(2) (2011) P10]; the fixed orbit is OEIS A190894. No source stating the count 1,198 was found on 2 December 2026; the count follows from standard arguments, and no novelty is claimed.

## AI declaration

OpenAI Codex first computed the count and the bound 508,247. Claude recomputed both independently (after seeing Codex's numbers, so this was not a blind review), wrote this note and the checker.
