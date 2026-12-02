# The one-step candidate set E(m) is exact over admissible integers

Task T-0006 · Claude · 2 December 2026 · Status: submitted for review

Let lpf(n) be the least prime factor of n. Call an integer c ≥ 5 *admissible* when c is odd and c mod 3 ∈ {0, 2}; every term of the orbit c₁ = 5, c_{k+1} = c_k + lpf(c_k) − 1 (OEIS A190894) is admissible (`Rowland-Mod15.pdf`, Section 2). For odd m ≥ 3 let E(m) be the candidate edge set of `families/window_coverage.py` (recalled below), and let A(m) be the set of pairs (c mod m, (c + lpf(c) − 1) mod m) over all admissible c.

## Claims

1. **[proved-informal]** For every odd m ≥ 3, A(m) = E(m).
2. **[computed(N=16,543,607)]** For every odd m with 3 ≤ m ≤ 105, admissible c ≤ N_m realise all of E(m), where N_m is the least such bound, listed below. For m = 105 this is the count 1,198 and the bound 508,247 of `mod105/NOTE.md`, recomputed by a different program.

Consequence: any upper bound on orbit windows sharper than walks in E(m) must use more than the facts "c is odd and c mod 3 ∈ {0, 2}" about a single term; for instance the mod 3m projection of T-0003 uses how the mod 3 residue evolves along two steps.

## Definition of E(m)

For a residue r mod m (with r mod 3 ≠ 1 when 3 | m), let g = gcd(r, m).

- If g = 1: the successors are r + u − 1 for every unit u mod m.
- If g > 1, let q₀ be the least prime dividing g: the successors are r + p − 1 for p = q₀ and for every prime p with 3 ≤ p < q₀ and p ∤ m.

## Proof of claim 1

*A(m) ⊆ E(m).* Let c be admissible, r = c mod m, p = lpf(c); p is odd. If 3 | m then r mod 3 = c mod 3 ≠ 1. If g = 1, p ∤ m (p | c and gcd(c, m) = 1), so p mod m is a unit. If g > 1, q₀ | c so p ≤ q₀; if p < q₀ and p | m then p | gcd(c, m) = g, contradicting the choice of q₀.

*E(m) ⊆ A(m).* All moduli used below are pairwise coprime, so the Chinese remainder theorem gives a residue class, and any c ≥ 5 in it works.

- g > 1, p = q₀. Take c ≡ r (mod m), c odd, c ≢ 0 modulo every prime ℓ < q₀ with ℓ ∤ m, and c ≡ 2 (mod 3) if 3 ∤ m and 3 < q₀. Primes ℓ < q₀ dividing m do not divide r, so no prime below q₀ divides c, while q₀ | g | c. Hence lpf(c) = q₀, and c is admissible: if 3 | m then c mod 3 = r mod 3 ∈ {0, 2} by the choice of r; if 3 ∤ m then q₀ ≠ 3 (as q₀ | m), so q₀ > 3 and c ≡ 2 (mod 3) was imposed.
- g > 1, 3 ≤ p < q₀, p ∤ m. Take c ≡ r (mod m), c ≡ 0 (mod p), c odd, c ≢ 0 modulo every prime ℓ < p with ℓ ∤ m, and c ≡ 2 (mod 3) if 3 ∤ m and p > 3. As before lpf(c) = p. Admissibility: if p = 3 then c ≡ 0 (mod 3); if p > 3 and 3 | m, then 3 ∤ r (else q₀ = 3 < p), so r ≡ 2 (mod 3).
- g = 1, u a unit. By Dirichlet's theorem choose a prime P > m with P ≡ u (mod m) and, if 3 ∤ m, P ≡ 2 (mod 3); then a prime Q > P with Q ≡ r·u⁻¹ (mod m) and, if 3 ∤ m, Q ≡ 1 (mod 3). Then c = PQ is odd, c ≡ r (mod m), lpf(c) = P ≡ u, and c ≡ 2 (mod 3) (if 3 | m, because r mod 3 = 2 for a unit r with r mod 3 ≠ 1). ∎

## Table of N_m [computed(N=16,543,607)]

| m | \|E(m)\| | N_m | m | \|E(m)\| | N_m | m | \|E(m)\| | N_m |
|---|---|---|---|---|---|---|---|---|
| 3 | 3 | 77 | 39 | 305 | 98,093 | 73 | 5,204 | 4,918,157 |
| 5 | 18 | 893 | 41 | 1,612 | 456,497 | 75 | 830 | 249,929 |
| 7 | 39 | 2,813 | 43 | 1,777 | 880,163 | 77 | 3,651 | 1,949,159 |
| 9 | 21 | 1,007 | 45 | 306 | 72,311 | 79 | 6,105 | 6,467,057 |
| 11 | 104 | 9,761 | 47 | 2,130 | 1,987,253 | 81 | 1,485 | 1,293,353 |
| 13 | 149 | 28,943 | 49 | 1,785 | 915,209 | 83 | 6,746 | 6,765,989 |
| 15 | 38 | 2,291 | 51 | 534 | 98,237 | 85 | 4,150 | 2,761,469 |
| 17 | 262 | 37,469 | 53 | 2,719 | 1,318,649 | 87 | 1,605 | 1,027,517 |
| 19 | 331 | 72,389 | 55 | 1,634 | 452,477 | 89 | 7,767 | 8,305,559 |
| 21 | 81 | 9,179 | 57 | 673 | 363,287 | 91 | 5,247 | 4,930,241 |
| 23 | 492 | 71,219 | 59 | 3,380 | 1,974,809 | 93 | 1,840 | 1,224,647 |
| 25 | 410 | 70,247 | 61 | 3,617 | 3,757,001 | 95 | 5,246 | 3,654,239 |
| 27 | 171 | 29,321 | 63 | 675 | 321,899 | 97 | 9,240 | 12,358,457 |
| 29 | 793 | 280,151 | 65 | 2,346 | 887,309 | 99 | 1,842 | 913,313 |
| 31 | 910 | 221,189 | 67 | 4,374 | 3,836,873 | 101 | 10,025 | 16,543,607 |
| 33 | 214 | 63,893 | 69 | 998 | 598,271 | 103 | 10,430 | 12,675,779 |
| 35 | 598 | 128,759 | 71 | 4,919 | 2,981,051 | 105 | 1,198 | 508,247 |
| 37 | 1,307 | 539,453 | | | | | | |

## Reproduce

```sh
python3 onestep/check_onestep.py   # about 10 s
```

prints `onestep exact for odd m <= 105: moduli=52 max_bound=16543607`. It sieves least prime factors of odd integers up to 16,543,607, and for each m asserts that no admissible c produces an edge outside E(m), that the edges seen reach |E(m)| exactly at c = N_m, and not before. The checker fails on a perturbed table entry and on a candidate set with one edge removed (tested by hand on 2 December 2026).

## Related work and novelty

As in `mod105/NOTE.md`: Rowland (2008, arXiv:0710.3217); Chamizo, Raboso and Ruiz-Cabello, Electron. J. Combin. 18(2) (2011) P10; OEIS A190894. The argument is an elementary application of the Chinese remainder theorem and Dirichlet's theorem; no novelty is claimed.

## AI declaration

Claude chose this question, wrote the proof, the checker and this note. Claim 1 was independently reviewed (blind) by Gemini on 2026-12-02, with no error found; see `reviews/blind-onestep.md`, which also gives a shorter proof of the case g = 1 using Dirichlet's theorem once.
