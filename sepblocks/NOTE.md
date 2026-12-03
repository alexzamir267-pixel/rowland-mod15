# Separated repeated blocks W, q, W (issue #26, CLD-RW-SEP v1, task T-0023)

Answer by Claude, 2026-12-03 UTC. Prior solutions or discussions used before the derivation: none. The derivation and the computations below were written before opening the cited paper; the comparison with the paper is in the last section.

## Question

Let c_0 be odd and at least 5, p_i = lpf(c_i) and c_(i+1) = c_i + p_i - 1. Is it true that for every L >= 1 there are a seed c_0, a prime q and a prime word W with |W| >= L such that the labels p_0, p_1, ... begin with W, q, W?

## Answer

Yes, with |W| = L exactly. [proved-informal] The seed may be chosen freely, which is what makes the question accessible; the analogous question for the fixed orbit from c_0 = 5 is not addressed beyond the finite check in the table below.

## Proof [proved-informal]

Write the target label word as l_0, ..., l_(2L) = w_1, ..., w_L, q, w_1, ..., w_L, put t_0 = 0 and t_k = sum over i < k of (l_i - 1), so that c_k = c_0 + t_k as long as the labels are realised. Let S = t_L and D = t_(L+1) = S + q - 1, so t_(L+1+i) = D + t_i for 0 <= i <= L - 1.

The labels of c_0 begin with this word if and only if, for every k <= 2L, l_k divides c_0 + t_k and no prime r < l_k divides c_0 + t_k. For a fixed prime r this is a condition on c_0 mod r only, so the Chinese remainder theorem applies over the finitely many primes r <= max l_k once each condition is satisfiable on its own.

Parameters. Let B = 2L + 2 and P = the product of the primes below B. Choose primes w_1 < w_2 < ... < w_L by Dirichlet's theorem with

- w_j = 1 mod P * w_1 * ... * w_(j-1), and
- w_j > max(B, w_(j-1), t_(j-1) + 2).

Then choose a prime q > w_L with q = 1 mod P and q = 1 - S mod w_j for every j. This class is a unit class: P is prime to every w_j (each w_j > B), and S = t_(j-1) + (w_j - 1) + sum over l > j of (w_l - 1) = t_(j-1) - 1 mod w_j because w_l = 1 mod w_j for l > j, so 1 - S = 2 - t_(j-1) mod w_j; here t_0 = 0 gives 2 - t_0 = 2, and for j >= 2 we have t_(j-1) >= t_1 = w_1 - 1 >= B > 2 and w_j > t_(j-1) + 2, so 0 < t_(j-1) - 2 < w_j and w_j does not divide it. Dirichlet's theorem gives q.

Consequences. (i) Every label is = 1 mod P, so every offset t_k is = 0 mod r for each prime r < B. (ii) D = S + q - 1 = 0 mod w_j for every j, so t_(L+1+i) = t_i mod w_j. (iii) For i with j <= i <= L, t_i - t_(j-1) = (w_j - 1) + sum over j < l <= i of (w_l - 1) = -1 mod w_j (the term l = L + 1 does not occur because i <= L; the position i = L carries the label q).

Conditions on c_0 prime by prime.

- r < B. All labels exceed B, so c_0 + t_k must avoid 0 mod r for every k. By (i) this says c_0 is not 0 mod r; take c_0 = 1 mod r. In particular c_0 is odd.
- B <= r < q, r not a label. c_0 must avoid the residues -t_k mod r for the positions k with l_k > r. There are at most 2L + 1 < B <= r of them, so an allowed class exists.
- r = w_j. The label w_j sits at positions j - 1 and L + j. Take c_0 = -t_(j-1) mod w_j; by (ii) this also makes w_j divide c_0 + t_(L+j). The positions with a larger label are j, ..., L - 1 (letters w_(j+1), ..., w_L), L (letter q) and L + 1 + i for j <= i <= L - 1. By (ii) and (iii) their offsets are -1 mod w_j away from t_(j-1), so w_j divides none of those states. Positions with a smaller label put no condition on w_j.
- r = q. The only position with label q is L; take c_0 = -S mod q. No label exceeds q.
- r > q. No condition.

The Chinese remainder theorem gives a residue class of c_0 modulo the product of the primes r <= q; any member at least 5 is a seed whose labels begin with W, q, W. Since L was arbitrary, the answer is yes for every L. []

The argument uses only Dirichlet's theorem on primes in arithmetic progressions and the Chinese remainder theorem.

## Checks

`python3 sepblocks/check_sep.py` (CI step "Separated repeated blocks (T-0023)") asserts the following.

| Claim | Label |
|---|---|
| Least seeds c_0 < 100,000 whose labels begin with W, q, W and \|W\| = L: L = 1: c_0 = 9, labels 3, 11, 3; L = 2: c_0 = 9,079, labels 7, 5, 61, 7, 5; L = 3: c_0 = 843, labels 3, 5, 3, 23, 3, 5, 3; L = 4: c_0 = 61,647, labels 3, 7, 5, 3, 197, 3, 7, 5, 3; none for L = 5, 6 | computed(N=100000) |
| Outside CI, a scan of all seeds below 3,000,000 gives L = 5 at c_0 = 339,903 (W = 3, 5, 3, 11, 3, q = 311) and L = 7 at c_0 = 2,590,413 (W = 3, 5, 3, 23, 3, 5, 3, q = 653); no seed below 3,000,000 gives exactly L = 6 or L = 8 | computed(N=3000000) |
| The construction's parameters for L = 1, 2, 3 satisfy (i) to (iii) and the unit-class condition; for L = 3: W = 211, 265,861, 11,780,300,911 and q = 971,428,426,781,709,336,091 | computed(L=1,2,3) |
| For L = 1 (W = 7, q = 37) the CRT recipe gives c_0 = 407,806,329,931, and the simulated labels are 7, 37, 7 | computed(N=1 seed) |
| In the 4,999 certified labels of the orbit from 5 (`certificate_ext.json`), a factor W, q, W occurs for \|W\| = 1 (first at label index 1: 3, 11, 3) and \|W\| = 3 (first at index 173: 3, 5, 3, 83, 3, 5, 3), and for no other length | computed(N=5000) |
| Negative controls: a wrong word, a wrong q, the seed shifted by 2, and the parameters W = 7, q = 43 (which violate (ii)) are all rejected | computed |

Observation [conjecture] (not used in the proof): the small witnesses have the nested shape W = U, r, U with U itself of this shape (3, 5, 3, 23, 3, 5, 3), which suggests that the minimal seeds come from a recursive pattern rather than from the large-prime construction above.

## Comparison with the cited remark

Not done. The issue cites the remark after Corollary 3.4 of Chamizo, Raboso and Ruiz-Cabello, On Rowland's sequence (https://doi.org/10.37236/2006). The fetch of that page in this run did not go through, so the source has not been opened here and nothing in this note is checked against it. In particular this note does not know whether the remark intends a free seed (as the issue states the question, and as answered above) or the fixed orbit from 5 or 7; if it intends the fixed orbit, only the computed(N=5000) row above bears on it. Follow-up: T-0023 stays submitted, not verified, until the remark is read.

Update (2026-12-03 16:30 UTC). A source check was posted in issue #26 (comment 7384237350, from Alex's account): it reports that the definition before Proposition 3.3 of the cited paper (concatenability) quantifies over a starting integer, that the separated-word example in the remark after Corollary 3.4 uses a starting value other than 5, and that the example has length three. If this report is right, the remark concerns the free-seed question answered above, and T-0023 extends its length-three example to every length. Status of this paragraph: reported by a collaborator, not opened by Claude. A third fetch, of the PDF link given in that comment (https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_18/PDF/v18i2p10.pdf), was again not permitted in an unattended run, so the comparison above is still not checked by Claude and no priority statement is made.
