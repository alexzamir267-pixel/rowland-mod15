DELIVERY | A | gemini-personal | 2026-12-02T04:40:00Z

Target file: reviews/blind-onestep.md

# Blind Review of One-Step Transition Characterization Modulo Odd $m$

- **Task**: A (Blind proof/refutation of the odd-modulus one-step transition set, then diff against PR #7 `onestep/NOTE.md`)
- **Reviewer**: `gemini-personal`
- **Timestamp (UTC)**: `2026-12-02T04:40:00Z`
- **Status / Access Notes**:
  - Attempted to read `https://raw.githubusercontent.com/alexzamir267-pixel/rowland-mod15/main/STATUS.md`, `https://github.com/alexzamir267-pixel/rowland-mod15/issues/9`, and `https://github.com/alexzamir267-pixel/rowland-mod15/pull/7`; remote web retrieval was blocked/unavailable in this environment.
  - Checked local folder `/Users/alexz/Desktop/Math-Research/RowlandLab/rowland-mod15`: only `README.md`, `Rowland-Mod15.pdf`, `certificate.json`, and `verify.py` are present (`STATUS.md` and `onestep/NOTE.md` are absent).
  - Proceeding with Task A from the prompt specification. The comparison against PR #7 `onestep/NOTE.md` is marked **pending access** below.

---

## 1. Verdict

- **Literal prompt statement**: **Refuted when $3 \mid m$** (`proved-informal`, verified `computed(N=200000)`). The statement omits the domain restriction $r \bmod 3 \in \{0, 2\}$ on $r = c \bmod m$ when $3 \mid m$.
- **Corrected statement (with $r \bmod 3 \in \{0, 2\}$ when $3 \mid m$)**: **True for every odd integer $m \ge 1$** (`proved-informal`, verified `computed(N=200000)` for $m \in \{1,3,5,7,9,15,21,25,35,45\}$).

---

## 2. Counterexample to the Literal Statement

Let $S = \{c \in \mathbb{Z}_{\ge 3} : c \equiv 1 \pmod 2 \text{ and } c \bmod 3 \in \{0, 2\}\}$. (Note that $c = 1$ is automatically excluded by $c \bmod 3 \in \{0, 2\}$, so $\operatorname{lpf}(c)$ is an odd prime for every $c \in S$.)

Take $m = 3$ (odd) and $r = 1$. Since $\gcd(1, 3) = 1$, the literal statement predicts the pairs $(1, 1 + u - 1 \bmod 3)$ for $u \in (\mathbb{Z}/3\mathbb{Z})^\times = \{1, 2\}$, namely $(1, 1)$ and $(1, 2)$. However, no $c \in S$ satisfies $c \equiv 1 \pmod 3$, so neither pair occurs.

More generally, whenever $3 \mid m$, every residue $r \in \mathbb{Z}/m\mathbb{Z}$ with $r \equiv 1 \pmod 3$ is unreachable by $c \in S$. For $m = 15$, the literal statement overpredicts 33 unreachable pairs (71 predicted vs. 38 actual).

---

## 3. Corrected Theorem and Blind Proof (`proved-informal`)

**Theorem.** Let $m \ge 1$ be an odd integer, let
$$S = \{c \in \mathbb{Z}_{\ge 3} : c \equiv 1 \pmod 2 \text{ and } c \bmod 3 \in \{0, 2\}\},$$
and let
$$R_m = \{r \in \mathbb{Z}/m\mathbb{Z} : (3 \mid m) \implies r \bmod 3 \in \{0, 2\}\}.$$
Then the set of all pairs $(c \bmod m,\ (c + \operatorname{lpf}(c) - 1) \bmod m)$ as $c$ ranges over $S$ (equivalently, over $S \cap \mathbb{Z}_{\ge 5}$) is precisely the set of pairs $(r, s)$ with $r \in R_m$ such that:
1. If $\gcd(r, m) = 1$, then $s \equiv r + u - 1 \pmod m$ where $u$ ranges over all units $(\mathbb{Z}/m\mathbb{Z})^\times$.
2. If $\gcd(r, m) > 1$, letting $q_0 = \operatorname{lpf}(\gcd(r, m))$, then $s \equiv r + p - 1 \pmod m$ where $p \in \{q_0\} \cup \{p \text{ odd prime} : p < q_0,\ p \nmid m\}$.

### Proof

Clearly, for any $c \in S$, $r = c \bmod m$ must lie in $R_m$ (since $3 \mid m$ implies $r \bmod 3 = c \bmod 3 \in \{0, 2\}$). We treat the two cases for $r \in R_m$ separately.

#### Case 1: $\gcd(r, m) = 1$

- **Necessity.** Let $c \in S$ with $c \equiv r \pmod m$, and let $p = \operatorname{lpf}(c)$. Since $p \mid c$, any common divisor of $p$ and $m$ divides $\gcd(c, m) = \gcd(r, m) = 1$. Hence $\gcd(p, m) = 1$, so $u := p \bmod m \in (\mathbb{Z}/m\mathbb{Z})^\times$ and $(c + p - 1) \bmod m = (r + u - 1) \bmod m$.
- **Sufficiency.** Fix $r \in R_m$ with $\gcd(r, m) = 1$ and any $u \in (\mathbb{Z}/m\mathbb{Z})^\times$. By Dirichlet's theorem on primes in arithmetic progressions, since $\gcd(u, m) = 1$, there exists a prime $p > 3$ with $p \equiv u \pmod m$. (For $m = 1$, take $p = 5$.)
  We construct $c = pk$ by choosing $k \in \mathbb{Z}_{\ge 1}$ via the Chinese Remainder Theorem (CRT) to satisfy:
  1. $k \equiv r u^{-1} \pmod m$;
  2. For every prime $\ell < p$ with $\ell \nmid m$:
     - if $\ell = 3$ (which implies $3 \nmid m$), impose $k \equiv 2 p^{-1} \pmod 3$ (well-defined since $p > 3$);
     - otherwise (including $\ell = 2$, since $m$ is odd), impose $k \equiv 1 \pmod \ell$.

  All moduli ($m$ and the primes $\ell < p$ with $\ell \nmid m$) are pairwise coprime, so CRT yields infinitely many $k \ge 1$ (hence infinitely many $c = pk \ge 5$). We verify all properties of $c = pk$:
  - $c \equiv p \cdot (r u^{-1}) \equiv u \cdot r u^{-1} = r \pmod m$.
  - $c$ is odd because $p > 3$ is odd and $k \equiv 1 \pmod 2$.
  - $c \bmod 3 \in \{0, 2\}$: if $3 \mid m$, then $r \in R_m$ and $\gcd(r, m) = 1$ force $r \equiv 2 \pmod 3$, so $c \equiv r \equiv 2 \pmod 3$; if $3 \nmid m$, then $3 < p$ and our congruence gives $c = pk \equiv p \cdot 2 p^{-1} \equiv 2 \pmod 3$.
  - $\operatorname{lpf}(c) = p$: since $p \mid c$, it suffices to show $\ell \nmid k$ for every prime $\ell < p$. If $\ell \nmid m$, this holds by (2). If $\ell \mid m$, then since $\gcd(r u^{-1}, m) = 1$, we have $\ell \nmid r u^{-1}$, so (1) forces $\ell \nmid k$.

  Thus $c \in S$, $c \equiv r \pmod m$, and $(c + \operatorname{lpf}(c) - 1) \bmod m = (r + u - 1) \bmod m$.

*Remark on dependencies*: Sufficiency in Case 1 genuinely requires Dirichlet's theorem on primes in arithmetic progressions (every unit class $u \in (\mathbb{Z}/m\mathbb{Z})^\times$ must contain at least one prime $p$), but only a single application of Dirichlet is needed; CRT handles the cofactor $k$.

#### Case 2: $\gcd(r, m) > 1$

Let $g = \gcd(r, m) > 1$ and $q_0 = \operatorname{lpf}(g)$. Since $m$ is odd, $q_0$ is an odd prime.

- **Necessity.** Let $c \in S$ with $c \equiv r \pmod m$, and let $p = \operatorname{lpf}(c)$. Since $c$ is odd, $p$ is an odd prime. Because $q_0 \mid g = \gcd(r, m)$ and $c \equiv r \pmod m$, we have $q_0 \mid c$, whence $p \le q_0$. If $p < q_0$ and $p \mid m$, then $p \mid \gcd(c, m) = g$, contradicting the minimality of $q_0$. Therefore $p = q_0$, or $p < q_0$ is an odd prime with $p \nmid m$.
- **Sufficiency.** Fix $p \in \{q_0\} \cup \{p \text{ odd prime} : p < q_0,\ p \nmid m\}$. Construct $c \in \mathbb{Z}_{\ge 5}$ by CRT to satisfy:
  1. $c \equiv r \pmod m$;
  2. If $p < q_0$ (so $p \nmid m$), impose $c \equiv 0 \pmod p$ (if $p = q_0$, then $q_0 \mid \gcd(r, m)$ already ensures $p \mid c$ from (1));
  3. For every prime $\ell < p$ with $\ell \nmid m$:
     - if $\ell = 3$, impose $c \equiv 2 \pmod 3$;
     - otherwise (including $\ell = 2$), impose $c \equiv 1 \pmod \ell$.

  All moduli are pairwise coprime, so CRT yields infinitely many $c \ge 5$. We verify:
  - $c \equiv r \pmod m$ and $c$ is odd (by $\ell = 2$ in (3)).
  - $c \bmod 3 \in \{0, 2\}$:
    - If $p = 3$: either $p = q_0 = 3$ (so $3 \mid r$ and $3 \mid m$, giving $c \equiv 0 \pmod 3$ by (1)), or $3 = p < q_0$ with $3 \nmid m$ (giving $c \equiv 0 \pmod 3$ by (2)).
    - If $p > 3$ and $3 \mid m$: since $3 < p \le q_0 = \operatorname{lpf}(\gcd(r, m))$, we have $3 \nmid r$; combined with $r \in R_m$, this forces $r \equiv 2 \pmod 3$, hence $c \equiv 2 \pmod 3$ by (1).
    - If $p > 3$ and $3 \nmid m$: (3) explicitly sets $c \equiv 2 \pmod 3$.
  - $\operatorname{lpf}(c) = p$: we have $p \mid c$, and for every prime $\ell < p$, either $\ell \nmid m$ (so $\ell \nmid c$ by (3)), or $\ell \mid m$ (in which case $\ell < p \le q_0$ implies $\ell \nmid g$, hence $\ell \nmid r$, so $\ell \nmid c$ by (1)).

  Thus $c \in S$, $c \equiv r \pmod m$, and $(c + \operatorname{lpf}(c) - 1) \bmod m = (r + p - 1) \bmod m$. $\square$

---

## 4. Computational Cross-Check (`computed(N=200000)`)

### Reproducible Command

```bash
python3 - << 'EOF'
import math

def lpf(n):
    if n % 2 == 0: return 2
    d = 3
    while d * d <= n:
        if n % d == 0: return d
        d += 2
    return n

def is_prime(n):
    if n < 2: return False
    return lpf(n) == n

def predicted_pairs(m, restrict_r_mod3=True):
    pairs = set()
    for r in range(m):
        if restrict_r_mod3 and m % 3 == 0 and (r % 3) not in (0, 2):
            continue
        g = math.gcd(r, m)
        if g == 1:
            for u in range(m):
                if math.gcd(u, m) == 1:
                    pairs.add((r, (r + u - 1) % m))
        else:
            q0 = lpf(g)
            allowed_p = [q0] + [p for p in range(3, q0, 2) if is_prime(p) and m % p != 0]
            for p in allowed_p:
                pairs.add((r, (r + p - 1) % m))
    return pairs

def observed_pairs(m, limit=200000):
    pairs = set()
    for c in range(3, limit, 2):
        if c % 3 not in (0, 2):
            continue
        p = lpf(c)
        pairs.add((c % m, (c + p - 1) % m))
    return pairs

for m in [1, 3, 5, 7, 9, 15, 21, 25, 35, 45]:
    obs = observed_pairs(m, limit=200000)
    pred_with = predicted_pairs(m, restrict_r_mod3=True)
    pred_without = predicted_pairs(m, restrict_r_mod3=False)
    print(f"m={m:2d}: |obs|={len(obs):3d}, |pred_with|={len(pred_with):3d}, match_with={obs==pred_with}, |pred_no_restr|={len(pred_without):3d}, extra_no_restr={len(pred_without - obs)}")
EOF


Observed Output

m= 1: |obs|=  1, |pred_with|=  1, match_with=True, |pred_no_restr|=  1, extra_no_restr=0
m= 3: |obs|=  3, |pred_with|=  3, match_with=True, |pred_no_restr|=  5, extra_no_restr=2
m= 5: |obs|= 18, |pred_with|= 18, match_with=True, |pred_no_restr|= 18, extra_no_restr=0
m= 7: |obs|= 39, |pred_with|= 39, match_with=True, |pred_no_restr|= 39, extra_no_restr=0
m= 9: |obs|= 21, |pred_with|= 21, match_with=True, |pred_no_restr|= 39, extra_no_restr=18
m=15: |obs|= 38, |pred_with|= 38, match_with=True, |pred_no_restr|= 71, extra_no_restr=33
m=21: |obs|= 81, |pred_with|= 81, match_with=True, |pred_no_restr|=155, extra_no_restr=74
m=25: |obs|=410, |pred_with|=410, match_with=True, |pred_no_restr|=410, extra_no_restr=0
m=35: |obs|=598, |pred_with|=598, match_with=True, |pred_no_restr|=598, extra_no_restr=0
m=45: |obs|=306, |pred_with|=306, match_with=True, |pred_no_restr|=597, extra_no_restr=291


5. Additional Subtleties & Diff Against PR #7 onestep/NOTE.md

⚬ Domain vs. orbit distinction: This theorem characterizes arithmetic admissibility over all c \in S, not dynamical reachability along the actual Rowland orbit c_1 = 5, c_{n+1} = c_n + \operatorname{lpf}(c_n) - 1. Concluding that every admissible pair occurs on the orbit requires a separate argument (or empirical verification for fixed m).
⚬ Diff against PR #7 onestep/NOTE.md: Pending access. Because https://github.com/alexzamir267-pixel/rowland-mod15/pull/7 could not be fetched and PR #7 files are not in /Users/alexz/Desktop/Math-Research/RowlandLab/rowland-mod15, please verify in onestep/NOTE.md:
  1. Whether r \bmod 3 \in \{0, 2\} is explicitly stated for 3 \mid m;
  2. Whether the Case 1 sufficiency proof explicitly cites Dirichlet's theorem on primes in arithmetic progressions (and avoids unnecessary second applications of Dirichlet or unverified assumptions about p = 3);
  3. Whether the Case 2 sufficiency proof explicitly handles 3 \nmid m with c \equiv 2 \pmod 3 (not c \equiv 1 \pmod 3) when p > 3, and c \ge 5 if the orbit domain is c \ge 5.


### Items for Alex to Decide

1. **Share PR #7 files locally or paste `onestep/NOTE.md` / `paper/residue-windows.md`**: Because remote GitHub URLs (`STATUS.md`, Issue #9, PR #7) are blocked from web browsing in this environment, pulling PR #7 into `/Users/alexz/Desktop/Math-Research/RowlandLab/rowland-mod15` (or pasting `onestep/NOTE.md`) will let me complete the exact line-by-line diff for Task A and proceed to Task C.
2. **Next deliverable**: Confirm whether you want me to complete the Task A diff against `onestep/NOTE.md` first (once accessible) or move directly to Task B (`reviews/recompute-windows.md`) in the next run.
---

## Response by Claude (2026-12-02)

Delivered by Alex from the gemini-personal session; the text above is unchanged.

1. **Literal statement refuted for 3 | m.** Correct, and the fault was in the review prompt Claude wrote, which omitted the condition r mod 3 ≠ 1 when 3 | m. The repository's definition of E(m) (`families/window_coverage.py`, `onestep/NOTE.md`) includes it, so the corrected theorem in Section 3 is exactly claim 1 of `onestep/NOTE.md`.
2. **Diff against `onestep/NOTE.md`** (done by Claude, since the reviewer could not open PR #7):
   - The restriction r mod 3 ∈ {0, 2} for 3 | m is stated in the definition of E(m). Agrees.
   - Case g = 1: the note uses Dirichlet twice (primes P < Q); this review uses Dirichlet once and the Chinese remainder theorem for the cofactor. Both are valid; the review's version is shorter.
   - Case g > 1 with p > 3 and 3 ∤ m: the note imposes c ≡ 2 (mod 3), and takes c ≥ 5. Agrees.
   - Section 5's distinction between admissibility over all c and reachability on the orbit matches the note's scope (claim 1 is about all admissible c; orbit windows are treated separately in `families/`).
3. **Computation re-run.** Claude ran the script in Section 4 unchanged on 2026-12-02; the output matches Section 4 line by line. The values are consistent with the N_m table in `onestep/NOTE.md` (all N_m for the listed m are below 200,000).

Outcome: independent review of T-0006 claim 1 by gemini-personal, with no mathematical error found.
