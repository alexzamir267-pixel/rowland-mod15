from __future__ import annotations

import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


PRIMES_UP_TO_500 = [n for n in range(2, 501) if is_prime(n)]


def least_prime_factor(n: int) -> int:
    for q in PRIMES_UP_TO_500:
        if q * q > n:
            return n
        if n % q == 0:
            return q
    d = 503
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def window_in_P4(M: int, m: int, window: tuple[int, int, int, int, int], restrict_last_mod3: bool = False) -> tuple[bool, tuple[int, ...] | None]:
    """
    Check whether `window` (mod m) lies in P_4^M(m) for odd M with m | M.
    Returns (True, witness_walk) if found, else (False, None).
    """
    assert M % 2 == 1 and M % m == 0
    div3 = (M % 3 == 0)
    w = [x % m for x in window]

    # Map each reachable residue at step i to a tuple representing one witness prefix walk.
    reachable: dict[int, tuple[int, ...]] = {}
    for r0 in range(w[0], M, m):
        reachable[r0] = (r0,)

    for step in range(4):
        target_mod_m = w[step + 1]
        next_reachable: dict[int, tuple[int, ...]] = {}
        for r, path in reachable.items():
            if div3 and (r % 3 == 1):
                continue
            g = math.gcd(r, M)
            if g == 1:
                for r_next in range(target_mod_m, M, m):
                    if r_next not in next_reachable:
                        u = (r_next - r + 1) % M
                        if math.gcd(u, M) == 1:
                            next_reachable[r_next] = path + (r_next,)
            else:
                q0 = least_prime_factor(g)
                r_next = (r + q0 - 1) % M
                if r_next % m == target_mod_m and r_next not in next_reachable:
                    next_reachable[r_next] = path + (r_next,)
                for q in PRIMES_UP_TO_500:
                    if q >= q0:
                        break
                    if q >= 3 and (M % q != 0):
                        r_next = (r + q - 1) % M
                        if r_next % m == target_mod_m and r_next not in next_reachable:
                            next_reachable[r_next] = path + (r_next,)
        reachable = next_reachable
        if not reachable:
            return False, None

    for r4, path in sorted(reachable.items()):
        if restrict_last_mod3 and div3 and (r4 % 3 == 1):
            continue
        return True, path
    return False, None


def main() -> None:
    primes_p = [p for p in range(5, 46) if is_prime(p) and p % 3 == 2]
    print(f"Primes p >= 5 with p = 2 (mod 3) and p + 2 <= 45: {primes_p}")

    in_M0_pairs: list[tuple[int, int, int, tuple[int, ...]]] = []
    in_M1_pairs: list[tuple[int, int, int, tuple[int, ...]]] = []
    mod3_last_diff = 0
    total_tested = 0

    for m in range(7, 46, 2):
        for p in primes_p:
            if m < p + 2:
                continue
            total_tested += 1
            win = (0, p - 1, p + 1, 0, p - 1)
            M0 = lcm(15, m)
            M1 = M0 * p

            ok0_a, path0_a = window_in_P4(M0, m, win, restrict_last_mod3=False)
            ok0_b, _ = window_in_P4(M0, m, win, restrict_last_mod3=True)
            ok1_a, path1_a = window_in_P4(M1, m, win, restrict_last_mod3=False)
            ok1_b, _ = window_in_P4(M1, m, win, restrict_last_mod3=True)

            if ok0_a != ok0_b or ok1_a != ok1_b:
                mod3_last_diff += 1

            if ok0_a:
                assert path0_a is not None
                in_M0_pairs.append((m, p, M0, path0_a))
            if ok1_a:
                assert path1_a is not None
                in_M1_pairs.append((m, p, M1, path1_a))

    print(f"Total pairs (m, p) tested with odd m <= 45 and m >= p + 2: {total_tested}")
    print(f"Differences whether r4 mod 3 != 1 is imposed: {mod3_last_diff}")
    print(f"Count in P_4^(lcm(15, m))(m): {len(in_M0_pairs)}")
    print("Pairs (m, p) in P_4^(lcm(15, m))(m):")
    for m, p, M0, path in in_M0_pairs:
        print(f"  (m={m}, p={p}), M0={M0}, witness={path}")

    print(f"Count in P_4^(lcm(15, m) * p)(m): {len(in_M1_pairs)}")
    if in_M1_pairs:
        for m, p, M1, path in in_M1_pairs:
            print(f"  VIOLATION: (m={m}, p={p}), M1={M1}, witness={path}")

    # Check exact match against predicted rule: p > 5 and least_prime_factor(m) > p
    predicted = [
        (m, p)
        for m in range(7, 46, 2)
        for p in primes_p
        if m >= p + 2 and p > 5 and least_prime_factor(m) > p
    ]
    actual = [(m, p) for (m, p, _, _) in in_M0_pairs]
    print(f"Matches rule (p > 5 and least_prime_factor(m) > p): {actual == predicted}")

    # Extra check for smallest composite m with least_prime_factor(m) > p > 5: m = 169 = 13^2, p = 11
    m_comp, p_comp = 169, 11
    win_comp = (0, p_comp - 1, p_comp + 1, 0, p_comp - 1)
    M0_comp = lcm(15, m_comp)
    M1_comp = M0_comp * p_comp
    ok0_c, path0_c = window_in_P4(M0_comp, m_comp, win_comp)
    ok1_c, path1_c = window_in_P4(M1_comp, m_comp, win_comp)
    print(f"Composite check (m=169, p=11): in P_4^({M0_comp})(169) = {ok0_c}, witness = {path0_c}; in P_4^({M1_comp})(169) = {ok1_c}")


if __name__ == "__main__":
    main()
