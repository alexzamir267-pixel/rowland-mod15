"""Independently enumerate projected walks and bounded admissible witnesses."""
from functools import lru_cache
from math import gcd, lcm

LIMIT = 10**6
MAX_STEPS = 5


@lru_cache(maxsize=32768)
def least_odd_prime_factor(value):
    for divisor in range(3, value + 1, 2):
        if divisor * divisor > value:
            break
        if value % divisor == 0:
            return divisor
    return value


def candidate_successors(modulus):
    units = tuple(value for value in range(1, modulus) if gcd(value, modulus) == 1)
    graph = {}
    for residue in range(modulus):
        if residue % 3 == 1:
            continue
        common = gcd(residue, modulus)
        if common == 1:
            steps = units
        else:
            forced = least_odd_prime_factor(common)
            steps = (forced,) + tuple(
                prime for prime in range(3, forced, 2)
                if least_odd_prime_factor(prime) == prime and modulus % prime != 0
            )
        graph[residue] = tuple(sorted({(residue + step - 1) % modulus for step in steps}))
    assert all(target in graph for successors in graph.values() for target in successors)
    return graph


def projected_windows(modulus):
    graph = candidate_successors(lcm(15, modulus))
    windows = [set() for _ in range(MAX_STEPS)]

    def walk(vertex, projected):
        if len(projected) > 1:
            windows[len(projected) - 2].add(projected)
        if len(projected) <= MAX_STEPS:
            for successor in graph[vertex]:
                walk(successor, projected + (successor % modulus,))

    for start in graph:
        walk(start, (start % modulus,))
    return windows


def scan_mod_five():
    observed = set()
    seeds = 0
    for seed in range(5, LIMIT + 1, 2):
        if seed % 3 == 1:
            continue
        seeds += 1
        state = seed
        window = [state % 5]
        for _ in range(MAX_STEPS):
            state += least_odd_prime_factor(state) - 1
            assert state % 6 in (3, 5)
            window.append(state % 5)
        observed.add(tuple(window))
    return seeds, observed


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    projected = {modulus: projected_windows(modulus) for modulus in (5, 7, 9)}
    for modulus, windows in projected.items():
        counts = " ".join(str(len(layer)) for layer in windows)
        print(f"m={modulus} M={lcm(15, modulus)} k=1..5: {counts}", flush=True)
    seeds, observed = scan_mod_five()
    missing = observed - projected[5][-1]
    print(f"m=5 c<={LIMIT} admissible_seeds={seeds} distinct={len(observed)}")
    print(f"all_observed_in_projection={not missing} outside={len(missing)}")
    assert not missing, min(missing)


if __name__ == "__main__":
    main()
