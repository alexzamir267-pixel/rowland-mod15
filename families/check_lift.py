"""T-0027: does projecting from a larger modulus than 3m sharpen the bound P_k(m)?

For each row (m, k, M) the script computes the reduction mod m of the walks with k edges
in E(M) and asserts its size. M = 3m is the bound of Section 5; the larger M add the primes
5, 7 or 11. Result [computed]: no row shrinks.

Usage: python3 families/check_lift.py          (asserts the table)
       python3 families/check_lift.py --wrong  (asserts a false size; must exit non-zero)
"""
import sys
from window_coverage import candidate_edges, walks

ROWS = [
    # (m, k, M, size of the projected bound)
    (5, 2, 15, 63), (5, 2, 105, 63),
    (7, 2, 21, 214), (7, 2, 105, 214), (7, 2, 231, 214),
    (11, 2, 33, 968), (11, 2, 165, 968),
    (13, 2, 39, 1689), (13, 2, 195, 1689),
    (15, 3, 15, 640), (15, 3, 105, 640),
]


def projected(m, k, M):
    assert M % m == 0
    return {tuple(x % m for x in w) for w in walks(candidate_edges(M), k)}


def main():
    rows = list(ROWS)
    if "--wrong" in sys.argv[1:]:
        m, k, M, n = rows[3]
        rows[3] = (m, k, M, n - 3)  # claim that mod 105 closes the (7, 2) row at 211
    for m, k, M, n in rows:
        got = len(projected(m, k, M))
        assert got == n, (m, k, M, got, n)
        print(f"m={m} k={k} M={M} projected={got}")
    print("lift: no larger modulus sharpens the listed rows")


if __name__ == "__main__":
    main()
