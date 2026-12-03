#!/usr/bin/env python3
"""T-0032: within the tested ranges, the larger projections remove exactly the windows
that contain (0, 4, 6, 0, 4) as a factor.

For each (m, M, K) below the script asserts, for every k <= K,
    P_k^M(m) = { w in P_k^(3m)(m) : no five consecutive entries of w equal W },
where W = (0, 4, 6, 0, 4) [computed]. The inclusion "contains W => removed" holds for any
M with 15m | M since a factor of a walk is a walk; the computation checks the converse.

Standard library only; uses the edge construction of window/check_window.py. About 30 s.
Usage:
  python3 window/check_window_ext.py          asserts the equalities
  python3 window/check_window_ext.py --wrong  also requires W to survive at (11, 165, 4);
                                              must exit non-zero
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_window import W, contains_w, projections  # noqa: E402

CASES = (
    (7, 105, 7, [39, 214, 1175, 6447, 35377, 194123, 1065205]),
    (7, 1155, 7, [39, 214, 1175, 6447, 35377, 194123, 1065205]),
    (11, 165, 5, [104, 968, 9014, 83935, 781582]),
    (11, 1155, 5, [104, 968, 9014, 83935, 781582]),
    (13, 195, 5, [149, 1689, 19151, 217135, 2461885]),
    (13, 1365, 4, [149, 1689, 19151, 217135]),
)


def main():
    wrong = "--wrong" in sys.argv[1:]
    base = {}
    for m, M, K, sizes in CASES:
        if (m, K) not in base or len(base[m, K]) < K:
            base[m, K] = projections(m, 3 * m, K)
        small = projections(m, M, K)
        assert [len(s) for s in small] == sizes, (m, M, [len(s) for s in small])
        for k in range(K):
            expected = {w for w in base[m, K][k] if not contains_w(w)}
            assert small[k] == expected, (m, M, k + 1)
        lost = [len(base[m, K][k]) - len(small[k]) for k in range(K)]
        print(f"m={m} M={M}: P_k^M = P_k^{3 * m} minus windows containing W for k <= {K}; lost {lost}")
        if wrong and (m, M) == (11, 165):
            assert W in small[3], "W does not survive"
    print("T-0032: all assertions passed")


if __name__ == "__main__":
    main()
