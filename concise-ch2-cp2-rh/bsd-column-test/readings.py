"""Finite checks of bxq_test. These calculations supply no Lean proof data."""
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))


def check(p, a):
    limit = 4*a*a + 2
    x, y = 1, a
    for j in range(1, limit + 1):
        if y < 0:
            break
        if a*a < 4*p:
            assert 4*a*y + (j-1)*x <= 4*a*a*x
        else:
            assert a*x <= 2*y
        x, y = y, a*y - p*x
    else:
        j = None
    assert (j is not None) == (a < 0 or a*a < 4*p), (p, a, j)
    print(f"p={p}  a={a}  first negative={j or 'none through cutoff'}  cutoff={limit}")


if __name__ == "__main__":
    print("Retained prime grids, including the point at infinity")
    for A, B, p in [(-1, 1, 5), (0, 1, 5), (2, 0, 5), (2, -1, 13)]:
        assert base["omitted"](A, B) % p
        count = base["count"](A, B, p)
        print(f"A={A}  B={B}  count={count}  ", end="")
        check(p, p + 1 - count)
    print("Synthetic recurrence inputs only. No grid realization claimed.")
    check(7, -6)
    check(7, 6)
    print("Equality case with composite 9, outside the theorem's prime hypothesis")
    check(9, 6)
