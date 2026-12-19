"""Independent finite checks for OpenContexts 15. Requires Python 3.10+ and NumPy.
Run with python3 check.py. Keep assertions enabled.
"""

from itertools import product
from math import pi, sin, sqrt
from fractions import Fraction as F

import numpy as np


TOL = 3e-12


def close(left, right):
    assert np.max(np.abs(np.asarray(left) - right)) < TOL


def comparisons(d, m):
    """Enumerate by measurement, as opposed to the gate order in Lean."""
    for y in range(m):
        for a in range(d):
            yield y, a, y, a
            yield (y + 1) % m, a, y, (a - int(y == m - 1)) % d


def classical(d, m):
    rounds = list(comparisons(d, m))
    assert len(set(rounds)) == 2 * m * d
    for i, a in product(range(m), range(d)):
        cases = [(y, b) for j, c, y, b in rounds if (j, c) == (i, a)]
        assert sorted(cases) == sorted([(i, a), ((i-1) % m, (a-int(i == 0)) % d)])
    miss = [(i, a, y) for i, a, y, b in rounds if a != b]
    assert set(miss) == {(0, a, m-1) for a in range(d)}
    assert F(len(miss), len(rounds)) == F(1, 2*m)
    # A sorted list of targets is a permutation on every edge.
    for i in range(m):
        for y in {i, (i-1) % m}:
            targets = [b for j, _, z, b in rounds if (j, z) == (i, y)]
            assert sorted(targets) == list(range(d))
    if d <= 8:
        # Maximise each readout separately for every tuple of labels.
        def wins(labels):
            return sum(max(int(b == labels[y]) +
                           int(b == ((labels[(y+1) % m] - int(y == m-1)) % d))
                           for b in range(d)) for y in range(m))
        assert max(wins(a) for a in product(range(d), repeat=m)) == 2*m - 1
    # Omitting the shift lets the writer win every round.
    assert all(a == (b + int(i == 0 and y == m-1)) % d for i, a, y, b in rounds)
    return F(2*m - 1, 2*m)


def after_deletion(d, m):
    # An arbitrary table, with neither a uniform distribution nor any symmetry.
    rng = np.random.default_rng(5000 + d)
    table = rng.random((m, d, m, d))
    table /= table.sum(axis=-1, keepdims=True)
    write = np.arange(m*d).reshape(m, d)
    read = table.reshape(m*d, m, d)
    assert np.all(read >= 0)
    close(read.sum(axis=2), 1)
    assert np.array_equal(read[write], table)
    # The averaged register shows the list, which would violate the deleted identity.
    assert len(set(write[0]).intersection(write[1])) == 0


def table_from_gates(d, m, eps=0., delta=.5):
    # Rows label different gates or outcomes, columns are computational coordinates.
    j = np.arange(d)
    c = 1 / (4*m)

    def frame(k):
        t = j[:, None] + c + k/m
        return np.exp(2j*pi*t*j/d + 1j*eps*k*j**2)

    phases = np.array([frame(i) for i in range(m)])
    states = phases / sqrt(d)
    tests = np.array([frame(y+delta) for y in range(m)]) / sqrt(d)
    close(abs(phases), 1)
    for bases in (states, tests):
        close(bases @ bases.conj().transpose(0, 2, 1), np.eye(d))
    # Check dephasing on every matrix unit |j><k|.
    twirls = np.einsum("iaj,iak->ijk", phases, phases.conj()) / d
    close(twirls, np.eye(d))
    amplitudes = states.reshape(-1, d) @ tests.reshape(-1, d).conj().T
    p = (abs(amplitudes)**2).reshape(m, d, m, d)
    close(p.sum(axis=3), 1)
    close(p.mean(axis=1), 1/d)
    return p


def check(d):
    m = max(2, (d+1)//2)
    bound = classical(d, m)
    assert F(d-1, d) <= bound
    after_deletion(d, m)
    table = table_from_gates(d, m)
    edges = list(comparisons(d, m))
    x = pi/(2*m)
    q = (sin(x) / (d*sin(x/d)))**2
    close([table[r] for r in edges], q)
    assert q > float(bound)
    if d == 3:
        close(q, (4 + 2*sqrt(3))/9)
        assert table[0, 0, m-1, 1] < float(bound)
        close(table[0, 0, m-1, d-1], q)
    if d <= 8:
        # The separate analytic rank observation in Verification.md.
        p = table_from_gates(d, m, eps=.15/d**2, delta=.49)
        assert np.mean([p[r] for r in edges]) > float(bound)
        assert np.linalg.matrix_rank(p.reshape(m*d, m*d)) == 1 + m*(d-1)
    return m, bound, q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run this file without -O.")
    print(" d   m    (d-1)/d        NC          W")
    for d in range(2, 33):
        m, nc, w = check(d)
        if d in (2, 3, 4, 5, 6, 7, 8, 16, 32):
            print(f"{d:2d}  {m:2d}   {(d-1)/d:.7f}   {float(nc):.7f}   {w:.7f}")
    print("All scored entries, dephasing, writer and deletion checked for d = 2 to 32.")
    print("Exhaustive label search and perturbed ranks checked for d = 2 to 8.")
