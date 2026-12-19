"""Reproduce the finite checks for OpenContexts 45 with Python 3.10+.

Only the optional --lp switch requires SciPy. All other operations are exact.
False/0 = no Hadamard. Coordinates are in the order X, Y, Z.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import argparse

AXES = range(3)
SIGNS = (1, -1)
BITS = (0, 1)
ROWS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
CUBE = tuple(product(SIGNS, repeat=3))
CASES = tuple(product(AXES, SIGNS, BITS, ROWS))


def question(i, f):
    return (2 - i) if f else i


def target(i, s, f, row):
    return s * row[i] * (-1 if f and i == 1 else 1)


def answers(u, f, row):
    a = [None] * 3
    for i in AXES:
        a[question(i, f)] = target(i, u[i], f, row)
    return tuple(a)


def change(a, j):
    return tuple(-s if k == j else s for k, s in enumerate(a))


def algebra():
    """Test every ordered pair of masks, allowing different masks in the two branches."""
    assert len(CASES) == 48
    freq = Counter((f, question(i, f)) for i, s, f, p in CASES)
    assert len(freq) == 6 and set(freq.values()) == {8}
    scores = Counter()
    for u, p, q, v in product(CUBE, ROWS, ROWS, CUBE):
        a = answers(u, 0, p)
        b = answers(u, 1, q)
        assert sum(x != y for x, y in zip(a, b)) in (1, 3)
        scores[sum(w[j] == v[j] for w in (a, b) for j in AXES)] += 1
    assert max(scores) == 5 and scores.total() == 1024
    print('All 48 rounds. Each question appears 8 times per branch.')
    print('Wins out of 6 in all 1024 deterministic comparisons:', dict(sorted(scores.items())))


def classical():
    """Check the physical strategy path by path, before and after removing Bob's constraint."""
    for i in AXES:
        alice = Counter(u for s in SIGNS for u in CUBE if u[i] == s)
        assert alice == Counter(CUBE)
    for u in CUBE:
        first = Counter(answers(u, 0, p) for p in ROWS)
        second = Counter(answers(u, 1, p) for p in ROWS)
        corrected = Counter(change(answers(u, 1, p), 0) for p in ROWS)
        assert first == corrected
        assert len(first) == 4 and not (set(first) & set(second))
    losses = Counter()
    for i, s, f, p in CASES:
        for u in CUBE:
            if u[i] != s:
                continue
            v = answers(u, f, p)
            j, t = question(i, f), target(i, s, f, p)
            assert v[j] == t
            fixed = change(v, 0) if f else v
            if fixed[j] != t:
                losses[i, f] += 1
    assert losses == {(2, 1): 32}
    print('Classical strategy: 160/192 = 5/6. All 32 errors have i=Z and f=1.')
    print('Omit the final flip: 192/192 wins, but both gate mixtures have disjoint supports.')


def drop_axis_constraint():
    """Alice can send her label. Bob randomizes all signs except the required one."""
    for i, s in product(AXES, SIGNS):
        for f in BITS:
            law = Counter()
            for p in ROWS:
                j, t = question(i, f), target(i, s, f, p)
                allowed = [v for v in CUBE if v[j] == t]
                assert len(allowed) == 4
                law.update(allowed)
            assert law == Counter({v: 2 for v in CUBE})
    print('Drop axis hiding: perfect classical play. Each gate average is uniform at every input.')


def one_predicate():
    """Keeping only one of the two predicate constraints still permits perfect play.

    For a protected axis h, record an omitted axis k != h. For i=h draw k
    uniformly, otherwise k is the remaining axis. The same register carries u.
    On branch 1 only, negate the outgoing coordinate associated with k.
    """
    for h in AXES:
        conditional = [Counter(), Counter()]
        for i, s in product(AXES, SIGNS):
            omissions = [k for k in AXES if k not in (i, h)]
            for k, u in product(omissions, CUBE):
                if u[i] != s:
                    continue
                conditional[int(i == h)][k, u] += F(1, (1 if i == h else 2)*2*len(omissions)*4)
                for p in ROWS:
                    v = change(answers(u, 1, p), question(k, 1))
                    assert v[question(i, 1)] == target(i, s, 1, p)
                    assert answers(u, 0, p)[i] == target(i, s, 0, p)
        assert conditional[0] == conditional[1] and sum(conditional[0].values()) == 1
        for k, u in product(AXES, CUBE):
            assert Counter(answers(u, 0, p) for p in ROWS) == Counter(
                change(answers(u, 1, p), question(k, 1)) for p in ROWS)
    print('Keep just one binary predicate: perfect classical play is possible for all three choices.')


def specification():
    """Match the human tables to the scoring function and check negative controls."""
    from pathlib import Path
    o = (Path(__file__).parent / 'Result.md').read_text()
    compact = ''.join(o.split())
    for key, r in zip('IXYZ', ROWS):
        row = key + ''.join('&' + ('+' if x == 1 else '-') for x in r)
        assert row in compact, row
    for f in BITS:
        entries = []
        for i in AXES:
            z = 'XYZ'[question(i, f)]
            sign = 'r' if target(i, 1, f, ROWS[0]) == 1 else '-r'
            entries.append(f'&({z},{sign})')
        assert f'f={f}' + ''.join(entries) in compact
    # If one reverses the order of the two gates on branch 1, the Pauli
    # conjugates the already permuted axis. Count the resulting wrong labels.
    wrong = sum(target(i, s, f, p) != s * p[question(i, f)] *
                (-1 if f and i == 1 else 1) for i, s, f, p in CASES)
    assert wrong == 8
    # The extra minus on Y is essential. Without it, a register can implement
    # every target directly while preserving the channel identity.
    for u in CUBE:
        assert Counter(answers(u, 0, p) for p in ROWS) == Counter(
            change(answers(u, 1, p), 1) for p in ROWS)
    print('The tables match the code. Reversing the gate order loses 8 rounds out of 48.')
    print('Removing the Y sign change makes perfect noncontextual play possible.')


def independent_lp():
    """Optimize using a finite response register and arbitrary stochastic transitions.

    q(u,f,p,v) = w(u) K(v|u,f,p). Alice's paired preparations fix the three
    single-coordinate marginals of w, but w itself is optimized. Branch hiding
    is imposed for each (u,v). This numerical cross-check is separate from Lean.
    """
    import numpy as np
    from scipy.optimize import linprog
    shape = (8, 2, 4, 8)
    n = 8 + int(np.prod(shape))
    ix = np.arange(8, n).reshape(shape)
    cost = np.zeros(n)
    eq, rhs = [], []

    def add(value=0):
        eq.append(np.zeros(n))
        rhs.append(value)
        return eq[-1]

    add(1)[:8] = 1
    for i in AXES:
        add()[:8] = [u[i] for u in CUBE]
    for k, u in enumerate(CUBE):
        for f, b in product(BITS, range(4)):
            r = add()
            r[ix[k, f, b, :]] = 1
            r[k] = -1
            for l, v in enumerate(CUBE):
                cost[ix[k, f, b, l]] = -sum(
                    v[question(i, f)] == target(i, u[i], f, ROWS[b]) for i in AXES) / 24
    for hidden in (False, True):
        if hidden:
            for k, l in product(range(8), repeat=2):
                r = add()
                r[ix[k, 0, :, l]] = 1
                r[ix[k, 1, :, l]] = -1
        result = linprog(cost, A_eq=eq, b_eq=rhs, bounds=(0, None), method='highs')
        assert result.success and np.max(np.abs(result.eqlin.residual)) < 1e-9
        assert abs(-result.fun - (5/6 if hidden else 1)) < 1e-9
        direction = 'with' if hidden else 'without'
        print(f'LP {direction} gate identity: {-result.fun:.12f}. Variables: {n}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lp', action='store_true', help='also run the independent SciPy checks')
    args = parser.parse_args()
    specification()
    algebra()
    classical()
    drop_axis_constraint()
    one_predicate()
    if args.lp:
        independent_lp()
