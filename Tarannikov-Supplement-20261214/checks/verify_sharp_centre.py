"""Check fixed-centre extremizers and all sign functions on at most 16 inputs.

The second check covers only the small ambient spaces indicated. General
attainment and the upper bounds use the proof in proofs/02-Profile.md and proofs/03-Upper.md.
"""
from collections import Counter
from itertools import product


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def capacity(h, b):
    return (h+1)*b - sum((j-1).bit_length() for j in range(1, b+1))


def extremizer(h, b):
    """Return the sparse physical array for a minimum-depth binary tree."""
    m = 1 << h
    if b == 0:
        return {0: m}
    cells = [()]
    next_axis = 0
    while len(cells) < b:
        leaf = cells.pop(0)
        cells.extend(leaf + ((next_axis, bit),) for bit in (0, 1))
        next_axis += 1
    coeffs = Counter({0: m})
    for leaf in cells:
        normals = list(leaf)
        assert len(normals) <= h
        while len(normals) < h+1:
            normals.append((next_axis, 0))
            next_axis += 1
        cell = {0: -1}
        for i, bit in normals:
            cell.update({x ^ (1 << i): c * (-1)**bit for x, c in cell.items()})
        assert len(cell) == 2*m
        coeffs.update(cell)
    assert next_axis == capacity(h, b)
    return {x: a for x, a in coeffs.items() if a}


def walsh(a):
    a = list(a)
    t = 1
    while t < len(a):
        for j in range(0, len(a), 2*t):
            for i in range(j, j+t):
                a[i], a[i+t] = a[i]+a[i+t], a[i]-a[i+t]
        t *= 2
    return a


def all_signs(n):
    N = 1 << n
    tested = Counter()
    equal = Counter()
    for signs in product((-1, 1), repeat=N):
        sums = walsh(signs)
        r = rank(i for i,a in enumerate(sums) if a)
        for h in range(4):
            m = 1 << h
            if any((a*m) % N for a in sums):
                continue
            b = m-abs(sums[0]*m//N)
            bound = capacity(h, b)
            assert r <= bound, (signs, h, b, r)
            tested[h] += 1
            equal[h] += int(r == bound)
    print(f"Boolean signs n={n}, integral scalings and equality cases by h:",
          [(h, tested[h], equal[h]) for h in range(4)])


def check_shapes():
    # The three numerical types from the terminal component theorem.
    checked = 0
    for j in range(1, 51):
        for v in range(16):
            a = 1 << v
            types = [(1, 1 << j, (1 << j)-1, j+1)]
            if j >= 2:
                types.append((2, 1 << j, 1, 2*j))
            if j == 3:
                types.append((3, 8, 6, 6))
            for kind, P, Y, n in types:
                cost = n - ((a*P).bit_length()-1) - a*(P-Y)
                assert (cost > 0) == (kind == 3 and a == 1)
                if cost > 0:
                    assert cost == 1 and a*(P-Y) == 2
                if a*(P-Y) == 1:
                    assert kind == 1 and a == 1 and cost == 0
                checked += 1
    print(f"terminal parameter samples={checked}")


def main():
    for h in range(7):
        m = 1 << h
        transformed = 0
        for b in range(m+1):
            a = extremizer(h, b)
            assert sum(v*v for v in a.values()) == m*m
            r = rank(a)
            c = m-b
            assert a.get(0, 0) == c and r == capacity(h, b)
            assert r == min(j*b+(1 << (h+1-j))-1 for j in range(1, h+2))
            if c:
                assert max(map(abs, a.values())) == c
            else:
                assert set(map(abs, a.values())) == {1}
            if r <= 15:
                values = walsh(a.get(i, 0) for i in range(1 << r))
                assert all(abs(x) == m for x in values)
                assert 2*m*sum(x < 0 for x in values) == (1 << r)*b
                transformed += 1
        print(f"h={h}, all {m+1} centre values, direct Walsh transforms={transformed}")
    check_shapes()
    for n in range(5):
        all_signs(n)


if __name__ == "__main__":
    main()
