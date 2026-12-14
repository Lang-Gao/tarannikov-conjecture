from collections import Counter


def rank(points):
    pivots = {}
    for point in points:
        while point:
            pivot = point.bit_length()
            if pivot not in pivots:
                pivots[pivot] = point
                break
            point ^= pivots[pivot]
    return len(pivots)


def join(left, right, shifted):
    left_width = max(left).bit_length()
    right_width = max(right).bit_length()
    selector = 1 << (left_width + right_width)
    offset = selector << 1 if shifted else 0
    array = Counter()
    for point, value in left.items():
        array[point] += value
        array[point ^ selector] += value
    for point, value in right.items():
        base = (point << left_width) ^ offset
        array[base] += value
        array[base ^ selector] -= value
    return {point: value for point, value in array.items() if value}, selector, offset


def unit_extremum(exponent):
    if exponent == 0:
        return {0: 1}
    side = unit_extremum(exponent - 1)
    return join(side, side, shifted=True)[0]


def terminal_extremum(exponent):
    if exponent == 1:
        return unit_extremum(1)
    side = terminal_extremum(exponent - 1)
    return join(side, side, shifted=False)[0]


def square(array):
    items = list(array.items())
    output = Counter({0: sum(value * value for value in array.values())})
    for i, (point, value) in enumerate(items):
        for other in range(i):
            q, weight = items[other]
            output[point ^ q] += 2 * value * weight
    return {point: value for point, value in output.items() if value}


def fold(array, axis, sign):
    assert axis > 0 and axis.bit_count() == 1
    out = Counter()
    for point, value in array.items():
        out[point & ~axis] += value * (sign if point & axis else 1)
    return {point: value for point, value in out.items() if value}


def check_extremum(array, m):
    assert square(array) == {0: m * m}
    assert rank(array) + array[0] == 2 * m - 1


def reverse_bucket_profile(parent, child, axis):
    width = max(parent).bit_length()
    profile = Counter()
    for base in {point & ~axis for point in parent}:
        left = parent.get(base, 0)
        right = parent.get(base | axis, 0)
        quotient = child.get(base, 0)
        assert left + right == quotient
        assert (left * left + right * right - quotient * quotient) // 2 == -left * right
        profile[base] = -left * right
    assert axis == 1 << (width - 1)
    return {base: energy for base, energy in profile.items() if energy}


def fast_walsh(array, width):
    values = [array.get(point, 0) for point in range(1 << width)]
    step = 1
    while step < len(values):
        for start in range(0, len(values), step << 1):
            for left in range(start, start + step):
                v, w = values[left], values[left + step]
                values[left], values[left + step] = v + w, v - w
        step <<= 1
    return values


def verify_single_bucket_family():
    for h in range(3, 6):
        m = 1 << h
        unit_quarter = unit_extremum(h - 2)
        left = join(unit_quarter, unit_quarter, shifted=False)[0]
        right = unit_extremum(h - 1)
        assert left[0] == 2 and all(abs(value) == 1 for x, value in left.items() if x)
        assert right[0] == 1 and set(map(abs, right.values())) == {1}
        parent, p, q = join(left, right, shifted=True)
        child = fold(parent, q, 1)
        opposite = fold(parent, q, -1)
        check_extremum(parent, m)
        check_extremum(child, m)
        assert square(opposite) == {0: m * m}
        assert rank(parent) == rank(child) + 1
        assert parent[0] == parent[p] == 2
        assert all(abs(value) == 1 for x, value in parent.items() if x not in {0, p})
        assert child[0] == 3 and all(abs(value) == 1 for x, value in child.items() if x)
        assert opposite[0] == 1 and opposite[p] == 3
        assert (parent[0], parent[q]) == (2, 1)
        assert (parent[p], parent[p ^ q]) == (2, -1)
        assert reverse_bucket_profile(parent, child, q) == {0: -2, p: 2}
        assert len(child) == m * m - 8
        assert len(parent) == m * m - 6
        if h == 3:
            values = fast_walsh(parent, rank(parent))
            assert Counter(values) == Counter({8: 5120, -8: 3072})
            print(f"m=8 explicit selectors p={p}, q={q}, rank {rank(parent)}, 58 coefficients.")
            print("Occupied coefficient counts:", sorted(Counter(parent.values()).items()))
        print(f"m={m}: one-bucket creation at c=2, folded centre 3, rank {rank(parent)}.")


def verify_larger_coefficients():
    for h in range(3, 6):
        m = 1 << h
        terminal = terminal_extremum(h - 1)
        ordinary = unit_extremum(h - 1)
        expected = m // 4
        assert terminal[0] == expected
        shifted, p, q = join(terminal, ordinary, shifted=True)
        aligned, p_aligned, _ = join(terminal, ordinary, shifted=False)
        check_extremum(shifted, m)
        check_extremum(aligned, m)
        assert (shifted[0], shifted[p]) == (expected, expected)
        assert (aligned[0], aligned.get(p_aligned, 0)) == (expected + 1, expected - 1)
        assert fold(shifted, q, 1) == aligned
        print(f"m={m}: shifted noncentral value {expected}, aligned noncentral value {expected-1}.")


if __name__ == "__main__":
    verify_single_bucket_family()
    verify_larger_coefficients()

