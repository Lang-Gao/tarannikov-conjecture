from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import xor


def parity(a, b):
    return (a & b).bit_count() % 2


def sign(bit):
    return 1 - 2 * bit


def subspace(vectors):
    points = {0}
    for vector in vectors:
        points |= {point ^ vector for point in points}
    return sorted(points)


def add(*arrays):
    out = Counter()
    for array in arrays:
        out.update(array)
    return {point: value for point, value in out.items() if value}


def insert(pivots, vector, bit):
    while vector:
        index = vector.bit_length() - 1
        if index not in pivots:
            pivots[index] = vector, bit
            return True
        stored, value = pivots[index]
        vector ^= stored
        bit ^= value
    return bit == 0


def rank(points):
    pivots = {}
    for point in points:
        insert(pivots, point, 0)
    return len(pivots)


def consistent(equations):
    pivots = {}
    return all(insert(pivots, vector, bit) for vector, bit in equations)


def reducer(vectors):
    pivots = {}
    for vector in vectors:
        insert(pivots, vector, 0)
    echelon = [pivots[index][0] for index in sorted(pivots, reverse=True)]

    def project(x):
        for vector in echelon:
            if (x >> (vector.bit_length() - 1)) & 1:
                x ^= vector
        return x

    return project


def square(array):
    items = list(array.items())
    out = Counter({0: sum(value * value for _, value in items)})
    for i, (point, value) in enumerate(items):
        for j in range(i):
            other, coefficient = items[j]
            out[point ^ other] += 2 * value * coefficient
    return {point: value for point, value in out.items() if value}


def terminal_tree(s):
    depth = s.bit_length() - 1
    assert 1 << depth == s and s >= 2
    rows = []
    for leaf in range(s):
        path = []
        frequency = 0
        node = 0
        for level in range(depth - 1, -1, -1):
            bit = (leaf >> level) & 1
            path.append(1 << node)
            if bit:
                frequency |= 1 << node
            node = 2 * node + 1 + bit
        rows.append((path, frequency))
    assert rank(v for path, _ in rows for v in path) == s - 1
    check_frequency_cells([[(v, parity(v, f)) for v in path] for path, f in rows])
    return rows


def check_frequency_cells(cells):
    size = len(cells)
    expected_codim = size.bit_length() - 1
    assert size == 1 << expected_codim
    for cell in cells:
        assert len(cell) == rank(v for v, _ in cell) == expected_codim
        assert consistent(cell)
    for first, second in combinations(cells, 2):
        assert not consistent(first + second)


def row(path, frequency, signed_labels):
    out = {}
    for tag, coefficient in signed_labels.items():
        for point in subspace(path):
            assert tag ^ point not in out
            out[tag ^ point] = coefficient * sign(parity(point, frequency))
    return out


def inverse(positive, negative, p):
    out = {}
    for point in positive.keys() | negative.keys():
        a = positive.get(point, 0)
        c = negative.get(point, 0)
        assert (a ^ c) & 1 == 0
        if a + c:
            out[point] = (a + c) // 2
        if a - c:
            out[point ^ p] = (a - c) // 2
    return out


def labels(row_array, tags, tag_mask):
    return {point: value for point, value in row_array.items() if (point & tag_mask) in tags}


def product_minus(coefficients):
    return reduce(lambda a, b: a * b, coefficients, 1) == -1


def pure_labels(u, v, signs):
    assert product_minus(signs)
    return dict(zip((0, u, v, u ^ v), signs))


def check_plane(plane, m):
    assert len(plane) == m and set(map(abs, plane.values())) == {1}
    origin = min(plane)
    pivots = {}
    for point, value in plane.items():
        assert insert(pivots, point ^ origin, int(value != plane[origin]))
    assert len(pivots) == m.bit_length() - 1
    return list(pivots.values())


def check_partition(planes, expected, m):
    assert len(planes) == m
    assert add(*planes) == expected
    check_frequency_cells([check_plane(plane, m) for plane in planes])


def mixed_residual_planes(residual, path, f_i, f_j, translation, u_i, u_j, p, private_mask):
    shared_t = subspace(path)
    r = [t for t in shared_t if parity(t, f_i ^ f_j) == 0]
    r_lift = [t ^ (p if parity(t, translation) else 0) for t in r]
    quotient = reducer(r_lift)
    assert len(r_lift) == len(shared_t) // 2
    assert len(residual) == 8 * len(r_lift)
    k = u_i ^ u_j
    quot_lines = []
    for tag in (0, u_i, u_j, k):
        actual = labels(residual, {tag}, private_mask)
        ends = sorted({quotient(point) for point in actual})
        assert len(ends) == 2
        for end in ends:
            assert end in actual
            for lift in r_lift:
                twist = sign(parity(lift & (p - 1), f_i))
                assert actual[end ^ lift] == actual[end] * twist
        assert len(actual) == 2 * len(r_lift)
        quot_lines.append(ends)
    l0, li, lj, lk = quot_lines
    assert l0[0] ^ l0[1] == lk[0] ^ lk[1] == quotient(p)
    slope0 = residual[l0[0]] * residual[l0[1]]
    slopek = residual[lk[0]] * residual[lk[1]]
    assert slope0 == -slopek
    assert li[0] ^ li[1] == lj[0] ^ lj[1]
    assert li[0] ^ li[1] != quotient(p)
    assert residual[li[0]] * residual[li[1]] == -residual[lj[0]] * residual[lj[1]]
    for choices in product((0, 1), repeat=4):
        chosen = [line[bit] for line, bit in zip(quot_lines, choices)]
        if reduce(xor, chosen):
            continue
        if product_minus(residual[point] for point in chosen):
            continue
        complement = [line[1 - bit] for line, bit in zip(quot_lines, choices)]
        assert not reduce(xor, complement)
        assert not product_minus(residual[point] for point in complement)
        break
    else:
        raise AssertionError("no zero-XOR, positive-product transversal")
    return [
        {point ^ lift: residual[point ^ lift] for point in roots for lift in r_lift}
        for roots in (chosen, complement)
    ]


def four_signs(number):
    first_three = tuple(sign((number >> b) & 1) for b in range(3))
    return first_three + (-first_three[0] * first_three[1] * first_three[2],)


def build_and_check(s, translation, variant, mixed, check_convolution):
    m = 2 * s
    depth = s.bit_length() - 1
    w_dimension = s - 1
    p = 1 << (w_dimension + 2 * s)
    w_mask = (1 << w_dimension) - 1
    private_mask = (p - 1) ^ w_mask
    rows = terminal_tree(s)
    check_frequency_cells([
        [(v, parity(v, f ^ translation)) for v in path] for path, f in rows
    ])
    private = [(1 << (w_dimension + 2 * i), 1 << (w_dimension + 2 * i + 1))
               for i in range(s)]
    plus_rows = [
        row(path, f, pure_labels(u, v, (1, 1, 1, -1)))
        for (path, f), (u, v) in zip(rows, private)
    ]
    i = (2 * (variant % (s // 2))) if mixed else variant % s
    j = i + 1
    minus_rows = []
    for k, ((path, f), (u, v)) in enumerate(zip(rows, private)):
        if mixed and k in (i, j):
            other = private[i if k == j else j][0]
            cross_signs = four_signs(variant % 8 if k == i else variant // 8 % 8)
            tags = dict(zip((v, u ^ v, other, u ^ other), cross_signs))
            assert reduce(xor, tags) == 0 and product_minus(tags.values())
        else:
            centre = -1 if not mixed and k == i else 1
            signu = sign((variant + k) % 2)
            signv = sign(((variant + k) // 2) % 2)
            tags = pure_labels(u, v, (centre, signu, signv, -centre * signu * signv))
        minus_rows.append(row(path, f ^ translation, tags))
    a = add(*plus_rows)
    c = add(*minus_rows)
    assert a[0] == s and c.get(0, 0) == s - 2
    b = inverse(a, c, p)
    assert b[0] == s - 1 and b[p] == 1
    assert all(abs(value) == 1 for point, value in b.items() if point)
    assert rank(a) == 3 * s - 1 and rank(b) == 3 * s
    assert rank(b) + b[0] == 2 * m - 1
    if check_convolution:
        assert square(a) == square(c) == square(b) == {0: m * m}

    planes = []
    for k, (u, v) in enumerate(private):
        if mixed and k in (i, j):
            continue
        block = inverse(plus_rows[k], minus_rows[k], p)
        planes.extend([labels(block, {0, u}, private_mask),
                       labels(block, {v, u ^ v}, private_mask)])
    if mixed:
        path_i, f_i = rows[i]
        path_j, f_j = rows[j]
        assert path_i == path_j
        group = inverse(add(plus_rows[i], plus_rows[j]), add(minus_rows[i], minus_rows[j]), p)
        u_i, v_i = private[i]
        u_j, v_j = private[j]
        planes.extend([labels(group, {v_i, u_i ^ v_i}, private_mask),
                       labels(group, {v_j, u_j ^ v_j}, private_mask)])
        residual = labels(group, {0, u_i, u_j, u_i ^ u_j}, private_mask)
        planes.extend(mixed_residual_planes(residual, path_i, f_i, f_j, translation,
                                           u_i, u_j, p, private_mask))
    check_partition(planes, b, m)
    assert all(len(plane) == 1 << (depth + 1) for plane in planes)
    return b, planes, p


def main():
    for s in (2, 4, 8, 16):
        total = 0
        translations = sorted({0, 1, (1 << (s - 1)) - 1})
        variants = range(64) if s <= 8 else (0, 1, 2, 3, 8, 17, 32, 63)
        for translation in translations:
            for mixed in (False, True):
                for variant in (range(4) if not mixed else variants):
                    build_and_check(s, translation, variant, mixed,
                                    check_convolution=translation == 0 and variant == 0)
                    total += 1
        print(f"s={s}: {total} exact first inverse folds; all split into {2 * s} signed {2 * s}-flats.")


if __name__ == "__main__":
    main()

