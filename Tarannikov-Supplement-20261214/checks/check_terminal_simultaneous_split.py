"""Exact check of simultaneous centre-cell completion in a terminal binary tree."""
from itertools import combinations, product
import check_first_inverse as first
from check_heavy_equality_lifts import unit_extremum
import check_second_inverse_sections as second


def xor_parity(x, y):
    return (x & y).bit_count() % 2


def affine_signs(frequencies, signs, expected_dimension):
    rank = first.rank
    insert = first.insert
    offset = min(frequencies)
    assert len(frequencies) == 1 << expected_dimension
    assert rank(x ^ offset for x in frequencies) == expected_dimension
    pivots = {}
    for f in frequencies:
        assert insert(pivots, f ^ offset, int(signs[f] != signs[offset]))


def cells_terminal_s4():
    s, m, dimension = 4, 8, 11
    paths = first.terminal_tree(s)
    private = [(1 << (s - 1 + 2 * i), 1 << (s + 2 * i)) for i in range(s)]
    a = first.add(*[
        first.row(path, frequency, first.pure_labels(u, v, (1, 1, 1, -1)))
        for (path, frequency), (u, v) in zip(paths, private)
    ])
    values = second.walsh(a, dimension)
    assert set(values) == {-m, m}
    regions = [frozenset(f for f in range(1 << dimension)
                         if all(xor_parity(f ^ xi, v) == 0 for v in path))
               for path, xi in paths]
    negatives = [u | v for u, v in private]

    def half(i, d, positive=True):
        bit = int(positive) ^ xor_parity(negatives[i], d)
        return frozenset(f for f in regions[i] if xor_parity(f, d) == bit)

    def bad_or_good(cell, positive):
        if positive:
            assert {values[f] for f in cell} == {m}
        affine_signs(cell, values, dimension - 3)

    counts = []
    for i, j in ((0, 1), (2, 3)):
        labels_i = [private[i][0], private[i][1], negatives[i]]
        labels_j = [private[j][0], private[j][1], negatives[j]]
        candidates = []
        for k, labels in ((i, labels_i), (j, labels_j)):
            for d in labels:
                candidates.append((half(k, d), ("single", k, d)))
        for di, dj, b, c in product(labels_i, labels_j, (0, 1), (0, 1)):
            a_i = frozenset(f for f in half(i, di) if xor_parity(f, dj) == b)
            a_j = frozenset(f for f in half(j, dj) if xor_parity(f, di) == c)
            candidates.append((a_i | a_j, ("double", di, dj, b, c)))
        assert len(candidates) == 42
        by_key = {key: cell for cell, key in candidates}
        for cell, _ in candidates:
            bad_or_good(cell, True)
        families = [()]
        families += [(i,) for i in range(len(candidates))]
        families += [(a, b) for a, b in combinations(range(len(candidates)), 2)
                     if not candidates[a][0] & candidates[b][0]]
        assert not any(not (candidates[a][0] & candidates[b][0]
                            or candidates[a][0] & candidates[c][0]
                            or candidates[b][0] & candidates[c][0])
                       for a, b, c in combinations(range(len(candidates)), 3))
        assert len(families) == 70
        for indices in families:
            selected = [candidates[n] for n in indices]
            keys = [key for _, key in selected]
            if any(key[0] == "double" for key in keys):
                _, di, dj, b, c = keys[0]
                assert keys[0][0] == "double"
                other = ("double", di, dj, 1 - b, 1 - c)
                if len(keys) == 2:
                    assert keys[1] == other
                completion = [selected[0][0], by_key[other], half(i, di, False), half(j, dj, False)]
            else:
                choices = {i: labels_i[0], j: labels_j[0]}
                choices.update({k: d for _, k, d in keys})
                completion = [half(k, d, positive) for k, d in choices.items()
                              for positive in (True, False)]
            for cell, _ in selected:
                assert cell in completion
            for cell in completion:
                bad_or_good(cell, False)
            assert all(not a & b for a, b in combinations(completion, 2))
            assert frozenset().union(*completion) == regions[i] | regions[j]
        counts.append(len(families))
    print(f"s=4 binary terminal: 84 centre cells, {counts[0]*counts[1]} disjoint families completed.")


def distinguish_mass_minimal_cuts_from_free_cuts():
    build = unit_extremum
    a = build(2)
    cut = {x for x in a if x & 1}
    positive_plane = {0, 3, 16, 19}
    assert cut == {1, 3, 17, 19}
    assert sum(a[x] * a[x] for x in cut) == 4
    assert cut & positive_plane == {3, 19}
    good_frequencies = [f for f in range(64)
                        if all(xor_parity(x, f) == int(a[x] < 0) for x in positive_plane)]
    values = second.walsh(a, 6)
    assert len(good_frequencies) == 16
    assert {values[f] for f in good_frequencies} == {4}
    assert {second.fold_rank(a, x) for x in cut} == {4}
    print("m=4: a mass-minimal cut can hit a centre plane; none of its axes is free.")


if __name__ == "__main__":
    cells_terminal_s4()
    distinguish_mass_minimal_cuts_from_free_cuts()

