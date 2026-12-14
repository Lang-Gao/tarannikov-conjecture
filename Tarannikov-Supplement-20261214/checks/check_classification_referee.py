from collections import Counter
from itertools import combinations, product


def sign(address, tag):
    return 1 - 2 * ((address & tag).bit_count() & 1)


def coefficients(values):
    return tuple(sum(value * sign(address, tag)
                     for address, value in enumerate(values))
                 for tag in range(len(values)))


def check_local_fourier():
    four_signs = Counter()
    for values in product((-1, 1), repeat=4):
        spectrum = coefficients(values)
        weights = tuple(sorted(abs(c) for c in spectrum))
        four_signs[weights] += 1
        if all(abs(c) == 2 for c in spectrum):
            assert sum(c < 0 for c in spectrum) % 2 == 1
    assert four_signs == {(0, 0, 0, 4): 8, (2, 2, 2, 2): 8}

    allowed = {0, 1, 2, 4, 7}
    sparse_signs = Counter()
    for values in product((-1, 1), repeat=8):
        spectrum = coefficients(values)
        support = {index for index, c in enumerate(spectrum) if c}
        if not support.issubset(allowed):
            continue
        if len(support) == 1:
            assert all(abs(spectrum[index]) == 8 for index in support)
            sparse_signs['monomial'] += 1
            continue
        assert support == {1, 2, 4, 7}
        assert all(abs(spectrum[index]) == 4 for index in support)
        assert sum(spectrum[index] < 0 for index in support) % 2 == 1
        sparse_signs['affine quartet'] += 1
    assert sparse_signs == {'monomial': 10, 'affine quartet': 8}
    print(f'four points, full enumeration: {dict(four_signs)}')
    print(f'eight points, sparse catalogue: {dict(sparse_signs)}')

    for affine in product((0, 1), repeat=4):
        values = []
        for address in range(8):
            a, b, d = ((address >> bit) & 1 for bit in range(3))
            exponent = (a * (b ^ d) ^ affine[0] ^ (affine[1] * a)
                        ^ (affine[2] * b) ^ (affine[3] * d))
            values.append((-1) ** exponent)
        spectrum = coefficients(values)
        shifts = {index for index, c in enumerate(spectrum) if c}
        assert len(shifts) == 4
        assert all(abs(spectrum[index]) == 4 for index in shifts)
        representative = min(shifts)
        assert {point ^ representative for point in shifts} == {0, 1, 6, 7}
    print('quartet obstruction carrier: all 16 affine phases checked')


def rank_two_cell_masks(size):
    masks = set()
    for a, b in combinations(range(1, size), 2):
        for av, bv in product((-1, 1), repeat=2):
            cell = sum(1 << address for address in range(size)
                       if sign(address, a) == av and sign(address, b) == bv)
            masks.add(cell)
    return masks


def check_binary_terminal():
    # The lowest order with two terminal components has one address bit
    # and four private bits. Each component has one negative address.
    size = 32
    entire = (1 << size) - 1
    masks = rank_two_cell_masks(size)
    assert len(masks) == 620
    choices_checked = 0
    for negative_first, negative_second in product(range(4), repeat=2):
        negative_mask = 0
        for address in range(size):
            branch = address & 1
            if branch == 0:
                is_negative = ((address >> 1) & 3) == negative_first
            else:
                is_negative = ((address >> 3) & 3) == negative_second
            if is_negative:
                negative_mask |= 1 << address
        positive_cells = sorted(cell for cell in masks if not (cell & negative_mask))
        assert len(positive_cells) == 42
        affine_sign_cells = set()
        for cell in masks:
            for tag in range(size):
                character_mask = sum(1 << address for address in range(size)
                                     if sign(address, tag) < 0)
                if neg := ((negative_mask ^ character_mask) & cell):
                    if neg != cell:
                        continue
                affine_sign_cells.add(cell)
                break

        completions = set()
        for first in affine_sign_cells:
            remaining = entire ^ first
            for second in affine_sign_cells:
                if second & first or second <= first:
                    continue
                for third in affine_sign_cells:
                    if third & (first | second) or third <= second:
                        continue
                    fourth = remaining ^ second ^ third
                    if fourth <= third or fourth not in affine_sign_cells:
                        continue
                    members = set((first, second, third, fourth)) & set(positive_cells)
                    for count in range(len(members) + 1):
                        completions.update(frozenset(family)
                                           for family in combinations(members, count))
        families = [()]
        for cell in positive_cells:
            families.extend(family + (cell,) for family in tuple(families)
                            if not any(cell & member for member in family))
        for family in families:
            assert frozenset(family) in completions
        choices_checked += len(families)
    print(f'terminal positive completion: 16 sign choices, {choices_checked} disjoint families')


def binary_rank(tags):
    pivots = {}
    for tag in tags:
        while tag:
            pivot = tag.bit_length()
            if pivot not in pivots:
                pivots[pivot] = tag
                break
            tag ^= pivots[pivot]
    return len(pivots)


def check_minimum_cut_can_be_nonfree():
    values = []
    for address in range(64):
        a, d, e, delta, x, y = ((address >> bit) & 1 for bit in range(6))
        exponent = d * e if a == 0 else x ^ (delta * (x ^ y))
        values.append((-1) ** exponent)
    scaled = coefficients(values)
    assert all(coeff % 16 == 0 for coeff in scaled)
    row = {tag: coeff // 16 for tag, coeff in enumerate(scaled) if coeff}
    assert row[0] == 1 and binary_rank(row) == 6
    assert all(abs(coeff) == 1 for coeff in row.values())
    p = 4
    cut = {tag: coeff for tag, coeff in row.items() if tag & p}
    assert cut == {4: 1, 5: 1, 6: -1, 7: -1}
    folded = {tag for tag in range(64) if not (tag & p) and
              row.get(tag, 0) + row[p] * row.get(tag ^ p, 0)}
    assert binary_rank(folded) == 4
    print('minimum ordinary cut: mass 4, rank 6 before folding, rank 4 after folding')


if __name__ == '__main__':
    check_local_fourier()
    check_binary_terminal()
    check_minimum_cut_can_be_nonfree()

