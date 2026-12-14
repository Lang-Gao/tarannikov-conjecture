"""Exact checks for the local four-way split and maximal-rank partition trees."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import comb
from operator import xor
from functools import reduce


def matchings(points):
    if not points:
        yield ()
        return
    a, *remaining = points
    for j, b in enumerate(remaining):
        for rest in matchings(remaining[:j] + remaining[j+1:]):
            yield ((a, b),) + rest


def check_matchings():
    partitions = list(matchings(list(range(8))))
    direction_counts = Counter(len({x ^ y for x, y in part}) for part in partitions)
    assert direction_counts == {1: 7, 2: 42, 4: 56}
    standard = next(part for part in partitions if len({x ^ y for x, y in part}) == 4)
    orbit, perms = set(), set()
    affine_count = 0
    for basis in permutations(range(1, 8), 3):
        if reduce(xor, basis) == 0:
            continue
        images = [reduce(xor, (a for j, a in enumerate(basis) if x >> j & 1), 0)
                  for x in range(8)]
        assert len(set(images)) == 8
        for c in range(8):
            affine_count += 1
            transformed = tuple(tuple(sorted((images[x] ^ c, images[y] ^ c)))
                                for x, y in standard)
            part = tuple(sorted(transformed))
            orbit.add(part)
            if part == standard:
                perms.add(tuple(standard.index(edge) for edge in transformed))
    assert (affine_count, len(orbit), len(perms)) == (1344, 56, 24)
    print(f"Local matchings {dict(direction_counts)}. Affine group {affine_count}, "
          f"orbit {len(orbit)}, child permutations {len(perms)}.")


def vector(children, leaves):
    arity = len(children)
    assert arity in (2, 4)
    weights = Counter([leaves] if arity == 2 else [leaves // 2] * 6)
    for subtree in children:
        for value, count in subtree:
            weights[value] += arity * count
    return tuple(sorted(weights.items(), reverse=True))


def check_prefixes(small, big):
    def expand(spec):
        return [value for value, count in spec for _ in range(count)]
    a, b = expand(small), expand(big)
    total_a = total_b = 0
    for i in range(max(len(a), len(b))):
        if i < len(a):
            total_a += a[i]
        if i < len(b):
            total_b += b[i]
        assert total_a <= total_b
    assert total_a == total_b


def check_trees():
    # Multiplicity vectors are allowed to repeat. The tree count retains multiplicity.
    trees = [[()]]
    expected = [(1, 1), (1, 1), (2, 2), (4, 4), (15, 14), (155, 80)]
    for k in range(1, 6):
        s = 2 ** k
        trees.append([vector(children, s)
                      for children in combinations_with_replacement(trees[k-1], 2)])
        count = comb(len(trees[k-1]) + 1, 2)
        if k >= 2:
            trees[k].extend(vector(children, s)
                            for children in combinations_with_replacement(trees[k-2], 4))
            count += comb(len(trees[k-2]) + 3, 4)
        assert count == len(trees[k])
        assert (count, len(set(trees[k]))) == expected[k]
        binary = tuple((s >> d, 4**d) for d in range(k))
        assert trees[k].count(binary) == 1
        max_squares = sum(value**2 * n for value, n in binary)
        for spec in trees[k]:
            assert sum(value * n for value, n in spec) == s * (s - 1)
            check_prefixes(spec, binary)
            assert (sum(value**2 * n for value, n in spec) == max_squares) == (spec == binary)
        print(f"k={k}: {count} trees, {len(set(trees[k]))} multiplicity lists.")
    t, q = trees[2]
    left = vector([vector([t, t], 8), vector([q, q], 8)], 16)
    right = vector([vector([t, q], 8)] * 2, 16)
    assert left == right and t != q


if __name__ == "__main__":
    check_matchings()
    check_trees()
