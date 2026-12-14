"""Test the second inverse fold obtained by flipping pieces of first inverse rows."""
from collections import Counter
from check_first_inverse import build_and_check

import numpy as np


def walsh(array, dimension):
    out = np.zeros(1 << dimension, dtype=np.int32)
    for point, value in array.items():
        out[point] = value
    width = 1
    while width < len(out):
        boxes = out.reshape((-1, 2 * width))
        left = boxes[:, :width].copy()
        right = boxes[:, width:].copy()
        boxes[:, :width] = left + right
        boxes[:, width:] = left - right
        width <<= 1
    return out


def all_centres_one(planes):
    for bits in range(1 << len(planes)):
        indices = [i for i in range(len(planes)) if (bits >> i) & 1]
        if sum(planes[i].get(0, 0) for i in indices) == 1:
            yield indices


def fold_rank(array, point):
    pivot = 1 << (point.bit_length() - 1)
    folded = Counter()
    direction = 1 if array[point] > 0 else -1
    for x, value in array.items():
        if x & pivot:
            folded[x ^ point] += direction * value
        else:
            folded[x] += value
    pivots = {}
    for x, v in folded.items():
        if not v:
            continue
        while x:
            j = x.bit_length() - 1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def measure_second_inverse():
    m, dimension = 8, 12
    counts = Counter()
    examples = {}
    for translation in (0, 1, 7):
        for mixed in (False, True):
            for variant in (range(4) if not mixed else range(64)):
                a, planes, e = build_and_check(4, translation, variant, mixed, False)
                a_square = walsh({x: c * c for x, c in a.items()}, dimension)
                a_free = np.flatnonzero(a_square == m * m - 2 * m)
                e_free = a_free[(a_free & e) != 0]
                assert len(e_free)
                axes = [x for x, v in a.items() if x and abs(v) == 1
                        and fold_rank(a, x) == dimension - 1]
                possible_free = [int(f) for f in a_free
                                 if any((x & int(f)).bit_count() & 1 for x in axes)]
                assert len(possible_free) >= len(e_free)
                sketches = [
                    walsh({x: v * a.get(x, 0) for x, v in plane.items() if a.get(x, 0)},
                          dimension)
                    for plane in planes
                ]
                for indices in all_centres_one(planes):
                    correlation = a_square.copy()
                    c = Counter(a)
                    for i in indices:
                        correlation -= 2 * sketches[i]
                        c.subtract({x: 2 * v for x, v in planes[i].items()})
                    maximum = int(correlation.max())
                    assert maximum <= m * m - 2 * m
                    c_square = walsh({x: v * v for x, v in c.items() if v}, dimension)
                    assert c[0] == 1
                    e_clean = bool(np.any(c_square[e_free] == m * m - 2 * m))
                    any_clean = bool(np.any(c_square[possible_free] == m * m - 2 * m))
                    key = (mixed, maximum == m * m - 2 * m, e_clean, any_clean)
                    counts[key] += 1
                    examples.setdefault(key, (translation, variant, indices, maximum))
    assert counts == {(False, True, True, True): 1152, (True, True, True, True): 18432}
    print("(mixed, target P succeeds, some fixed-e clean cut, some A d0 clean cut)")
    for key in sorted(counts):
        print(key, counts[key], "example:", examples[key])


if __name__ == "__main__":
    measure_second_inverse()

