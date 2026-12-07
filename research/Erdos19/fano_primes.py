"""Classify prime orders admitting a Fano labeling by three-term progressions.

A row of the relation matrix encodes x_left + x_right = 2*x_middle.
Translation sets the first Fano label to zero, leaving six columns.
A nonconstant solution in characteristic p requires p to divide every
maximal minor. All determinants below are computed in exact integers.
"""
from collections import Counter
from itertools import product
from math import gcd

LINES = ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 3, 6),
         (2, 4, 5), (1, 4, 6), (0, 5, 6))


def determinant(matrix):
    """Fraction-free Gaussian elimination with row swaps (Bareiss)."""
    a = [r[:] for r in matrix]
    previous, sign = 1, 1
    for k in range(len(a)-1):
        row = next((j for j in range(k, len(a)) if a[j][k]), None)
        if row is None:
            return 0
        if row != k:
            a[row], a[k] = a[k], a[row]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            left = a[i][k]
            for j in range(k+1, len(a)):
                numerator = pivot*a[i][j]-left*a[k][j]
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                a[i][j] = quotient
            a[i][k] = 0
        previous = pivot
    return sign*a[-1][-1]


def gcd_distribution():
    counts = Counter()
    for centers in product(range(3), repeat=7):
        matrix = []
        for line, middle in zip(LINES, centers):
            row = [0]*7
            for i, site in enumerate(line):
                row[site] = -2 if i == middle else 1
            matrix.append(row[1:])
        minors = [determinant(matrix[:skip]+matrix[skip+1:]) for skip in range(7)]
        counts[gcd(*minors)] += 1
    return dict(sorted(counts.items()))


def valid_labeling(points, p):
    return len(set(points)) == len(points) and all(
        any((points[line[(i+1)%3]]+points[line[(i+2)%3]]-2*points[line[i]]) % p == 0
            for i in range(3)) for line in LINES)


if __name__ == '__main__':
    distribution = gcd_distribution()
    assert sum(distribution.values()) == 3**7
    assert distribution == {1: 1344, 2: 504, 4: 84, 8: 105, 10: 126, 29: 24}
    example = [0, 1, 2, 5, 24, 9, 18]
    assert valid_labeling(example, 29)
    print("GCD of maximal minors, with orientation counts:", distribution)
    print("The only possible prime >= 7 is 29. A labeling modulo 29 is", example)
