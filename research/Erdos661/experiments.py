"""Exact pinned squared distances on rational rings and prime polygon chords."""
from collections import Counter
from functools import reduce
from itertools import combinations

from sympy import Poly, Symbol, cyclotomic_poly


def rational_shells(staggered):
    # In the balanced construction the red exponents are even and the blue
    # exponents odd. Both colors use the same rings and contain 9,600 points.
    order = 240 if staggered else 120
    angles = range(1, 240, 2) if staggered else range(120)
    x = Symbol('x')
    modulus = Poly(cyclotomic_poly(order, x), x)
    degree = modulus.degree()
    powers = [Poly(x**k, x) % modulus for k in range(order)]

    def twice_cosine(k):
        return powers[k % order] + powers[-k % order]

    roots = {2: twice_cosine(order//8),
             3: twice_cosine(order//12),
             5: 1 + 2*twice_cosine(order//5)}
    fibers = Counter()
    for d in (1, 2, 3, 5, 6, 10, 15, 30):
        factors = [value for prime, value in roots.items() if d % prime == 0]
        root = reduce(lambda a, b: (a*b) % modulus, factors, Poly(1, x))
        assert (root*root - d) % modulus == Poly(0, x)
        projections = [(root*twice_cosine(k) % modulus).as_dict() for k in angles]
        for j in range(1, 11):
            for coeffs in projections:
                # The coefficient vector of 9 times the squared distance to 1.
                palette_key = tuple(
                    (9 + d*j*j if i == 0 else 0) - 3*j*int(coeffs.get((i,), 0))
                    for i in range(degree)
                )
                fibers[palette_key] += 1
    assert sum(fibers.values()) == 9600
    if staggered:
        assert (0,)*degree not in fibers
    return len(fibers), max(fibers.values())


def chord_points(prime):
    # A consists of unordered vertex sums. B consists of differences with k<l.
    # For prime p, Phi_p has all coefficients 1. Every squared-distance
    # polynomial evaluates to 4 at x=1, so equality at zeta_p means equality
    # of all coefficients after cyclic reduction modulo x^p-1.
    fibers = Counter()
    for k, ell in combinations(range(prime), 2):
        coeffs = Counter({0: 4})
        for exponent, sign in [(1, 1), (k, -1), (k-1, -1),
                               (ell, 1), (ell-1, 1), (k-ell, -1)]:
            coeffs[exponent % prime] += sign
            coeffs[-exponent % prime] += sign
        assert sum(coeffs.values()) == 4
        palette_key = tuple(sorted((i, a) for i, a in coeffs.items() if a))
        fibers[palette_key] += 1
    return sum(fibers.values()), len(fibers), max(fibers.values())


if __name__ == '__main__':
    print('shared directions, including zero distance:', rational_shells(False))
    print('balanced alternating directions:', rational_shells(True))
    for prime in [7, 11, 17, 31, 61, 127, 257]:
        print('chords:', prime, *chord_points(prime))
