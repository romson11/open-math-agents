# A 13-coloring with a cyclic symmetry of order 13

**Theorem.** Let \(H\) be a linear hypergraph on 13 points, with distinct supports of size at least two. If an automorphism of \(H\) cycles through all 13 points, then \(H\) has a proper edge coloring with at most 13 colors.

This covers every vertex-transitive linear hypergraph on 13 points. By orbit–stabilizer, transitivity makes the order of its automorphism group divisible by 13. Cauchy's theorem supplies an element of order 13, which on 13 points acts as a single cycle. In fact, it suffices that the family of supports of size at least three be vertex-transitive: completing it with all uncovered pairs preserves its symmetries, and its coloring restricts to any allowed subset of those pairs.

In the EFL formulation, the points are clique indices and the supports record the clique memberships of shared vertices. After coloring those supports, the private vertices in each clique can receive its unused colors, giving chromatic number 13.

Identify the points with \(\mathbb Z_{13}\) so that the automorphism is addition by one. If the full 13-point support occurs, linearity allows no other support. Otherwise, every orbit of supports has length 13, because a nonempty proper subset of a group of prime order has trivial translation stabilizer. Add every two-point support whose pair is still uncovered. This preserves translation invariance and linearity, and a coloring of the enlarged family restricts to the original one.

There are six undirected nonzero difference classes \(\{\pm d\}\). Each pair in a base support must have its own difference class, and the class cannot appear in a different base support. Indeed all pairs of a given class are translates of one another. A repetition would put a pair into two different supports, since the stabilizer of the base support is trivial. Conversely the enlarged family covers every pair, so the difference classes of its base supports partition these six classes.

Consequently every support has size at most four. A four-point base support uses all six classes, leaving just 13 translates to color individually. Otherwise, write \(t\) and \(p\) for the numbers of triple and pair orbits. Then \(3t+p=6\).

- If \(t=0\), color the pair \(\{x,y\}\) with \(x+y\) modulo 13. Colors at a fixed point are distinct.
- If \(t=2\), there are no pair supports. Choose base triples \(A,B\). At most nine shifts \(j\) make \(A\) meet \(B+j\), since such a shift must lie in \(A-B\). Choose a disjoint shift. For each \(i\), give \(A+i\) and \(B+j+i\) the same color \(i\).
- If \(t=1\), affine changes of coordinates put the base triple into one of the forms \(T=\{0,1,3\}\) or \(T=\{0,1,4\}\). To see this, normalize two points to \(0,1\), with third coordinate \(c\). Among \(2,\ldots,12\), the three values \(2,7,12\) form arithmetic progressions and violate the distinct-difference condition. Permuting the three base points and renormalizing interchanges \(c\), \(1-c\), \(1/c\), \(1/(1-c)\), \(c/(c-1)\), and \((c-1)/c\). The two resulting classes are \(\{3,5,6,8,9,11\}\) and \(\{4,10\}\).

For the one-triple-orbit case, in these normalized coordinates give the pair \(\{x,y\}\) color \(x+y\) modulo 13. Give \(T+i\) color \(2i+s\), where \(s=3\) for the first form and \(s=12\) for the second. Since multiplication by two permutes \(\mathbb Z_{13}\), all 13 triples have distinct colors. A pair at \(i+t\) could have the triple’s color only if its other endpoint were \(i+s-t\). The difference between its endpoints is therefore \(s-2t\). The following table gives these differences, with \(t\) taken in increasing order.

| \(T\) | \(s\) | \(s-2t\pmod {13}\) | Difference classes used by the triples |
|---|---:|---|---|
| \(\{0,1,3\}\) | 3 | \(3,1,10\) | \(\pm1,\pm2,\pm3\) |
| \(\{0,1,4\}\) | 12 | \(12,10,4\) | \(\pm1,\pm3,\pm4\) |

Every listed difference belongs to a class already covered by the triple orbit, so its pair is absent. This verifies the coloring and finishes the proof.

## Reproducible finite check

The following Python code enumerates all normalized families for the fixed labeled 13-cycle. It constructs the stated coloring and checks every incidence for each family.

~~~python
from itertools import combinations

n = 13
def shift(B, j):
    return tuple(sorted((x + j) % n for x in B))

def differences(B):
    return {min((x-y) % n, (y-x) % n) for x, y in combinations(B, 2)}

def bases(size):
    return [B for B in combinations(range(n), size)
            if B == min(shift(B, j) for j in range(n))
            and len(differences(B)) == size * (size - 1) // 2]

triples, quads = bases(3), bases(4)
families = [()] + [(A,) for A in triples + quads]
families += [(A, B) for A, B in combinations(triples, 2)
             if differences(A).isdisjoint(differences(B))]
families.append((tuple(range(n)),))

for family in families:
    colors = {}
    mul, offset = 1, 0
    if len(family) == 1:
        A, = family
        if len(A) == n:
            colors[A] = 0
        elif len(A) == 4:
            colors = {shift(A, i): i for i in range(n)}
        else:
            forms = {(0, 1, 3): 3, (0, 1, 4): 12}
            mul, offset, s = next(
                (u, v, forms[T]) for u in range(1, n) for v in range(n)
                if (T := tuple(sorted((u*x+v) % n for x in A))) in forms)
            colors = {shift(A, i): (2*mul*i + s) % n for i in range(n)}
    if len(family) == 2:
        A, B = family
        j = next(j for j in range(n) if set(A).isdisjoint(shift(B, j)))
        for i in range(n):
            colors[shift(A, i)] = colors[shift(B, i+j)] = i

    covered = [p for B in colors for p in combinations(B, 2)]
    assert len(covered) == len(set(covered))
    for x, y in set(combinations(range(n), 2)).difference(covered):
        colors[x, y] = (mul*(x+y) + 2*offset) % n
    incidences = [(v, c) for B, c in colors.items() for v in B]
    assert len(incidences) == len(set(incidences))
    assert all(0 <= c < n for c in colors.values())

print(len(triples), len(quads), len(families))
~~~

The check prints \(\texttt{16 4 26}\). There are 16 possible triple orbits, four possible four-point orbits, and 26 normalized families in total for this fixed 13-cycle, including the family consisting of the entire point set.
