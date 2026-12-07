"""Cross-check a 12-edge leave census and its signed coefficients.

Uses NetworkX for graph6 decoding and isomorphism. Requires neither nauty nor
the primary verifier. Run with the path to leave22.json as its sole argument.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
import json
import sys

import networkx as nx


@cache
def degree_realizations(degrees):
    """Count labeled simple graphs with this fixed sequence of degrees."""
    if not degrees:
        return 1
    d, *others = degrees
    if d == 0:
        return 1
    buckets = list(Counter(others).items())

    def choose(i, need, leftover, weight):
        if i == len(buckets):
            if need:
                return 0
            return weight * degree_realizations(tuple(sorted(leftover, reverse=True)))
        deg, count = buckets[i]
        total = 0
        limit = min(need, count) if deg > 0 else 0
        for t in range(limit + 1):
            updated = leftover + [deg-1] * t + [deg] * (count - t)
            total += choose(i+1, need-t, updated, weight*comb(count,t))
        return total

    return choose(0, d, [], 1)


def census(rows):
    families = defaultdict(list)
    for row in rows:
        graph = nx.from_graph6_bytes(row['graph6'].encode('ascii'))
        n = len(graph)
        seq = tuple(sorted((d for _, d in graph.degree()), reverse=True))
        if (not 6 <= n <= 12 or graph.number_of_edges() != 12
                or any(d <= 0 or d % 2 for d in seq)):
            raise ValueError('Invalid leave', row['graph6'])
        if any(nx.is_isomorphic(graph, other) for other in families[seq]):
            raise ValueError('Repeated isomorphism type', row['graph6'])
        families[seq].append(graph)

    for n in range(6, 13):
        for ds in combinations_with_replacement(range(2,n,2), n):
            if sum(ds) != 24:
                continue
            seq = ds[::-1]
            degree_orders = factorial(n) // prod(factorial(x) for x in Counter(ds).values())
            target = degree_orders * degree_realizations(seq)
            mass = 0
            for graph in families[seq]:
                aut = sum(1 for _ in nx.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter())
                mass += factorial(n) // aut
            if mass != target:
                raise ValueError('Missing or spurious leave',seq,mass,target)
    return sum(map(len,families.values()))


def finite_difference(row):
    """Evaluate a mixed forward difference of the edge-coloring polynomial."""
    graph = nx.from_graph6_bytes(row['graph6'].encode('ascii'))
    edges = sorted(tuple(sorted(e)) for e in graph.edges)
    exps = row['powers']
    pairs = [(e,f) for e,f in combinations(range(len(edges)),2)
             if set(edges[e]).intersection(edges[f])]
    if sum(exps) != len(pairs):
        raise ValueError('Wrong total degree',row['graph6'])
    # The products (X_f-X_e) must be signed in lexicographic edge order.
    nbrs = [[] for _ in edges]
    for e,f in pairs:
        nbrs[e].append(f)
        nbrs[f].append(e)
    order = []
    pending = set(range(len(edges)))
    while pending:
        e = min(pending,key=lambda j:(exps[j]+1-sum(u in order for u in nbrs[j]),
                                     -len(nbrs[j]),j))
        order.append(e)
        pending.remove(e)
    signs = [[(-1)**(exps[e]-x)*comb(exps[e],x) for x in range(exps[e]+1)]
             for e in range(len(edges))]
    prev = [[j for j in nbrs[e] if j in order[:i]] for i,e in enumerate(order)]
    vals = [0]*len(edges)

    def visit(i):
        if i == len(order):
            return 1
        e = order[i]
        total = 0
        for v,sign in enumerate(signs[e]):
            for j in prev[i]:
                diff = (v-vals[j]) if j<e else (vals[j]-v)
                if not diff:
                    break
                sign *= diff
            else:
                vals[e] = v
                total += sign*visit(i+1)
        return total

    coefficient, remainder = divmod(visit(0),prod(map(factorial,exps)))
    if remainder or coefficient != row['coefficient'] or not coefficient:
        raise ValueError('Coefficient mismatch',row['graph6'],coefficient,remainder)
    return coefficient


if __name__ == '__main__':
    rows = json.load(open(sys.argv[1],encoding='utf8'))
    print('Distinct leaves and labeled degree-sequence masses:',census(rows),flush=True)
    poly = [r for r in rows if 'powers' in r]
    for row in poly:
        finite_difference(row)
    print('Signed coefficients independently recovered:',len(poly))
