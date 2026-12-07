"""Check 13-color extension certificates for 22-triple packings on 13 points.

A row records a nonisolated 12-edge leave, designated edges receiving a bonus
color, a monomial exponent vector, and its nonzero integer coefficient. Edges
are ordered lexicographically. Only standard Python is required to replay the
table. Pass --geng PATH to regenerate its graph census independently with nauty.
"""
import argparse
from itertools import permutations
from pathlib import Path
import subprocess
import json


def graph6(word):
    order = ord(word[0])-63
    bits = ''.join(format(ord(c)-63, '06b') for c in word[1:])
    return tuple(sorted((x,y) for y in range(order) for x in range(y)
                        if bits[y*(y-1)//2+x] == '1'))


def degrees(edges):
    return tuple(sum(v in edge for edge in edges)
                 for v in range(max(max(e) for e in edges)+1))


def incidence(edges):
    return tuple(tuple(i for i,e in enumerate(edges) if v in e)
                 for v in range(max(max(e) for e in edges)+1))


def sign(values):
    return (-1)**sum(b > a for i,a in enumerate(values) for b in values[:i])


def coefficient(edges, target):
    # Expand the Vandermonde factor at each vertex using its determinant.
    # If one endpoint is assigned power p, the other must supply target[e]-p.
    inc = incidence(edges)
    partial = [None]*len(edges)

    def visit(rest):
        if not rest:
            return 1
        v = min(rest, key=lambda u: sum(partial[e] is None for e in inc[u]))
        local = [None if partial[e] is None else target[e]-partial[e] for e in inc[v]]
        forced = {p for p in local if p is not None}
        free = [i for i,p in enumerate(local) if p is None]
        if len(forced)+len(free) != len(local) or any(not 0 <= p < len(local) for p in forced):
            return 0
        total = 0
        remainder = rest-{v}
        for powers in permutations(set(range(len(local)))-forced):
            for i,p in zip(free,powers):
                local[i] = p
                partial[inc[v][i]] = p
            total += sign(local)*visit(remainder)
            for i in free:
                partial[inc[v][i]] = None
        return total
    return visit(set(range(len(inc))))


def enumerate_leaves(exe):
    result = set()
    # Fewer than six vertices support fewer than 12 edges. Minimum degree two
    # permits at most twelve nonisolated vertices for a 12-edge graph.
    for v in range(6,13):
        output = subprocess.check_output([exe,'-q','-d2',str(v),'12:12'],text=True)
        for word in output.splitlines():
            d = degrees(graph6(word))
            if all(x % 2 == 0 for x in d):
                result.add(word)
    return result


def verify_row(row):
    word, mode = row['graph6'], row['mode']
    edges = graph6(word)
    ds = degrees(edges)
    assert len(edges) == 12 and min(ds) >= 2 and all(d % 2 == 0 for d in ds)
    if mode == 'cycles':
        assert max(ds) == 2
        return
    if mode == 'windmill':
        assert sorted(ds) == [2]*8+[8]
        return
    bonus = [tuple(e) for e in row['bonus']]
    if mode == 'one':
        assert len(bonus) == 1 and bonus[0] in edges
        assert sorted(ds[v] for v in bonus[0]) == [2,6]
    elif mode == 'bipartite':
        hubs = [i for i,d in enumerate(ds) if d == 6]
        leaves = [i for i,d in enumerate(ds) if d == 2]
        assert len(hubs) == 2 and len(leaves) == 6
        assert set(edges) == {tuple(sorted((h,v))) for h in hubs for v in leaves}
        chosen = {x for e in bonus for x in e if x in leaves}
        assert len(chosen) == 2
        assert set(bonus) == {tuple(sorted((h,v))) for h in hubs for v in chosen}
    else:
        assert mode == 'basic' and not bonus
    target = row['powers']
    assert len(target) == len(edges) and sum(target) == sum(d*(d-1)//2 for d in ds)
    assert all(0 <= p <= (ds[x]+ds[y])//2 + ((x,y) in bonus)
               for (x,y),p in zip(edges,target))
    actual = coefficient(edges,target)
    assert actual != 0 and actual == row['coefficient']


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--geng')
    parser.add_argument('--table',type=Path,default=Path(__file__).with_name('leave22.json'))
    args=parser.parse_args()
    rows=json.loads(args.table.read_text())
    words={r['graph6'] for r in rows}
    assert len(words)==len(rows)==111
    if args.geng:
        assert words == enumerate_leaves(args.geng)
    for row in rows:
        verify_row(row)
    from collections import Counter
    print(len(rows),dict(Counter(r['mode'] for r in rows)))


if __name__=='__main__':
    main()
