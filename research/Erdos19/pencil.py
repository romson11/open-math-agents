"""A constructive Erdős–Faber–Lovász coloring for all pencil sizes.

Each petal together with the hub is an edge. The other edges are pairs of
vertices from different petals. A subfamily inherits the returned coloring.

The construction adapts Uwe Schauz, "The tournament scheduling problem with
absences", Theorem 2.7, https://arxiv.org/abs/1509.00488.
"""

from itertools import combinations


def color_pencil(hub: int, petals) -> dict[frozenset[int], int]:
    """Return the color of every edge, using colors 0,...,n-1."""
    groups = sorted(tuple(sorted(petal)) for petal in petals)
    leaves = [v for group in groups for v in group]
    if any(not group for group in groups):
        raise ValueError("Each petal must have at least one vertex.")
    if hub in leaves or len(set(leaves)) != len(leaves):
        raise ValueError("The petals must be disjoint and exclude the hub.")

    m = len(leaves)
    s = len(groups)
    positions = {v: i for i, v in enumerate(leaves)}
    colors = {frozenset((hub, *group)): i for i, group in enumerate(groups)}

    # Each residue t modulo m indexes the matching of pairs whose positions
    # add to t. At any boundary k, the matching t=k-1 has no crossing edge.
    # Its prefix edges may use the next petal color, and its suffix edges
    # may use the preceding petal color without hitting a forbidden endpoint.
    split = {}
    k = 0
    for i, group in enumerate(groups[:-1]):
        k += len(group)
        split[k - 1] = (k, i)

    # Give each remaining matching one exclusive color outside the petal colors.
    others = (t for t in range(m) if t not in split)
    fixed = {t: color for color, t in enumerate(others, start=s)}
    for left, right in combinations(groups, 2):
        for x in left:
            for y in right:
                ix, iy = positions[x], positions[y]
                t = (ix + iy) % m
                if t in split:
                    k, i = split[t]
                    color = i + 1 if ix < k else i
                else:
                    color = fixed[t]
                colors[frozenset((x, y))] = color
    return colors


def partitions(total, least=1):
    if total == 0:
        yield ()
    for part in range(least, total + 1):
        for tail in partitions(total - part, part):
            yield (part, *tail)


def check_through(limit=25):
    """Check every petal-size partition and all its incident edge colors."""
    tested = 0
    for n in range(1, limit + 1):
        for sizes in partitions(n - 1):
            hub = -1
            groups = []
            leaves = iter(reversed([17 * i + 3 for i in range(n - 1)]))
            for size in sizes:
                groups.append(tuple(next(leaves) for _ in range(size)))
            colors = color_pencil(hub, reversed(groups))
            expected = {frozenset((hub, *group)) for group in groups}
            for first, second in combinations(groups, 2):
                expected.update(frozenset((x, y)) for x in first for y in second)
            assert set(colors) == expected
            used = {}
            for edge, color in colors.items():
                assert 0 <= color < n
                for vertex in edge:
                    seen = used.setdefault(vertex, set())
                    assert color not in seen, (n, sizes, vertex, color)
                    seen.add(color)
            tested += 1
    return tested


if __name__ == "__main__":
    print(f"n=1..25: checked all {check_through()} petal-size partitions.")
