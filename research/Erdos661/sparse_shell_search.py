"""Search for balanced colorings on sparse integer circles with many lattice points."""
from collections import defaultdict
from math import ceil, isqrt, log, sqrt
import numpy as np


class ParityComponents:
    """Union-find with relative colors and reversible class-wide changes."""

    def __init__(self, n):
        self.parent = list(range(n))
        self.size = [1] * n
        self.flip = [0] * n
        self.history = []

    def find(self, x):
        parity = 0
        while self.parent[x] != x:
            parity ^= self.flip[x]
            x = self.parent[x]
        return x, parity

    def impose(self, x, y, opposite):
        root_x, parity_x = self.find(x)
        root_y, parity_y = self.find(y)
        relative = parity_x ^ parity_y ^ opposite
        if root_x == root_y:
            return relative == 0
        if self.size[root_x] < self.size[root_y]:
            root_x, root_y = root_y, root_x
        self.history.append((root_y, root_x))
        self.parent[root_y] = root_x
        self.flip[root_y] = relative
        self.size[root_x] += self.size[root_y]
        return True

    def rollback(self, checkpoint):
        while len(self.history) > checkpoint:
            child, parent = self.history.pop()
            self.size[parent] -= self.size[child]
            self.parent[child] = child
            self.flip[child] = 0


def rich_shells(radius):
    shells = defaultdict(list)
    for x in range(-radius, radius + 1):
        half_height = isqrt(radius**2 - x*x)
        for y in range(-half_height, half_height + 1):
            if x or y:
                shells[x*x + y*y].append((x, y))
    goal = ceil(radius**2 / log(2*radius))
    points = []
    for squared_radius in sorted(shells, key=lambda s: (-len(shells[s]), s)):
        points.extend(shells[squared_radius])
        if len(points) >= goal:
            break
    return points


def color(points):
    coords = np.asarray(points, dtype=np.int32)
    index = {point: i for i, point in enumerate(points)}
    dsu = ParityComponents(len(points))
    for i, (x, y) in enumerate(points):
        if not dsu.impose(i, index[-x, -y], 1):
            raise ValueError("Inconsistent antipodal pair")
    left, right = np.triu_indices(len(points), k=1)
    dx = coords[left, 0] - coords[right, 0]
    dy = coords[left, 1] - coords[right, 1]
    sq = dx*dx + dy*dy
    order = np.argsort(sq, kind='stable')
    keys, starts, counts = np.unique(sq[order], return_index=True, return_counts=True)
    for group in np.lexsort((keys, counts)):
        checkpoint = len(dsu.history)
        first = starts[group]
        for edge in order[first:first + counts[group]]:
            if not dsu.impose(int(left[edge]), int(right[edge]), 0):
                dsu.rollback(checkpoint)
                break
    sides = np.asarray([dsu.find(i)[1] for i in range(len(points))])
    red, blue = coords[sides == 0], coords[sides == 1]
    assert len(red) == len(blue)
    return red, blue


def palette(a, b):
    bound = int(max(max(a[:,0].max(), b[:,0].max()) - min(a[:,0].min(), b[:,0].min()),
                    max(a[:,1].max(), b[:,1].max()) - min(a[:,1].min(), b[:,1].min())))
    seen = np.zeros(2*bound*bound + 1, dtype=np.bool_)
    for x, y in a:
        seen[(x - b[:,0])**2 + (y - b[:,1])**2] = True
    assert not seen[0]
    return int(seen.sum())


def checkerboard(n):
    side = isqrt(2*n-1)+1
    groups = [[], []]
    for x in range(side):
        for y in range(side):
            groups[(x+y) % 2].append((x, y))
    return [np.asarray(points[:n], dtype=np.int32) for points in groups]


if __name__ == '__main__':
    print('radius,n,rich_shell_distances,checkerboard_distances,normalized_rich_shell_count', flush=True)
    for radius in [16, 24, 32, 48, 64, 96, 128]:
        red, blue = color(rich_shells(radius))
        n = len(red)
        count = palette(red, blue)
        base = palette(*checkerboard(n))
        print(f'{radius},{n},{count},{base},{count*sqrt(log(n))/n:.4f}', flush=True)
