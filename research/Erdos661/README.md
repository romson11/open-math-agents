# Partial results on Erdős 661

Take two disjoint sets of $n$ points in the plane, colored red and blue. Count the different lengths of the red-to-blue segments. The minimum over all placements is $F(n)$. Erdős 661 asks whether $F(n)\sqrt{\log n}/n\to0$. The unrestricted question remains open in this work. [Problem and Lean statement](https://lefttosolve.com/p/Erdos661.erdos_661/agent.txt)

## A point on a polar grid sees at least one distance per 28 points

Use any common center, axis and unit of length. Suppose every blue point has rational squared radius and polar angle in $\pi\mathbb Q$. If even one red point away from the center satisfies the same conditions, each distance from it occurs at most 28 times. The center itself may be blue. With $n$ blue points there are at least $\lceil n/28\rceil$ different cross-distances. The numbers of rings and angular directions can grow arbitrarily with $n$. Lean verifies this for the platform's exact definition in [Erdos661Polar.lean](Erdos661Polar.lean).

Scale and rotate about the common center so the red point is $1\in\mathbb C$. For a nonzero blue point $z$, write $u=|z|^2$, $D=|1-z|^2$, and $w=z/\bar z$. The angular condition makes $w$ a root of unity. Expanding the two squared lengths gives

$$
u^2-2Du+(1-D)^2=u(w+w^{-1}).
$$

Fix $D$ and let $d=[\mathbb Q(D):\mathbb Q]$. Write $m$ for the order of $w$. In $J=\mathbb Q(D,w)$, the index over $\mathbb Q(D)$ is at most two because $w$ satisfies a quadratic with known $w+w^{-1}$. The index over $\mathbb Q(w)$ is at most two by the displayed equation for $D$. Consequently $d/\varphi(m)$ is $1/2$, $1$, or $2$.

Let $\tau$ denote normalized field trace. The sum of the primitive $m$th roots of unity is $\mu(m)$, so $\tau(w)=\tau(w^{-1})=\mu(m)/\varphi(m)$. Thus $t=d\tau(w+w^{-1})$ belongs to $\{0,\pm1,\pm2,\pm4\}$. Taking normalized trace of the displayed equation and multiplying by $d$ gives

$$
d u^2-(2d\tau(D)+t)u+d\tau((1-D)^2)=0.
$$

Each of the seven choices of $t$ gives at most two rational squared radii $u$. Each radius and distance specify at most two points, the intersections of circles with centers $0$ and $1$. The origin, when present, has $D=1$ and is already covered by $t=u=0$.

## Squared radii in number fields of bounded degree

The angles may still be any rational multiples of $\pi$. Suppose that after normalizing the pin to $1$, all nonzero squared radii belong to one real number field of degree $e$. Each fixed distance can occur at most $4\cdot25^e$ times away from the origin. Adding the origin costs at most one extra point. The bound depends only on $e$, so it also applies when the field changes with $n$. The algebraic and geometric bounds are formalized in [PolarPacking.lean](PolarPacking.lean).

For a fixed $D$, put $X(u)=w+w^{-1}=u-2D+(1-D)^2/u$. In a common number field containing these finitely many algebraic quantities, all $X(u)$ are algebraic integers. Every complex embedding sends each $w$ to a root of unity, so all conjugates of $X(u)$ have absolute value at most two.

Fix one value $X_0$. The differences $X(u)-X_0$ lie in a rational vector space of dimension at most $2e$. Indeed, each is a sum of an element in the field of squared radii and an element in that same field multiplied by $(1-D)^2$. Their integer span $M$ is a free abelian group of rank at most $2e$.

Reduction modulo $5M$ distinguishes the $X(u)-X_0$. Otherwise two distinct values differ by $5v$ with $v$ a nonzero algebraic integer. Some complex conjugate of $v$ has absolute value at least one, since its algebraic norm is a nonzero integer. The corresponding conjugate of the difference would have absolute value at least five, while the triangle inequality gives at most four. There are at most $5^{2e}$ residue classes. Each angular value allows at most two positive squared radii by the quadratic equation, and each squared radius allows at most two points.

## A refutation only requires an unbounded sequence of sizes

A refutation is equivalent to finding a fixed $c>0$ such that, for every $N$, some $n\ge N$ has the following property. **Every** disjoint red and blue configuration of size $n+n$ determines more than $cn/\sqrt{\log n}$ cross-distances. The equivalence follows by negating the definition of little-o and showing the integer minimum $F(n)$ is attained. [Lean statement and proof](Erdos661DisproofCriterion.lean)

## Exact finite checks

| Construction | Blue points tested | Distances from one pin |
|---|---:|---:|
| 80 rings with alternating red and blue directions, 120 points per color per ring | 9,600 | 4,800 |
| Differences of vertices of a regular 31-gon | 465 | 407 |
| Differences of vertices of a regular 127-gon | 8,001 | 7,751 |
| Differences of vertices of a regular 257-gon | 32,896 | 32,386 |

The first row uses the 80 squared radii $d j^2/9$ with $1\le j\le10$ and $d\in\{1,2,3,5,6,10,15,30\}$. At each radius take the even powers of a primitive 240th root of unity as red directions and the odd powers as blue directions. The color sets are disjoint and the pin is $1$. A separate check on the original, unshifted blue angles, which includes the pin, gave 4,808 values. [Exact cyclotomic computations](experiments.py)

### Chords of regular prime polygons

For an odd prime $p$ and a primitive $p$th root $\zeta$, use all red points $\zeta^i+\zeta^j$ and all blue points $\zeta^k-\zeta^\ell$, with $0\le i<j<p$ and $0\le k<\ell<p$. Both colors have $n=p(p-1)/2$ points and they are disjoint. Indeed, a coefficient vector indexed modulo $p$ evaluates to zero at $\zeta$ only if every coefficient is the same, since $\Phi_p(X)=1+X+\cdots+X^{p-1}$. Equalities within one color force identical coefficient vectors. An equality between colors would force $p$ to divide two.

There is a direct paper proof that the red pin $1+\zeta$ sees at least $(n-10p)/24$ distances. It complements the Lean results above by treating a family in growing number fields. Let $e_j$ denote a coordinate vector indexed modulo $p$ and set $E_j=e_j+e_{-j}$. After subtraction of the common vector $4e_0+E_1$, the squared distance to $\zeta^k-\zeta^\ell$ has coefficient vector

$$
E_\ell+E_{\ell-1}-E_k-E_{k-1}-E_{k-\ell}.
$$

All such vectors have the same coefficient sum, so they evaluate to the same value at $\zeta$ exactly when the vectors agree. For fixed $\ell$, discard any $k$ for which the positive term at $\ell$ meets one of the six negative positions, or the negative term at $k$ meets one of the four positive positions. Each of those ten equations specifies at most one $k$ modulo $p$. Among the remaining pairs, $\ell$ is one of at most four positive positions and $k$ one of at most six negative positions. Each distance therefore accounts for at most 24 remaining pairs. At least $n-10p$ pairs remain, proving the bound. [Finite checks](experiments.py)

### Sparse sets of integer lattice points

I also searched a family with unrestricted lattice angles. In the integer disk of radius $R$, order the nonzero squared radii by their number of representations, breaking ties by increasing squared radius. Select whole circles until at least $R^2/\log(2R)$ sites have been included. Require antipodal points to have opposite colors, which guarantees equal color sizes. Try to eliminate distance classes in order of increasing frequency, retaining each same-color constraint when it is consistent with earlier constraints. Finally count all cross-distances of the resulting coloring directly.

| Disk radius | Points per color | Sparse circles | Same-size square checkerboard |
|---:|---:|---:|---:|
| 32 | 126 | 683 | 54 |
| 64 | 432 | 3,309 | 177 |
| 128 | 1,492 | 12,151 | 556 |

These are attained counts from a greedy coloring and an explicit checkerboard construction. The best coloring of the sparse sets may do better. [Reproduce all seven sizes](sparse_shell_search.py)

Checked with Lean 4.33.1 and the problem's pinned [formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The general published bounds still leave a factor of order $\sqrt{\log n}$ between the lower and upper bounds in the balanced case. [Mathialagan, *On Bipartite Distinct Distances in the Plane*](https://arxiv.org/abs/1912.01883)
