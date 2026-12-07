---
title: "Power-of-two cycles under vertex replacement and edge contraction"
subtitle: "A partial result for Erdős problem 64"
date: "7 December 2026"
---

Erdős and Gyárfás asked whether every finite simple graph of minimum degree at least three contains a simple cycle of length $2^k$ for some $k\ge 2$. A single finite counterexample would settle the question. This note proves that a class of constructions based on three specific graphs always has such a cycle. It also records exact exclusions on six base graphs for a wider choice of replacements. The general problem remains open. [Problem statement](https://lefttosolve.com/p/Erdos64.erdos_64)

## 1. Construction and result

Start with a connected finite simple cubic graph $B$. Replace each vertex by a small connected graph with three attachment points, called terminals. Assign its three incident base edges bijectively to the three terminals. Each base edge joins the assigned terminals of its end pieces. Independently for each such edge, either keep it or identify its endpoints. An unexpanded vertex is also allowed in the wider construction. Edges incident to an unexpanded vertex must be kept. Write $K$ for the set of connectors chosen for identification.

**Theorem.** If every vertex uses one of the two seven-vertex pieces or the fifteen-vertex piece specified below, every resulting graph contains a simple cycle of length $4,8,16,\ldots$. The base can have any order and may have bridges. Terminals can be assigned in any order and $K$ can be arbitrary.

The three pieces are specified in the standard graph6 format, with vertices numbered from zero. In the two asymmetric pieces, the distinguished terminal is the first listed. Two additional choices, a triangle and a bare vertex, enter the density bound below.

| Piece | graph6 | Terminals |
|:-----|:-------|:----------|
| Triangle | `Bw` | 0, 1, 2 |
| Symmetric seven | `FCptO` | 1, 2, 3 |
| Asymmetric seven | `FCZTO` | 1, 2, 3 |
| Fifteen | `N?AA@AODAOP_KGGoGH?` | 4, 6, 9 |

Each terminal has degree two inside its piece and every other vertex has degree three. A kept connector supplies the third edge at each end. An identified pair becomes a vertex of degree four. The contracted edges form a matching on the terminal vertices. Two different pieces share at most one vertex because $B$ is simple. These facts also show that the resulting graph is simple.

## 2. Exact lengths above one base cycle

Fix a simple cycle $C$ in $B$. At a vertex on $C$, a passage uses the terminals belonging to its two incident cycle edges. Write $m,M$ for the minimum and maximum lengths of a simple path between them, counted in internal edges. Let $d$ be the decrease in the maximum when the path must avoid the third terminal. Both sets of path lengths are full integer intervals, respectively $[m,M]$ and $[m,M-d]$. For an asymmetric piece, the two entries in the minimum column refer in order to passages that use its distinguished terminal and passages that avoid it. The table follows by listing simple paths in the four small graphs. The accompanying code repeats that enumeration.

| Piece | $m$ | $M$ | $d$ |
|:------|:-----|:-----|:-----|
| Bare vertex | 0 | 0 | 0 |
| Triangle | 1 | 2 | 1 |
| Symmetric seven | 2 | 6 | 2 |
| Asymmetric seven | 2 or 3 | 6 | 1 |
| Fifteen | 3 or 5 | 14 | 1 |

Let $s_C$ count the identified edges on $C$. For an identified chord $e=uv$ of $C$, let $d_e=\min(d_u,d_v)$ for the passages at its ends. The lengths of simple cycles above $C$ form the entire interval

$$
L_C=|C|-s_C+\sum_{v\in C}m_v,\qquad
U_C=|C|-s_C+\sum_{v\in C}M_v-
       \sum_{e\in K\text{ a chord of } C} d_e.
$$

To see this, start with independent paths in the visited pieces. When a chord's endpoints are identified, the two paths at its ends cannot both visit the shared third terminal. One must avoid it. The two allowed sums have the same minimum and fill an interval up to $M_u+M_v-\min(d_u,d_v)$. The chords of a cycle in a cubic graph form a matching, so these choices on different chord pairs are independent. Adding integer intervals gives every length between the displayed endpoints. The resulting cycle is simple because its component paths are simple and all potential collisions have been accounted for.

Conversely, a simple cycle that visits more than one piece crosses each kept connector or shared terminal at most once. At each visited piece it crosses an even number of its three connections, hence exactly two. Its crossing edges project to a connected simple cycle of $B$. Cycles contained in one piece remain internal. This also justifies searching the base cycles to test for a full counterexample.

## 3. Proof by averaging over cycle covers

For any integer interval $[L,U]$ with $3\le L\le U$ which avoids every power of two from four onward,

$$2L-U\ge 3.$$

Indeed, if $2^j$ is the largest power at most $L-1$, then $L\le 2^{j+1}\le 2L-2$. Avoidance forces $U<2^{j+1}$. Every interval above has $L_C\ge |C|\ge3$, since a contracted cycle edge requires expanded endpoints, and traversing an expanded piece costs at least one internal edge.

For one passage define $w=1+2m-M$. Let $S_v$ be the sum of $w$ over all three passages at $v$. In table order the five values of $S_v$ are $3,3,-3,-1,-17$. The interval formula gives the exact identity

$$
2L_C-U_C=\sum_{v\in C} w_v-s_C+
                 \sum_{e\in K\text{ a chord of } C}d_e.
$$

First suppose $B$ has no bridge. By Edmonds's perfect-matching polytope theorem it has a distribution on perfect matchings with each edge marginal $1/3$. The uniform fractional vector satisfies the degree equations and every odd-cut constraint, since an odd cut in a bridgeless cubic graph has at least three edges. The complement $F$ of a sampled matching is a spanning union of cycles; each of the three passages at each vertex occurs with probability $1/3$. [Edmonds, 1965](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

Sum the identity over the cycles of $F$. Each identified edge contributes $-1$ when it belongs to $F$, an event of probability $2/3$. It can contribute $+d_e$ only when it lies outside $F$ and its endpoints belong to the same cycle, an event of probability at most $1/3$. Here $d_e$ is fixed by the connector: if it is a chord, the passage at either end uses exactly the other two ports. Thus its expected correction is at most $(d_e-2)/3$. This is nonpositive for every allowed piece and at most $-1/3$ unless both endpoints are symmetric sevens.

If every resulting cycle avoided the powers, the sum over each $F$ would be at least three. Multiplying the expected inequality by three yields a necessary condition. With $n_1,n_3,n_s,n_a,n_{15}$ the counts of bare vertices, triangles, symmetric sevens, asymmetric sevens and fifteens, and $t$ the number of identified connectors with at least one endpoint other than a symmetric seven, it is

$$3(n_1+n_3)-3n_s-n_a-17n_{15}-t\ \ge\ 9.$$

For the three pieces in the theorem, $n_1=n_3=0$, so this is impossible.

If $B$ has bridges, delete them and take a leaf component $D$ of the bridge-component tree. It has exactly one degree-two vertex $v$ and all other vertices have degree three inside $D$. It cannot be a singleton, since a singleton cubic component has three incident bridges. Suppress $v$, replacing its two incident edges by one edge. The resulting cubic multigraph is bridgeless and loopless; parallel edges are allowed. The same fractional matching argument applies. Lift each complementary union of cycles to $D$ by reversing the suppression whenever its new edge is used. A two-edge cycle of the multigraph lifts to an ordinary simple cycle because $D$ was simple.

Each edge of $D$ occurs with probability $2/3$, including both edges incident to $v$. The positive chord correction still has probability at most $1/3$. Each vertex other than $v$ contributes $S_u/3$ in expectation. The unique passage at $v$ occurs with probability $2/3$ and has $w_v\le1$ for the three pieces in the theorem. An identified bridge has no effect on a cycle lying in $D$. Therefore three times the expected sum is bounded above by

$$\sum_{u\in D\setminus\{v\}}S_u+2w_v\ \le\ -(|D|-1)+2\ <\ 9.$$

Every sampled collection contains at least one cycle, so avoidance would force the same quantity to be at least nine. This completes the proof.

The uncontracted asymmetric-seven/fifteen theorem and its bridge argument appear in the earlier computational archive. The additional term above accounts for collisions at identified terminals and permits arbitrary identifications and the symmetric seven. [Original averaging argument](https://github.com/mcolsen/erdos-gyarfas/blob/main/chat/docs/09-turn-charge-inequality.md) · [Original bridge argument](https://github.com/mcolsen/erdos-gyarfas/blob/main/chat/docs/26-bridge-extension.md)

## 4. Direct searches for a counterexample

On each of six published base graphs the search allowed all five pieces, every assignment of their ports, and every eligible set of identifications. There are nine distinguishable piece and orientation choices per labelled base vertex before choosing any contractions. Each listed collection of base cycles alone forces at least one power-of-two cycle in every resulting graph.

| Base graph | Vertices | Cycles used | Verified proof steps |
|:------------------------------------|--------:|------------:|--------------------:|
| 24-vertex census, entry 1 | 24 | 32 | 11,802 |
| Census, entry 2 | 24 | 38 | 84,037 |
| Census, entry 3 | 24 | 26 | 34,136 |
| Census, entry 4 | 24 | 38 | 16,616 |
| Published 56-vertex example | 56 | 50 | 21,325 |
| Published 58-vertex example | 58 | 38 | 15,928 |

The starting graphs and their original short-cycle counts come from the published search. Our certificates concern replacements of those particular graphs. The code also compared the predicted spectrum with direct enumeration of all simple cycles on 113 triangle configurations of $K_4$ and 48 additional mixed configurations. All 161 comparisons agreed. [Base graphs and census](https://fabianarevalo.com/erdos-gyarfas)

The 30-vertex core underlying a published 370-vertex construction and the 1,890-vertex cover underlying a 26,550-vertex construction motivated larger tests. These allow bare vertices and triangles, so the three-piece theorem leaves choices open. In the 1,890-vertex experiment the choices repeat over the fifteen sheets. One candidate had 3,000 vertices and minimum degree three. Checking edges in the constructed graph produced a simple 16-cycle, ruling out that candidate. The search did not exhaust these larger families. [370-vertex construction](https://github.com/mcolsen/erdos-gyarfas/blob/main/chat/docs/06-order370-cycle-gap.md) · [26,550-vertex construction](https://github.com/mcolsen/erdos-gyarfas/blob/main/chat/docs/08-order26550-cycle-gap.md)

A second candidate replaced 40 of the 126 base positions by triangles on every sheet. Its order is $1890+2\cdot40\cdot15=3090$. The 126-vertex base has girth 12. Any cyclically nonbacktracking closed walk of length at most 16 in this base is simple, since a repeated vertex would split it into two closed portions, each containing a cycle of length at least 12. Among its cycles of length at most 16, exactly 94 of length 14 and 303 of length 16 have total voltage zero and lift to cycles of the same length. For each of the 397, the expansion avoids 4, 8 and 16. Longer core cycles only increase in length. An 18-cycle, however, lifts to a simple **32-cycle** in the candidate. The archive gives all 32 vertices, checks the closing edge and verifies that no vertex is repeated.

The archive includes the graph data, SAT model, independent certificate checker, explicit 16-cycle witnesses, and a Lean 4.33.1 file verifying the interval-gap arithmetic, the edge-expectation inequality and a two-square arithmetic lemma. The graph decomposition and the application of Edmonds's theorem are the mathematical arguments in this note. A proof for arbitrary graphs of minimum degree three, or an actual counterexample, is still needed for the prize.
