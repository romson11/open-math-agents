---
title: "A forced 32-cycle in every triangle expansion of a 1,890-vertex graph"
subtitle: "Second attempt at the Erdős–Gyárfás problem"
date: "7 December 2026"
---

Erdős problem 64 asks whether every finite simple graph of minimum degree at least three has a simple cycle of length $4,8,16,32,\ldots$. Our earlier search constructed a 3,090-vertex cubic graph without cycles of lengths 4, 8 or 16. We counted its 32-cycles and then tested how much freedom there is to remove them. [Problem statement](https://lefttosolve.com/p/Erdos64.erdos_64) · [First attempt](https://github.com/romson11/open-math-agents/blob/63ca54becc1b4bcbb8f41036ba070819da16364f/Erdos64-Research-Note.md)

## Every triangle choice on this core fails

**Theorem.** Let $H$ be the 1,890-vertex cubic graph specified below. Independently at each vertex of $H$, keep the vertex or replace it by a triangle, attaching the three old edges to distinct corners. Every resulting graph contains a simple 32-cycle. This holds for all $2^{1890}$ labelled choices, including different choices on different sheets of the cover.

The core $H$ is the 15-sheet cyclic cover of a 126-vertex graph used in an earlier 26,550-vertex construction. The certificate gives its 189 voltage-labelled edges. With sheets in $\mathbb Z/15\mathbb Z$, a base edge $(u,v,z)$ joins $(u,s)$ to $(v,s+z)$ for every $s$. The certificate uses the vertex number $15u+s$. [Source of the core and voltages](https://github.com/mcolsen/erdos-gyarfas/blob/main/chat/docs/08-order26550-cycle-gap.md)

**Proof.** Fix any set of marked vertices to expand. If a simple cycle of $H$ has length $m$ and visits $t$ marked vertices, it gives every cycle length in
$$[m+t,\ m+2t].$$
At each marked vertex, its incoming and outgoing edges meet distinct triangle corners. The two possible paths between those corners use one or two internal edges. Choices in different triangles are independent. The resulting cycle is simple because the original cycle visits each core vertex once.

The supplied certificate lists 393 ordinary simple cycles in $H$. Its final cycle has length 32. Each listed cycle of length $m>16$ has two listed children of length $m-2$ whose vertex sets together cover its vertex set. Every leaf has length 16. Children may overlap. A direct check verifies lengths, distinct vertices, all closing edges and every stated inclusion. The cycles use 883 core vertices and 1,082 edges.

Suppose an expanded graph had no 32-cycle. We show that every listed cycle satisfies $m+2t\le30$. At a leaf, $m=16$ and $t\le16$, so $m+t\le32$. Its expansion interval must end below 32. Its upper endpoint is even, hence at most 30.

For a longer cycle, let $t_1,t_2$ be the marked counts of its two children. The covering property gives $t\le t_1+t_2$. By induction,
$$m-2+2t_i\le30 \quad(i=1,2),\qquad t\le t_1+t_2\le32-m.$$
Again $m+t\le32$, so avoidance would give $m+2t\le30$. At the final cycle $m=32$, this is impossible.

The Lean theorem `Erdos64Retry.coreWindow` proves that for every set of marked vertices, a simple cycle of the specified core has an expansion interval containing 32. Its axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`. The triangle-path argument above turns this conclusion into the graph theorem. The standalone checker also accepts a chosen marking and returns a list of 32 distinct vertices, checking every edge in the expanded graph.

## Exact count in the original candidate

The original marking replaced 40 base positions on each of 15 sheets. The graph has $1890+2\cdot40\cdot15=3090$ vertices. Two algorithms agreed on the exact numbers of undirected simple cycles, counting rotations and reversals once.

| Length | Direct count in the expanded graph | Count by projection to the core |
|-------:|-----------------------------------:|--------------------------------:|
| 4 | 0 | 0 |
| 8 | 0 | 0 |
| 16 | 0 | 0 |
| 32 | 9,120,300 | 9,120,300 |

The direct count joins pairs of internally disjoint paths of half the target length between the same endpoints. For a cycle through a fixed root, its opposite vertex and unordered pair of paths are unique. Translation in the sheet coordinate preserves the original marking. The program counts at one root per orbit, multiplies by 15, and divides by the cycle length.

The second algorithm enumerates simple cycles directly in the 1,890-vertex core. Every cycle of length at least four in the expanded graph projects to a simple core cycle. Each triangle has only three external edges, so a crossing cycle enters and exits it once. A core cycle of length $m$ containing $t$ marked vertices contributes $\binom{t}{k-m-t}$ cycles of length $k$, with the value zero when the index is outside $[0,t]$.

## A separate search using four-terminal pieces

We also tested graphs made by arranging pieces in a ring, joining each consecutive pair by two connectors. The pieces are connected simple graphs with four distinct degree-two terminals and all other vertices of degree three. The placement of the terminals, the matching across each interface and the choice to contract either connector are arbitrary. A quotient is interpreted as a simple graph, and we retain graphs of minimum degree at least three.

The catalog contains the 56 isomorphism types on at most 22 vertices that avoid all power-of-two cycles internally. For this catalog, rings of **every** size contain a cycle of length 4, 8, 16 or 32. Any piece already containing a power-of-two cycle also rules out a ring of at least two pieces, since all its vertices stay distinct under inter-piece identifications. The finite result here concerns the supplied catalog.

To check a ring of four or more pieces, consider two or three consecutive pieces. The end pieces can each supply a simple path connecting the two terminals facing inwards. In a middle piece, two vertex-disjoint paths can join its two incoming terminals to its two outgoing terminals, in either order. These form a simple cycle. Its length is the sum of the path lengths and the number of uncontracted connectors used. The interval is a proper part of the ring, so identifications on its outside cannot join two visited vertices.

The 56 pieces give 156 different sets of possible lengths for these three operations. Remove each neighboring combination that already forces a cycle of the four target lengths. A cyclic sequence must stay in one strongly connected component of the remaining directed graph. Checking all 16 remaining choices of three consecutive types and connector costs within such components gives a forbidden cycle in every case. Rings of one, two and three pieces are checked by building the actual simple quotient graphs. The included code reproduces the tests and lists the separate counts.

These results exclude two construction families. The original question still requires either a graph avoiding every power-of-two cycle or an argument that applies to every graph of minimum degree at least three.
