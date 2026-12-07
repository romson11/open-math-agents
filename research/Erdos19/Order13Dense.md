# Twenty-two triples on thirteen points

**Theorem.** Let $T$ consist of 22 triples on 13 points, with any two triples meeting in at most one point. Form a hypergraph whose edges are those triples and all pairs contained in no triple. The resulting hypergraph has a proper edge coloring with 13 colors.

Let $G$ be the graph of uncovered pairs, called the leave. Its 12 edges account for the pairs remaining after the triples cover 66 of the 78 pairs. At a point $v$ of leave degree $d_v$, the number of triples is $(12-d_v)/2$, so all leave degrees are even.

Together with the published SAT result, this covers all 13-point configurations having at least 22 large blocks. A completed configuration has 78 pairs before grouping them into its large blocks. Each triple reduces the total number of edges by two, and a block of size four or more reduces it by at least five. With 23 large blocks the completed edge count is therefore at most 32. With precisely 22 large blocks, just one block of size four or more already puts the count at most 31. Theorem 14 covers these counts; a configuration with fewer than 13 edges is colorable by giving each edge its own color. The remaining 22-triple profile has 34 completed edges and is the theorem proved here. Removing any of the ordinary pairs preserves a coloring. [Kirchweger, Peitl and Szeider, Theorem 14](https://doi.org/10.4230/LIPIcs.SAT.2023.13)

## Coloring the triples

Any pairwise intersecting family of these triples has at most seven members. A common point gives at most six. Otherwise, fix a triple $B$. For each point of $B$ choose a triple missing that point. At most three family members can contain the point, as their intersections with the chosen triple must be distinct. Counting the members that meet $B$ gives at most $1+3(3-1)=7$.

Consider the graph in which the vertices are the triples and adjacency means disjointness. A triple meets at most 15 other triples since each of its points lies on at most five others. Any collection of 20 triples therefore gives a disjointness graph of minimum degree at least four. It has a matching of size at least eight. Indeed, otherwise the Tutte–Berge formula gives a set $S$ whose deletion leaves at least $|S|+6$ odd components. One representative per component is an independent set, so $|S|\le1$. Each component has at least $5-|S|$ vertices by the minimum degree, contradicting $20-|S|\ge(|S|+6)(5-|S|)$. Assign one color to each matched pair and separate colors to the unmatched triples. This uses at most 12 colors.

In particular any two specified disjoint triples of $T$ can be assigned color 13, after coloring the other 20 with colors 1 through 12. Such a pair exists since each triple meets at most 15 others.

## Extending to the pairs

Fix a coloring of the triples. An uncovered pair $xy$ has a list of colors unused by triples through either endpoint. Its size is at least
$$
1+(d_x+d_y)/2.
$$
If disjoint triples through $x$ and $y$ received the same color, increase this lower bound by one. A proper list edge coloring of $G$ completes the required coloring.

To certify arbitrary lists of these sizes, attach a variable $X_e$ to each edge of $G$, take the edges in lexicographic endpoint order, and form

$$
P_G=\prod_v\prod_{\substack{e<f\\e,f\ni v}}(X_f-X_e).
$$

At an assignment of colors, $P_G$ is nonzero precisely when the edge coloring is proper. Alon’s Combinatorial Nullstellensatz over the rationals applies whenever a monomial of total degree $\deg P_G$ has a nonzero coefficient and exponents strictly smaller than the corresponding list sizes. [Alon, Combinatorial Nullstellensatz, Theorem 1.2](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/combinatorial-nullstellensatz/E32C7ED059D6B92C6C67E18CC716872A)

There are 111 simple even graphs with 12 edges, up to isomorphism and deletion of isolated vertices. The check enumerates all 12-edge simple graphs of minimum degree two on 6 through 12 vertices with nauty 2.9.3, then filters by degree parity. Five vertices can hold at most ten edges, and the handshake identity bounds the number of nonisolated vertices by 12.

| Leave cases | Number | Reason |
|---|---:|---|
| Maximum degree 2 | 9 | Each edge has at least three available colors and at most two adjacent edges. |
| Basic polynomial certificate | 93 | Each exponent is at most $(d_x+d_y)/2$. |
| One extra available color on one pair | 7 | The certified pair joins vertices of degrees 6 and 2. |
| Complete bipartite graph $K_{2,6}$ | 1 | Four certified pairs receive the extra color bound. |
| Maximum degree 8 | 1 | The leave consists of four triangles sharing a vertex. |

In each of the seven one-pair cases, let $xy$ be the designated edge with $d_x=6,d_y=2$. Fix any of the three triples through $x$. Of the five triples through $y$, at most three meet the chosen triple by linearity. Choose a disjoint one and apply the matching lemma to force the shared color.

In $K_{2,6}$, the two degree-six vertices lie on one triple $A$, since their pair is covered. The third point of $A$ is outside the six leaves. The 15 pairs among the leaves are also covered. At most three of these pairs belong to triples through the third point of $A$, since those pairs form a matching. No triple containing two leaves contains a hub, because all hub–leaf pairs are uncovered. Hence there is a triple $B$ disjoint from $A$ containing two leaves. Color $A$ and $B$ alike. The four pairs between the hubs and the chosen leaves obtain the larger list bound. Any two of the six leaves may be relabeled to the certificate's two designated leaves.

If $d_x=8$, its eight neighbors have even degree at least two. This exhausts the total degree 24. Each neighbor is joined to exactly one other neighbor, giving four triangles with common point $x$. Insert those four triangles to obtain an STS(13). Both isomorphism types of STS(13) have block chromatic index eight. Restrict such a coloring to the original triples. From each removed triangle color one of its two edges incident with $x$ by its former triple color. These four colors are distinct at $x$, and their edges avoid conflicts with the retained triples. Color the other four radial edges with distinct new colors from the five remaining. Finally color each of the four disjoint edges opposite $x$ with a new color avoiding its two incident radial edges. [Eight-colorings of both STS(13)s, Figures 17–20](https://iris.unipa.it/retrieve/674a8990-dc17-457f-b6b2-f2261c09ebde/Picture%20STS%2813%29_2023_01_05.pdf)

## Replay

The table `leave22.json` lists the graph6 representation for each leave. Polynomial rows also record each exponent, the designated pairs, and the claimed integer coefficient. The verifier expands the Vandermonde determinant at every vertex. Each term assigns a permutation of $0,\ldots,d_v-1$ to its incident edges, with the permutation sign. The verifier sums the signs of all assignments whose endpoint powers sum to the specified exponent on every edge.

```sh
python3 verify22.py --geng /path/to/nauty2_9_3/geng
```

The graph encodings from `geng` serve only to enumerate graph isomorphism classes. Every coefficient and every degree bound is checked by plain Python integer arithmetic. Omitting `--geng` rechecks the 111 supplied rows without regenerating the orbit list.


An independent check uses labeled degree-sequence counts and automorphisms to confirm that the rows include exactly one representative of each leave. It also recomputes the 101 nonzero coefficients by finite differences. With Python and NetworkX installed, run the following command in the same directory.

```sh
python3 review22.py leave22.json
```
