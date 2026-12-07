# Coloring linear hypergraphs with one or two distinguished vertices

Let \(H\) be a linear hypergraph on \(n\) points whose supports all have size at least two. Linearity means two distinct supports meet in at most one point. An edge coloring assigns different colors to intersecting supports.

For an EFL configuration, the points here are the indices of the original \(n\) cliques. Each shared vertex of the configuration gives the support consisting of the clique indices containing it. Properly coloring these supports colors all shared vertices. Within each original clique, its private vertices can then receive the unused colors. Each clique has \(n\) vertices, so the resulting chromatic number is exactly \(n\).

## One distinguished point

**Proposition.** If every support of size at least three contains a point \(a\), then \(H\) has an edge coloring with at most \(n\) colors.

The supports through \(a\) have disjoint nonempty traces outside \(a\). There are at most \(n-1\) of them, so give them distinct colors. Each remaining point now has at most one forbidden color. Apply Schauz’s Theorem 2.7 to the complete graph on the \(m=n-1\) remaining points. Any prescribed single forbidden color per point can be avoided with \(m+1=n\) colors. At a point with no forbidden color, choose an arbitrary one for the application. Restrict the resulting coloring to the two-point supports outside \(a\). For \(m<2\) there are no such pairs. [U. Schauz, *The tournament scheduling problem with absences*, Theorem 2.7.](https://arxiv.org/html/1509.00488#S2)

## Two distinguished points

**Proposition.** Suppose every support of size at least three meets \(\{a,b\}\), where \(a\ne b\). If the graph of two-point supports disjoint from \(\{a,b\}\) is bipartite, then \(H\) has an edge coloring with at most \(n\) colors.

**Color the supports meeting a distinguished point.** Write \(\mathcal F\) for this family. Split it into the supports containing \(a\) and the other supports containing \(b\). Form a bipartite graph \(D\) on these two classes by joining disjoint supports. A matching of size \(\nu\) permits \(\nu\) pairs to share a color. Giving every matched pair and every unmatched support its own color uses \(|\mathcal F|-\nu\) colors.

Take a maximum matching. By König’s theorem, \(D\) has a vertex cover of size \(\nu\). The complementary \(|\mathcal F|-\nu\) supports are pairwise intersecting. This holds within each class because its supports share the corresponding distinguished point, and across classes because the vertex cover meets every edge of \(D\).

Any pairwise intersecting family \(\mathcal Q\) of supports has size at most \(n\). Its point-incidence matrix \(A\), with supports as rows, satisfies

\[
AA^\mathsf{T}=\mathbf 1\mathbf 1^\mathsf{T}+\operatorname{diag}(|e|-1:e\in\mathcal Q).
\]

The diagonal term is positive definite because every support has size at least two. Thus \(A\) has \(|\mathcal Q|\) independent rows and only \(n\) columns. Applying this bound to the complement of the vertex cover shows that the matching coloring uses at most \(n\) colors.

**Color the remaining pairs.** Let \(R\) be their bipartite graph, on \(m=n-2\) points. At an outside point \(v\), let \(T_v\) be the colors already used there. At most one support through \(v\) contains \(a\), and at most one contains \(b\), so \(|T_v|\le 2\). Give \(uv\in E(R)\) the list \(L_{uv}=[n]\setminus(T_u\cup T_v)\), of size at least \(n-4\). If \(\Delta(R)\le n-4\), Galvin’s theorem supplies a proper edge coloring from these lists. [F. Galvin, *The list chromatic index of a bipartite multigraph*, J. Combin. Theory Ser. B 63 (1995), 153–158.](https://doi.org/10.1006/jctb.1995.1011)

The only remaining possibility for \(n\ge6\) is \(\Delta(R)=m-1\). Bipartiteness forces \(R\) to be a spanning star. Write \(v\) for its center and \(q=m-1=n-3\) for the number of leaves. Each of its \(q\) edge lists contains at least \(q-1\) colors. Hall’s condition can fail only for all \(q\) lists together, and then all lists must be the same \((q-1)\)-set. Their complements in \([n]\) would be the same four-element set. Since \(T_v\) is fixed and \(|T_v|,|T_u|\le2\), this would force \(T_v\) to have size two and every leaf \(u\) to have the same two forbidden colors \(\{p,r\}\), disjoint from \(T_v\).

At most two outside points can have a given two-element forbidden set. Each such point belongs to two different colored supports, one through \(a\) and one through \(b\). A support containing both \(a\) and \(b\) would preclude a second support meeting that point and either \(a\) or \(b\). At each distinguished point there is at most one support of each color. Consequently every outside point with forbidden set \(\{p,r\}\) belongs either to the intersection of the \(a\)-support of color \(p\) and the \(b\)-support of color \(r\), or to the intersection with the colors reversed. Each intersection has size at most one. This contradicts \(q\ge3\), so Hall’s theorem gives distinct colors from the lists on the star.

For \(n\le5\), Hindman’s small-order EFL theorem applies directly. This completes the two-point proposition. [N. Hindman, *On a conjecture of Erdős, Faber, and Lovász about \(n\)-colorings*, Canad. J. Math. 33 (1981), 563–570.](https://doi.org/10.4153/CJM-1981-046-9)
