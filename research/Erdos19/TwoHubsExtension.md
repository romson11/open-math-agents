# Two distinguished points and an odd-cycle transversal

Let \(H\) be a linear hypergraph on \(n\) points with every support of size at least two. Fix two distinct points \(a,b\) that meet every support of size at least three. The supports disjoint from \(\{a,b\}\) form an ordinary simple graph \(R\) on the other \(n-2\) points. A proper edge coloring gives different colors to intersecting supports.

**Theorem.** Suppose deleting \(k\) points from \(R\) makes it bipartite. If \(n\ge 6k+7\), then \(H\) admits a proper edge coloring with \(n\) colors. In particular, if deleting at most one point from \(R\) makes it bipartite, then the conclusion holds for every \(n\).

## Coloring the supports through the two distinguished points

Let \(\mathcal F\) consist of all supports containing \(a\) or \(b\). Partition this family into the supports through \(a\) and the remaining supports through \(b\). Form the bipartite graph \(D\) in which two supports in opposite classes are adjacent precisely when they are disjoint. Let \(\nu\) be the maximum matching size of \(D\). Giving each matched pair its own color and assigning a new color to each unmatched support uses \(|\mathcal F|-\nu\) colors. By König’s theorem, \(D\) has a vertex cover of size \(\nu\). The complementary \(|\mathcal F|-\nu\) supports are pairwise intersecting.

For any pairwise intersecting family of \(q\) supports, let \(A\) be its point-incidence matrix with one row per support. Then \(AA^\mathsf{T}\) is the all-ones matrix plus the diagonal matrix with entries \(|e|-1>0\). Thus \(AA^\mathsf{T}\) is positive definite and \(q\le n\). This proves that \(\mathcal F\) can be colored from \([n]=\{1,\ldots,n\}\). Fix such a coloring.

Each outside point sees at most two colors from \(\mathcal F\). Moreover, at most two outside points see any given two distinct colors \(c,d\) from \(\mathcal F\). Indeed their incident supports in those colors must meet different distinguished points, by linearity. Each ordered assignment of \(c,d\) to \(a,b\) specifies at most one support of each color. The two distinct supports then meet in at most one point.

## Extending the coloring at one point

Choose \(s\) distinct outside points and suppose all edges of \(R\) incident with any of them have been properly colored together with \(\mathcal F\). Assume the other edges of \(R\) are still uncolored. For each remaining point \(x\), write \(T_x\) for the set of colors already seen there. The initial supports give at most two colors, and each of the \(s\) chosen points can contribute at most one, so \(|T_x|\le s+2\).

**Star extension lemma.** If \(n\ge 3s+7\), one may choose any remaining point \(v\) and properly color every still uncolored edge incident with \(v\).

For a nonempty set \(U\) of the remaining neighbors of \(v\), put

\[
C=\left(\bigcap_{u\in U}T_u\right)\setminus T_v,\qquad p=|C|.
\]

The available list at \(vu\) is \([n]\setminus(T_v\cup T_u)\). The union of the lists for \(u\in U\) has exactly \(n-|T_v|-p\) colors. When \(p\le1\), this is at least \(n-s-3\), the total number of possible remaining neighbors of \(v\).

Suppose \(p\ge2\). Fix two colors in \(C\). At most two points in \(U\) receive both colors from \(\mathcal F\). Every other point in \(U\) must receive at least one of the two from a previously colored ordinary edge. Each of the \(s\) chosen points has at most one incident edge of each color, and each such edge reaches at most one point of \(U\). Therefore

\[
|U|\le 2+2s.
\]

When \(p\ge3\), every point in \(U\) also needs at least \(p-2\) colors of \(C\) from previously colored ordinary edges. Counting those incidences at the \(s\) chosen points gives

\[
|U|(p-2)\le sp.
\]

For \(p=2\) or \(p=3\), the first bound yields \(|U|+p\le 2s+5\). For \(4\le p\le s+2\), the second gives \(|U|+p\le sp/(p-2)+p\le 2s+4\). The last inequality follows from \((p-4)(p-s-2)\le0\). In every case with \(p\ge2\), the hypothesis gives

\[
|U|+p\le 2s+5\le n-(s+2)\le n-|T_v|.
\]

Thus all the lists satisfy Hall’s condition. Distinct representatives color the uncolored edges at \(v\) and extend the proper coloring.

As a consequence, if \(R\) has a vertex cover of size \(j\ge1\), processing its points in succession colors every support whenever \(n\ge3j+4\). The last step has \(s=j-1\). If \(R\) has no edges, the initial coloring suffices.

## Finishing after deleting an odd-cycle transversal

First use the star extension lemma to process the \(k\) chosen points whose deletion makes \(R\) bipartite. There remain \(n-k-2\) points, each with at most \(k+2\) forbidden colors. Every residual edge therefore has a list of at least \(n-2k-4\) colors. If the maximum remaining degree is at most \(n-2k-4\), Galvin’s list-edge-coloring theorem for bipartite graphs provides the required completion. [F. Galvin, *The list chromatic index of a bipartite multigraph*, JCTB 63 (1995), 153–158.](https://doi.org/10.1006/jctb.1995.1011)

Otherwise a vertex has degree at least \(n-2k-3\). In a bipartition its opposite class contains at least that many points. Its own class therefore contains at most \((n-k-2)-(n-2k-3)=k+1\) points and covers all remaining edges. Extend at those points in turn. In total at most \(2k+1\) ordinary stars are used. The hypothesis \(n\ge6k+7=3(2k+1)+4\) suffices for every application of the lemma. This finishes the proof of the bound.

For the assertion about one deletion, the bound gives \(n\ge13\). The published verification of EFL through \(n=12\) covers the other orders. [M. Kirchweger, T. Peitl, and S. Szeider, *A SAT Solver’s Opinion on the Erdős-Faber-Lovász Conjecture*, SAT 2023, article 13, Fig. 3.](https://doi.org/10.4230/LIPIcs.SAT.2023.13)
