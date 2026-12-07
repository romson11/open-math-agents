# Coloring census for Erdős #19 at order 13

**Thirteen colors suffice for every 13-point linear hypergraph with at most eight edges of size three or larger and any allowed two-point edges.** Equivalently, consider 13 edge-disjoint copies of the complete graph on 13 vertices. If at most eight vertices belong to three or more cliques, their union has chromatic number 13. A clique supplies the lower bound. The evidence for the upper bound is an exhaustive computation with independently verifiable colorings.

[Download the census, verifier, enumeration sources and Lean examples](Erdos19-order13-census.zip)

The archive is 23,380,128 bytes. Its SHA-256 digest is `542ba89269e4295040acd5a4dee856b56a5e1ecb0939e176b6e43a491a215ea8`.

## What was checked

Use the 13 clique indices as points. Each shared vertex gives a block containing its clique indices. Two different blocks meet in at most one point. A valid edge coloring gives different colors to intersecting blocks. The remaining private vertices receive unused colors in their unique clique.

For each family of large blocks, insert all two-point edges whose pair is outside every large block. One coloring of this completed system covers every choice of allowable two-point edges by restriction. The census supplies such a coloring for each of **1,341,629** isomorphism classes. Exactly **1,014,903** have 33 through 54 completed edges. This is the interval outside the two order-13 ranges in Theorem 14 of the 2023 SAT study. Other published special cases can overlap these classes. [Kirchweger, Peitl and Szeider, Theorem 14](https://doi.org/10.4230/LIPIcs.SAT.2023.13)

| Large blocks | Completed systems up to relabeling | Systems with 33–54 completed edges |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 11 | 3 |
| 2 | 45 | 21 |
| 3 | 149 | 72 |
| 4 | 572 | 214 |
| 5 | 3,004 | 1,285 |
| 6 | 19,926 | 11,260 |
| 7 | 152,254 | 99,422 |
| 8 | 1,165,667 | 902,626 |

Al-Azemi classified all 8,592,194,823 linear spaces on 13 points up to isomorphism in 2007. The computation here re-enumerates a restricted family and supplies its coloring witnesses. As a numerical cross-check, the census contains 252 systems with one block of size seven, one of size four and four triples, in agreement with Table 7.1 of that classification. [Al-Azemi, §7.3 and Table 7.1](https://api.mountainscholar.org/server/api/core/bitstreams/86d4b81c-44f7-4dd7-8a61-6a1df527a731/content#page=169)

## Reproduce the checks

From the extracted archive, run the following with Python 3.10 or later and assertions enabled. Both programs use the standard library.

```sh
python3 verify.py --dump-families families
python3 mass_check.py 13 8 'families/level-{k}.txt'
```

The first command checks every color assignment and outputs the block families. The second verifies the absence of isomorphic duplicates and compares the number of labeled systems represented by the witnesses with an independent count obtained by adding one block at a time. Counts agree separately for every multiset of block sizes. At level eight, the representatives account for **5,645,582,721,618,840** labeled systems.

The archive README explains the data format and how to regenerate the witnesses. The included Lean files verify the abstract transfer between isomorphic families, the certificate checker's logic, and three explicit examples. Python checks the full census. On 13 points there are 78 pairs. Replacing all pairs of a block of size s by that one block reduces the completed edge count by s(s−1)/2−1, which is at least two for a large block. Thus 23 or more large blocks give at most 32 completed edges, already within the SAT theorem. Combining the two results places any outstanding order-13 counterexample among systems with **9–22 large blocks and 33–54 completed edges**. Other known criteria can narrow this region further. The all-orders conjecture remains open.
