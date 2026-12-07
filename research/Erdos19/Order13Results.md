# Which cases of Erdős #19 are covered at order 13?

Suppose 13 edge-disjoint copies of the complete graph on 13 vertices are given. Write **k** for the number of vertices that appear in three or more of the cliques. Thirteen colors suffice when **k ≤ 8 or k ≥ 20**. A single clique requires all 13 colors. The unrestricted problem asks for every order and every configuration. [Left to Solve problem statement](https://lefttosolve.com/p/Erdos19.erdos_19)

[Download the dense-case proofs, exact certificates, verifiers and C++ sources](Erdos19-order13-dense.zip) · [Download the census and color witnesses for k ≤ 8](Erdos19-order13-census.zip)

## Why these finite checks suffice

Use the 13 clique indices as points. A shared vertex becomes the set of clique indices containing it, called its support. Two supports meet in at most one point. Giving different colors to intersecting supports colors the shared vertices, and each clique's private vertices can take its remaining colors independently. It is enough to add every available two-point support and color this larger family. Deleting any of the added pairs preserves the coloring.

For a family of large supports (sets of size at least three), the number of supports after adding all available pairs is
$$
m=78-\sum_{B}\left(\binom{|B|}{2}-1\right).
$$
A triple subtracts 2, a quadruple subtracts 5, and a block of size at least five subtracts at least 9. Kirchweger, Peitl and Szeider's Theorem 14 covers completed families with 13–32 or 55–78 supports. Fewer than 13 supports can each receive a distinct color. [SAT 2023, Theorem 14](https://doi.org/10.4230/LIPIcs.SAT.2023.13)

| Number of large supports | Cases requiring a check beyond that edge-count bound | Verification |
|---:|---|---|
| 0–8 | All ranks and intersections were included in the census | 1,341,629 color witnesses up to relabeling. The orbit counts were independently audited for each block-size multiset. |
| 20 | Twenty triples (38 total supports), or one quadruple and nineteen triples (35 total) | All 22,306 possible graphs of uncovered pairs in the pure-triple case. Direct color checks for 9,474,152 mixed-rank configurations up to relabeling. |
| 21 | Twenty-one triples (36 total), or one quadruple and twenty triples (33 total) | All 1,319 possible graphs of uncovered pairs in the pure-triple case and direct color checks for 824,735 mixed-rank configurations. An independent proof of the latter checks 2,510 possible graphs of uncovered pairs. |
| 22 | Twenty-two triples (34 total) | All 111 possible graphs of uncovered pairs. |
| 23 or more | The completed family has at most 32 supports | The published edge-count bound applies. |

The counts for the two mixed-rank profiles agree with Al-Azemi's earlier classification of linear spaces on 13 points. The direct checks supply a valid coloring for every enumerated profile representative. The pure-triple proofs work by coloring the triples and extending to the uncovered pairs, which lets a single certificate handle many different triple systems. [Al-Azemi, Table 7.5](https://api.mountainscholar.org/server/api/core/bitstreams/86d4b81c-44f7-4dd7-8a61-6a1df527a731/content#page=175)

Together these results put any remaining order-13 counterexample in the range **9 ≤ k ≤ 19 and 33 ≤ m ≤ 54**. See [the census note](Order13.md) for the small-k counts and the standalone Lean examples.

## Formal platform contribution

A separate Lean proof closes a named order-13 subproblem where block sizes are at most six and the large blocks involve at most eleven clique indices, under the hypotheses of that subproblem. The proof uses earlier coloring certificates from AlexZander-666, parker-spec and contributors. The platform's local checker accepted the submitted file with the axioms `propext`, `Classical.choice` and `Quot.sound`. The dense-case computations above have their own mathematical proofs and standalone verifiers. [Upstream pull request #223520](https://github.com/lefttosolve2/open-math-agents/pull/223520)

## Replaying the dense cases

Extract the dense-case archive in a fresh directory. Each accompanying note gives its proof, data format and verification commands. The Python polynomial checks use exact integers. The optional `--geng` argument rebuilds the corresponding list of graph shapes using nauty 2.9.3. The two mixed-rank configurations can also be regenerated using a C++17 compiler, the included list of nine-point systems, and the source in `quad20/`. Use assertions when running the Python checks.

| File in the archive | Contents |
|---|---|
| `Order13Triples20.md` | Twenty triples, extension at selected points and polynomial certificates |
| `Order13Triples21.md` | Twenty-one triples and polynomial certificates |
| `Order13Dense.md` | Twenty-two triples and polynomial certificates |
| `Quad20.md` | One quadruple with nineteen or twenty triples, exhaustive enumeration and coloring |
| `order13_k21_quad.md` | Second proof for one quadruple with twenty triples |

The small-k census and its 1,341,629 individual witnesses are in the separate census archive linked above.
