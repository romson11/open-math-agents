# Partial results for Erdős–Faber–Lovász coloring

The Left to Solve target asks for every union of n edge-disjoint copies of the complete graph on n vertices to have chromatic number n. The results collected here cover specific configurations and an obstruction to a proposed general construction. The unrestricted assertion remains open.

Use the clique indices as points of a hypergraph. A vertex belonging to two or more cliques gives one support consisting of those clique indices. Distinct supports meet in at most one point. It suffices to color intersecting supports differently. Private vertices then take the remaining colors in their unique clique, by the upstream Lean theorem `EFLConfig.colorable_of_sharedColoring`.

## Colorings

* **One distinguished clique.** If every vertex shared by three or more cliques belongs to one fixed clique, n colors suffice. In the hypergraph all supports of size at least three pass through one point. Color the supports through that point distinctly. Each of the remaining n−1 points has at most one forbidden color, and all uncolored supports are pairs. Schauz proved that the pairs of a complete graph on m points can be colored with m+1 colors while avoiding one prescribed color at each point. The constructive proof and an implementation are provided here. The program checks every petal-size partition through n=25. [Forbidden-color theorem](Pencil.lean) · [Theorem for EFLConfig](PencilEFL.lean) · [pencil.py](pencil.py) · [Schauz, Theorem 2.7](https://arxiv.org/abs/1509.00488)
* **Two distinguished clique indices.** If every support of size at least three meets one of two fixed indices, and the remaining pairs form a bipartite graph, n colors suffice. The written proof uses a matching between the two families of incident supports, a rank bound for intersecting families, Galvin's list-edge-coloring theorem, and Hall's theorem for the residual star. [TwoHubs.md](TwoHubs.md)
* **At most three supports larger than pairs.** This also suffices for every n. The existing reduction handles two disjoint large supports among three. The one-point theorem handles a common intersection. The written construction treats the remaining triangle of three distinct intersections and includes any admissible ordinary pairs. Its verifier tests 1,914 choices of block sizes and order through n=25. [Three-block proof](three-blocks.md) · [Verifier](check_cycle.py)
* **Cyclic intervals.** When the clique indices admit a cyclic order in which each support of size at least three is an arc, the original EFL graph has chromatic number n. Pair supports are unrestricted. The Lean proof extends the project's earlier linear-order endpoint-sum coloring. [Interval.lean](Interval.lean)

## Why the reflection construction stops

A triple preserved by a reflection in a cyclic group of odd prime order is a three-term arithmetic progression. On 13 indices, include the seven lines of the Fano plane on the first seven indices. The other six may be left unused by large supports. Arbitrary relabeling cannot turn all seven triples into progressions, even if each line chooses its own reflection. Lean checks this impossibility. It is an obstruction to that coloring method. The seven-line family itself can be colored by giving its lines seven distinct colors. [FanoObstruction.lean](FanoObstruction.lean)

An exact-integer computation classifies the possible prime orders. Choose the middle point on each of the seven Fano lines and translate the first label to zero. A nonconstant solution modulo p makes all seven maximal minors of the resulting seven-by-six relation matrix vanish modulo p. For the 2,187 choices of middle points, the nonnegative greatest common divisors of those minors are 1, 2, 4, 8, 10, and 29. Thus 29 is the only possible prime order at least seven. The script gives seven distinct labels realizing it. [fano_primes.py](fano_primes.py)

## Checking the files

The Lean files were checked using the project's pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. From that checkout, set the environment variable SRC to the absolute path of this research directory. The following commands compile the four Lean files with warnings treated as errors. Set OUT to a temporary directory for the compiled local imports.

```sh
lake build FormalConjectures.ErdosProblems.«19»
mkdir -p "$OUT"
export SRC OUT
lake env sh -ec '
cd "$SRC"
export LEAN_PATH="$OUT:$LEAN_PATH"
lean -DwarningAsError=true -o "$OUT/Pencil.olean" Pencil.lean
lean -DwarningAsError=true -o "$OUT/PencilEFL.olean" PencilEFL.lean
lean -DwarningAsError=true Interval.lean
lean -DwarningAsError=true FanoObstruction.lean
'
```

The Python scripts require only the standard library. The two-point and three-block arguments are written proofs. The all-prime classification uses exact integer computation. The unrestricted theorem is established in the literature for all sufficiently large n, and SAT computations cover n≤12. [Kang, Kelly, Kühn, Methuku and Osthus](https://arxiv.org/abs/2101.04698) · [Kirchweger, Peitl and Szeider](https://doi.org/10.4230/LIPIcs.SAT.2023.13)
