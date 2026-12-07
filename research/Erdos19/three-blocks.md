# Three large blocks in a linear hypergraph

Let a linear hypergraph have $n$ vertices and at most three edges of size at least three. Its edges of size at least two admit an edge coloring with $n$ colors. The construction below handles the case of three large blocks meeting pairwise in three different points. This is a special case of Erdős #19. No claim of priority is made.

If two of the three blocks are disjoint, the project's existing theorem `three_large_with_disjoint_colorable` applies. The same reduction handles at most two large blocks. If the three blocks have a common point, use the pencil construction from Schauz's Theorem 2.7. It remains to treat three distinct intersections. We can add all legal pair edges, since a coloring for the larger family restricts to any subfamily.

Use labels in $\mathbb Z/n\mathbb Z$. Start by assigning each legal pair $xy$ the color $x+y$. Different pairs at $x$ get different colors. A large block closed under $x\mapsto h-x$ may take color $h$, since all the corresponding pairs within the block have been deleted.

Write the block sizes as $a,b,c$, assigning an even size to $c$ if one exists and otherwise choosing the largest size for $c$. Put $p=a-1$ and $d=a+b-2$. Take $A=[0,p]$ and $B=[p,d]$, with colors $p$ and $p+d$. The third block $C$ takes color $d$ and includes $0,d$. The three colors are distinct modulo $n$. Let $J=[d+1,n-1]$, $D=|J|$ and $t=c-2$. The reflection $x\mapsto d-x\bmod n$ reverses $J$.

* If $t$ is even or $D$ is odd, choose a reflection-invariant $t$-element subset of $J$ as the remaining points of $C$. This completes the coloring.
* If $t\ge3$ is odd and $D$ is even, let $v,q=v+1$ be the central pair in $J$. Take $v$ and $(t-1)/2$ reflected pairs for $C$, including $v-1,q+1$ and excluding $q$. The only offending pair is $vq$. Recolor it $2q$. No other pair at $q$ has this color, since it would need to be a loop. Its only possible competitor at $v$ would be the pair to $2q-v=q+1\in C$, which is absent. The vertex $q$ is outside all large blocks and $2q\ne d$.
* Otherwise all three blocks are triples and $n\ge7$. Use $A=\{0,1,2\}$, $B=\{2,4,6\}$ and $C=\{0,3,6\}$. These form the required triangle. They are arithmetic progressions with distinct endpoint sums $2,8,6$ modulo every $n\ge7$, so the pair coloring works directly.

The accompanying enumeration checks all 1,914 unordered triples of block sizes with all allowed numbers of remaining vertices through $n=25$. It checks colors at every vertex of the completed pair family. The construction above covers all $n$.

References. Schauz, *The tournament scheduling problem with absences*, Theorem 2.7, <https://arxiv.org/abs/1509.00488>. The disjoint-block result and the modular coloring criterion are in [the project's reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.lean).
