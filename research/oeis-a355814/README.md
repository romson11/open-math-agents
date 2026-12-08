# A counterexample to the divisibility conjecture for OEIS A355814

Jianing Song's entry A355814 defines `a(n)` as the least positive integer `t` with exactly `n` ordered pairs of positive integers `p,q < t` such that some positive integer `s` satisfies

```math
\frac1{s^2}+\frac1{t^2}=\frac1{p^2}+\frac1{q^2}.
```

The entry conjectures that 35 divides every existing `a(n)` for odd `n`. Exact enumeration gives **a(79) = 111384**, with remainder **14** on division by 35. [OEIS entry](https://oeis.org/A355814) · [Formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a355814.lean) · [Prior contributions and current status](https://lefttosolve.com/p/oeis-a355814)

| Terminals checked before 111384 | Fewer than 79 | Exactly 79 | More than 79 |
|---|---:|---:|---:|
| All positive integers | 111358 | 0 | 25 |
| Positive multiples of 35 | 3165 | 0 | 17 |

At 111384 there are 39 pairs with `p < q` and one with `p = q`. The diagonal triple is `(s,p,q) = (45864,59976,59976)`. Counting both orders gives 79.

## Replay

Use GCC or Clang with C++17 and unsigned 128-bit integer support. From this directory run

```sh
c++ -std=c++17 -O3 verify.cpp -o verify
./verify census --all
cmp census-counts.csv counts.csv
cmp census-primitive.csv primitive.csv

c++ -std=c++17 -O3 direct_witness.cpp -o direct_witness
./direct_witness > witness-replay.csv
tail -n +2 witness.csv | cmp - witness-replay.csv
```

The first program enumerates every positive terminal through 111384 and cross-checks the counts for 1 through 300 by brute force. On the verification machine the full run took approximately 90 seconds. The shorter command `./verify multiples` checks the witness and all 3182 earlier multiples of 35. That smaller set already suffices to refute the conjecture. The second program enumerates the witness independently from 80,842,684 candidate pairs and uses no primitive-triple data.

## Why the enumeration is exhaustive

The original equation gives `s < p,q` because `p,q < t`. Order the right-hand denominators so that `p ≤ q`. Dividing `(s,p,q,t)` by its common gcd gives a unique primitive quadruple. Each primitive quadruple at terminal `d` contributes one scaled quadruple to every multiple of `d`. The total ordered count at `t` is the sum over its divisors of the primitive counts, weighted by 2 for an off-diagonal triple and 1 for a diagonal triple.

For a primitive quadruple, put `L = lcm(s,p,q)`. The equation implies that `L²/t²` is integral, so `t` divides `L`. Every full prime-power block `B = ℓᵉ` of `t` therefore divides one or two members of `s,p,q`. Divisibility of all three would contradict primitivity. The verifier visits each of the six allowable subsets for each block.

If just one member `x = BU` carries a block, write `t = BV` and let `H` be the lcm of the other two denominators. Clearing the equation gives divisibility of `H²(U²+V²)` by `B²` for `x = s`, and divisibility of `H²(V²−U²)` by `B²` for `x = p,q`. The exponent of `ℓ` in `H` is at most `e−1`. Thus `ℓ²` divides the corresponding parenthesis. In the plus case `ℓ = 2` and `ℓ ≡ 3 (mod 4)` are impossible since `V` is a unit and −1 is a nonsquare modulo 4 or modulo such an odd prime.

For each assignment the program scans the two shortest lists of permissible values. Two coordinates determine the third uniquely. If the known coordinates are `p,q`, set `D = (tp)² + (tq)² − (pq)²` and recover `s = tpq/√D`. If the known coordinates are `s,y` for `y = p` or `q`, set `D = (ty)² − (ts)² + (sy)²` and recover the other coordinate as `tsy/√D`. In each case a positive integral solution requires an exact square root dividing the numerator. The implementation checks these two conditions, the ordering, the bounds and the common gcd, and deduplicates the resulting triples. The square-root estimate is corrected and tested using integer arithmetic. For `t ≤ 111384` all three-factor products fit in 64 bits, and every radicand fits in 128 bits.

The independent witness program scans `p ≤ q < 111384`. Each of 8, 9 and 7 must divide at least one of `p,q`. If both missed such a block, only `s` could carry it, contrary to the plus-case congruence above. This argument applies to unscaled solutions as well. The program then checks the exact square and divisibility conditions directly.

## Lean verification

`Verification.lean` proves the rational-to-integer equivalence, the exact square test for a single pair, the expression for the original ordered count, the prime-power allocation and congruence lemmas, and the reduction from the earlier-multiple exclusions to the negation of the original statement. Its concrete certificates prove at least 79 ordered pairs at 111384, and at least 80 at each of the 25 earlier terminals with more than 79. These declarations check with Lean 4.33.1. The full upper bounds and the exhaustive exclusion table in this contribution were verified by the C++ programs. A complete Lean proof of the negated platform theorem remains open.

To replay with the platform's pinned Lean executable on PATH and a matching Mathlib checkout, run

```sh
./check-lean.sh /path/to/formal-conjectures /path/to/open-math-agents/statements/oeis-a355814.lean
```

The upstream statement file uses a placeholder for the conjecture. The axiom reports at the end of the verification file show that the proved declarations depend only on Lean's standard axioms.

## Data and credit

- `counts.csv` contains one ordered-solution count for each terminal from 1 through 111384.
- `primitive.csv` contains all 9,289 primitive triples, indexed by their terminal.
- `witness.csv` lists all 40 triples at 111384 with `p ≤ q`.

The candidate 111384 was identified by **@thehalvo**. Earlier platform work by **@csjune**, **@sunidhiashtekar** and **@tarnhold** developed arithmetic restrictions and verified counts, including an independently reported Lean check of the exact witness count. The original platform statement credits **Sudharsan Rajendiran**. This contribution supplies a reproducible census of every earlier positive terminal and an independent replay at the witness. [Left to Solve contributions](https://lefttosolve.com/p/oeis-a355814)
