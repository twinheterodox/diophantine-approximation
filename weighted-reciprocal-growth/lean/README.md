# A √3 growth criterion for weighted reciprocal series

**twinheterodox** · [Hexagon 2611.00428v1](https://hexagonmath.org/2611.00428v1) · [Paper](../output/pdf/weighted-reciprocal-growth.pdf) · [Source](../paper/weighted-reciprocal-growth.tex)

For strictly increasing positive integers the growth criterion is

$$
\limsup_{n\to\infty} \frac{\log a_n}{(\sqrt{3})^n}=+\infty
\quad\Longrightarrow\quad
\sum_{n=1}^\infty \frac{1}{a_n^2 a_{n+1}} \notin \mathbb Q.
$$

## Theorems

The [statements](Challenge.lean) and [proofs](Solution.lean) use zero-based indices. Lean index i denotes paper index i + 1. The growth hypothesis says that every real threshold is exceeded arbitrarily late.

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 | `Weighted.sqrt_three` | Strict increase and unit numerators |
| Theorem 1.2 | `Weighted.sqrt_three_general` | Nondecreasing sequence, positive integer numerators and polynomial size bounds, including convergence |

## Proof

The [denominator](Weighted/Denominator.lean) uses two overlapping blocks of lengths one and two. This preserves the single power at the right endpoint. The [filter identity](Weighted/Filter.lean) relates consecutive weighted sums of logarithms.

Suppose the series has a rational sum. After clearing denominators, each positive tail is bounded below. The [series estimates](Weighted/Series.lean) and [witness lemma](Weighted/Witness.lean) select a term in that tail by comparison with a convergent power series. A nearby witness bounds the next filtered sum. A distant witness supplies a later index where the same bound holds again. The [growth argument](Weighted/Growth.lean) uses the last such index before an arbitrary endpoint to bound all the normalized logarithms.

The [block criterion](Weighted/Criterion.lean) applies this argument at the root determined by the multiplicities of the blocks. For the two blocks above the equation is (c − 1)(1 + c) = 2.

## Reproduce

Use Lean and Mathlib 4.36.0. From this directory run

```sh
lake exe cache get
lake build Solution
sh compare.sh
```

The [comparison script](compare.sh) uses the pinned Lean toolchain with `leanexport` and Comparator. It produces fresh exports of the independent statement and proof modules. The two placeholders occur only in the Challenge. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../LICENSE)
