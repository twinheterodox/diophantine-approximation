# Growth criteria for reciprocal series with nonincreasing weights

**twinheterodox** · [Hexagon 2611.00440v1](https://hexagonmath.org/2611.00440v1) · [Paper](../../output/pdf/weighted-family-growth.pdf) · [Source](../../paper/weighted-family-growth.tex)

For positive integer weights in nonincreasing order, the sufficient growth base c > 1 satisfies

$$
(c-1)^2\sum_{j=0}^{d-1} w_j c^j = w_0.
$$

## Theorems

The independent [statements](FamilyGrowthChallenge.lean) use zero-based integer sequences, so Lean index i is paper index i + 1. Weights already start at zero in the paper. The comparison propositions take the specified real roots above one as inputs.

| Paper | Lean proof in the FamilyGrowth namespace | Scope |
| --- | --- | --- |
| Theorem 1.1 | [strict](FamilyGrowth/Main.lean) | Unit numerators and total weight at least two |
| Theorem 1.2 | [general](FamilyGrowth/Main.lean) | Polynomial size bounds, convergence and irrationality |
| Proposition 4.1 | [roots](FamilyGrowth/Roots.lean) | Equality for constant weights and strict comparison otherwise |
| Proposition 4.2 | [products](FamilyGrowth/Products.lean) | Comparison for finite product substitutions and the equality conditions |

## Proof

The [decomposition](FamilyGrowth/Steps.lean) represents the weights by the differences between consecutive weights, taking the next weight after the last to be zero. Each difference gives the multiplicity of a block of consecutive terms. The polynomial identity for these multiplicities puts the problem in the form required by the [shared criterion](../../lean/Weighted/Criterion.lean).

The [comparison estimates](FamilyGrowth/Comparison.lean) use strict monotonicity above one and the geometric sum. The product comparison allows any common upper bound on the coefficients of the first factor. Equality forces those coefficients to attain that bound and the second factor to be constant.

## Reproduce

Keep the [shared project](../../lean/) in the same checkout. From this directory run

```sh
lake exe cache get
lake build FamilyGrowthSolution
sh compare.sh
```

The [comparison script](compare.sh) uses Lean 4.36.0, `leanexport` and Comparator. The four placeholders occur only in the Challenge. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../../LICENSE)
