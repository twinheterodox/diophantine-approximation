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
| Staircase weights | [staircase](FamilyGrowth/Staircase.lean) | For every positive d and c > 1, the defining equation holds exactly when c = (d+1)^(1/d) |
| Weights (3,2,1) | [three_two_one](FamilyGrowth/Staircase.lean) | The base is the cube root of four |

## Proof

The [decomposition](FamilyGrowth/Steps.lean) represents the weights by the differences between consecutive weights, taking the next weight after the last to be zero. Each difference gives the multiplicity of a block of consecutive terms. The polynomial identity for these multiplicities puts the problem in the form required by the [shared criterion](../../lean/Weighted/Criterion.lean).

The [comparison estimates](FamilyGrowth/Comparison.lean) use strict monotonicity above one and the geometric sum. The product comparison allows any common upper bound on the coefficients of the first factor. Equality forces those coefficients to attain that bound and the second factor to be constant.

The staircase proof expands the defining polynomial by induction. After multiplication by $(c-1)^2$ it equals $c^{d+1}-(d+1)c+d$. Setting it equal to $d$ gives $c^d=d+1$ since $c>1$.

The [registered version](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000034&version=1) covers the [earlier 4 statements](https://github.com/twinheterodox/diophantine-approximation/blob/27e7211d6666328bf2be5e00ea3e0638eacf15a7/weighted-reciprocal-growth/family/lean/README.md). This revision adds the two results on staircase weights.

## Reproduce

Keep the [shared project](../../lean/) in the same checkout. From this directory run

```sh
lake exe cache get
lake build FamilyGrowthSolution
sh compare.sh
```

The [comparison script](compare.sh) uses Lean 4.36.0, `leanexport` and Comparator. The six placeholders occur only in the Challenge. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../../LICENSE)
