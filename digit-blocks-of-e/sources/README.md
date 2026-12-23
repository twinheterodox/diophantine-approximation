# Sources and proof dependencies

The bibliography in the [paper](../output/pdf/digit-blocks-of-e.pdf) gives the titles and editions. This guide identifies the passages used and the claims that depend on them.

## What is assumed

The proofs of Theorems 1–3 include the arithmetic estimate at $e$ and the combinatorial bounds they require. They use standard facts about the exponential, elementary linear algebra and complex analysis. Corollary 4 also uses [Adamczewski and Bugeaud, Theorem 1](https://doi.org/10.4007/annals.2007.165.547) for the case of real algebraic irrationals.

## Earlier results and the comparison in Section 1

- [Adamczewski, Corollary 2 and Remark 8](https://arxiv.org/abs/1205.0961v1) give the earlier lower bound for $e$ and the question concerning automatic digits.
- [Barez, Theorem 1 and Corollary 4](https://hexagonmath.org/2612.05926v1) give the exceptional-set results. Theorem 1 includes $e^\rho$ for every nonzero rational $\rho$. Corollary 4 treats a broader class of values. The present paper obtains a bound at every length for $e$ and works over the smaller field $\mathbb Q(e)$ for the extension.
- [Goel, Theorem 1.2(2)](https://hexagonmath.org/2612.01123v1) supplies a quantitative comparison for algebraic irrationals. [Version 2](https://hexagonmath.org/2612.01123v2) also states the bound used in the comparison. The proofs here are independent of that effective estimate.

## Methods adapted in the paper

| Passage | Role |
| --- | --- |
| [Weaver, §3](https://rstation.ai/problems/collatz/papers/173/v1), [Chen, Lemma 2.1](https://hexagonmath.org/2612.03991v1) and [*Curve periods and low-complexity digit expansions*, Appendix A](https://hexagonmath.org/2612.06146v1) | Earlier ways of decomposing words. Section 2 bounds the union of positions belonging to first occurrences and copies the prefix from those positions. |
| [Long, §§11.2–11.3](https://hexagonmath.org/2612.06250v1) | Retaining several orders of accuracy in a quotient. Sections 5–6 keep the sizes of relations under control while counting the independent equations available at each level. |
| [Barez, Lemmas 2 and 6](https://hexagonmath.org/2612.05926v1) | Weighted Padé approximation and the passage from polynomial entries to exponential scalings. Sections 8–9 give the quantitative argument for a matrix that can vary with the input. |
| [Chudnovsky, Fischler and Rivoal, §3.2, Lemma 3.6](https://hexagonmath.org/2612.00136v1) | Choice of an extremal subspace. Section 8.2 maximizes a difference and uses a small perturbation to obtain uniqueness. |
| [Fischler, §3](https://arxiv.org/abs/1609.09770v1) | Derivatives and multiplicity estimates. Lemma 8 keeps track of the dimension of a space of polynomial solutions. |
| [Zudilin, Lemma 1.1](https://doi.org/10.1070/SM1995v186n04ABEH000031) ([author copy in Russian, p. 94](https://www.math.ru.nl/~zudilin/PS/E-functions.pdf)) and [Fischler and Rivoal, Lemma 2](https://arxiv.org/abs/2312.12043v2) | The factorial basis used to make the vanishing equations integral in Section 9. |

The source check covered the indicated statements and methods. The [finite checks](../checks/README.md) concern the arguments and examples in this paper. They do not verify the cited papers.
