# Sources and proof dependencies

## Field theorem

- [OpenAI, Arithmetic tensor geometry, periods and transcendence, Family 382](https://github.com/openai/math/blob/main/lean/docs/382.md). We use the field definition and the [integer Subspace Theorem](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean) with identity matrices at the selected finite primes. The forms at infinity have coefficients in the field of curve periods. The exceptional subspaces are rational. This is the arithmetic input in Section 4.
- [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04). Finiteness of nondegenerate solutions of the unit equation ensures that distinct shift classes cannot satisfy a fixed rational relation infinitely often. The [author text](https://arxiv.org/abs/math/0409604v1) has the same numbering.
- [Von Liechtenstein, version 2](https://doi.org/10.5281/zenodo.25297138). Theorem 1 treats automatic numbers in a fixed input and output base pair. Sections 2 and 3 use many shifted copies of a form and eliminate one weight at all precisions.
- [Chen, Lemmas 2.1 and 4.3](https://hexagonmath.org/2612.03991v1). The first is the finite block decomposition. The second uses an ordered group and a triangular minor to control the cost of shifts. The finite graph construction draws on [Lyapunov Weaver, Section 3](https://rstation.ai/problems/collatz/papers/173/v1).
- The appendix gives another proof of the needed decomposition. Compare [Cassaigne, Frid, Puzynina and Zamboni, Section 3.1](https://arxiv.org/abs/1406.3974v1) on marker words and [Kempa and Kociumaka, Construction 8.1 and Fact 8.4](https://arxiv.org/abs/1904.04228v2) on minima of randomly ordered blocks. We count distinct contexts at cuts and keep the phase at the far end of each long gap. For integer-base digit words the local bound on starts improves from $O(C^2)$ in [Chen, Lemma 2.1](https://hexagonmath.org/pdf/2612.03991v1#page=4) to $O(C)$, and the weights have logarithmic height at most $n\log b$. Either estimate suffices in the field argument.

## Independence across bases

[Chen, Theorem 3](https://hexagonmath.org/pdf/2612.03991v1#page=2) is an additional external input for Corollary 2 and the opening example. Set the arguments equal to the reciprocals of the bases and use the real place. The shifted digit series are transcendental by [Adamczewski and Bugeaud, Theorem 1](https://doi.org/10.4007/annals.2007.165.547), or by the field theorem. Chen gives independence over the rationals, and the field theorem preserves it over the curve-period field.

Multiplicative independence is required for this application. The field theorem permits dependent bases. Neither the common subsequence condition nor the digit errors alone give the individual independence conditions in Chen’s result.

## Other comparisons

- [Denktaş’s Lean deduction](https://github.com/KoksalBerkay/automatic-irrationality-exponents/blob/d1dd22fc8062cb5176cb067ee4ca7d5b7386db4d/lean/CurvePeriodComplexity.lean) uses the integer Subspace Theorem to prove superlinear subword complexity for irrational real elements of the curve-period field. Our bounds on reading length and digit changes apply to irrational reals algebraic over that field, with the additional inputs in the [Lean guide](../lean/README.md). [Darling, Theorem A](https://hexagonmath.org/2612.03455v1) treats separation and Hamming disagreement for irrational elements of the period field.
- [Krisman, Theorem 1.1](https://hexagonmath.org/2612.01588v1) treats lacunary sums over that field.
- [De Jesús, Theorems 1–4 and Section 10](https://hexagonmath.org/2612.02722v1) discusses values of Hecke–Mahler series, rational dilations and adjoining a particular slope. The two slopes in the opening example cannot both be fractional parts of rational dilations of one slope.
- [Long, Sections 5–6](https://hexagonmath.org/2612.05973v1) uses a dimension comparison for the disjointness of E-values and Mahler values.

The cited results are used with the scopes indicated above. No replay of upstream formal proofs is claimed.
