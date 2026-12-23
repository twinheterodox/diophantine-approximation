# The block complexity of the digits of e

Lean 4.36.0 proves Theorems 1–3 of [Hexagon 2612.06750v1](https://hexagonmath.org/2612.06750v1) with no additional mathematical hypotheses. See the [paper](../output/pdf/digit-blocks-of-e.pdf), [standalone statements](EBlocksChallenge.lean) and [proof entry point](EBlocksSolution.lean). All logarithms are natural.

## Reading the statements

For an integer base $b\ge 2$, the digit at index zero is the first digit after the radix point. The prefix code of length $i$ is $\lfloor b^i\{x\}\rfloor$. Subtracting $b$ times this code from the next gives the digit, with trailing zeros at a terminating expansion. A window is a function on `Fin n`. The function `blocks` counts distinct windows entirely within the first $M$ digits, allowing overlaps. The function `complexity` counts all distinct windows in the infinite expansion. [Digits](EBlocks/Digits.lean) and [Starts](EBlocks/Starts.lean) justify the digit representation and finiteness.

All five targets are in the namespace `EBlocks`.

| Result | Declaration | Conclusion |
| --- | --- | --- |
| Theorem 1 | [theorem_one](EBlocks/MainE.lean) | $p_b(n,e)>n\log\log n/100000$ for every $n\ge 2$, and $p_b(n,e)/n\to\infty$. |
| Theorem 2 | [theorem_two_real](EBlocks/MainE.lean) | For real $c\ge 1$ with $K=32c$ integral, the first $Kn$ digits contain more than $cn$ different blocks if $\log\log n\ge 96000c$. |
| Theorem 2 | [theorem_two](EBlocks/MainE.lean) | For integral $C\ge 1$, both the preceding bound and the shorter prefix $11Cn$ with threshold $10^8 C$. |
| Theorem 3 | [theorem_three](EBlocks/General.lean) | For any irreducible relation $P(e,\{\xi\})=0$ with $\xi$ real transcendental, the prefix $15sCn$ contains more than $Cn$ blocks when $\log\log n\ge A_P C$. Eventually $p_b(n,\xi)>n\log\log n/(2A_P)$ simultaneously for every base. |
| Theorem 3 | [algebraic_over_e](EBlocks/General.lean) | Given transcendence over $\mathbb Q$ and algebraicity over $\mathbb Q(e)$, construct such a relation and obtain both bounds. |

Here $s=\deg_Y P$ and $C$ in Theorem 3 is a positive integer. Lean's logarithm is total, so the first target even includes the natural indices zero and one under that convention.

## Proof guide

* [Copy](EBlocks/Copy.lean) and [Preparation](EBlocks/Preparation.lean) turn a bound on the number of windows into information about the digit word. The proof retains multiple levels of accuracy in rational approximations.
* [Multiplicity](EBlocks/Multiplicity.lean), [BasisReduction](EBlocks/BasisReduction.lean) and [ChooseBasis](EBlocks/ChooseBasis.lean) develop the determinant, derivative and degree estimates. [MainE](EBlocks/MainE.lean) rules out the configurations needed in the argument and deduces the bounds for $e$.
* [RealRank](EBlocks/RealRank.lean), [WordBox](EBlocks/WordBox.lean) and [IntegralResult](EBlocks/IntegralResult.lean) treat powers of a root and the integer polynomial estimate. [Relation](EBlocks/Relation.lean) supplies an irreducible relation for the fractional part. [ClearHeight](EBlocks/ClearHeight.lean) controls its coefficients after clearing denominators. See [NOTICE](NOTICE) for the port of the Lindemann proof used in specialization.

The selected results exclude Corollaries 4 and 9, the illustrative examples, the sharpness discussion and the [finite computations](../checks/README.md). The intermediate estimates are proved in the forms used here. In particular, the proof excludes each required counterexample in `no_bad_box` without separately asserting a single choice of coefficients for all parameters in Lemma 7.

## Computing the constant

In `ℚ[X][X]` the outer variable is $Y$ and the inner variable is $Z$. The map `spec` substitutes $e$ for $Z$. To compute $A_P$ from the coefficient table, sum the degrees in $Z$ of the rows (degree zero for a zero row), obtaining $d$. Clear denominators by their product over the rectangle $0\le i\le s$, $0\le j\le d$. Multiply the sum of absolute values of the resulting integers by $3^d$ to obtain $L$. Then use `threshold s d L`, defined in the [statement file](EBlocksChallenge.lean).

After building the solution, save the following as `Calculator.lean` and run `lake env lean Calculator.lean`. The equality follows by unfolding the definitions. The last command gives `1501946711374582116` for $P=Y-Z+2$.

```lean
import EBlocks.General
open EBlocks Polynomial Finset

def boundFromTable (s : ℕ) (deg : ℕ → ℕ) (a : ℕ → ℕ → ℚ) : ℕ :=
  let d := ∑ i : Fin (s+1), deg i.val
  let D := ∏ i : Fin (s+1), ∏ j : Fin (d+1), (a i.val j.val).den
  let L := 3 ^ d * ∑ i : Fin (s+1), ∑ j : Fin (d+1),
    let q := a i.val j.val
    (q.num * (D / q.den : ℕ) : ℤ).natAbs
  threshold s d L

example (P : ℚ[X][X]) :
    boundFromTable P.natDegree (fun i => (P.coeff i).natDegree)
      (fun i j => (P.coeff i).coeff j) = constantP P := by
  rfl

#eval boundFromTable 1 (fun i => if i = 0 then 1 else 0)
  (fun i j => match i, j with
    | 0, 0 => 2
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0)
```

## Checking the proofs

From this directory, with the pinned toolchain and Mathlib dependencies available, run

```sh
lake exe cache get
lake --wfail build EBlocksSolution
sh compare.sh
```

The last command requires Comparator and leanexport. It builds the separate statement module, exports both modules and compares the five names in [comparator.json](comparator.json). Only the statement module contains five intentional proof placeholders. The solution imports the proofs and has none. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. For the correspondence to the manuscript, methods and sources, see [formalization.yaml](formalization.yaml) and the [source guide](../sources/README.md).
