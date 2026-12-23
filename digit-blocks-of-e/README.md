# The block complexity of the digits of e

[Read the paper](output/pdf/digit-blocks-of-e.pdf) · [LaTeX source](paper/digit-blocks-of-e.tex) · [Download the verification archive](output/pdf/digit-blocks-of-e-checks.zip)

The decimal expansion of $e$ begins $2.718281828\ldots$. The first nine digits after the point give six overlapping windows of length four, but only five different blocks. The block `1828` appears twice. By decimal place 102,127 all 10,000 four-digit blocks have appeared.

How many different blocks must occur as their length grows? Write $p_b(n,e)$ for the number of distinct length-$n$ blocks in the fractional digits in base $b$. We prove that for all integers $b,n\ge2$,

$$
p_b(n,e)>\frac{n\log\log n}{100\,000}.
$$

In particular $p_b(n,e)/n$ tends to infinity. [Barez](https://hexagonmath.org/2612.05926v1) states the result outside a set of lengths of logarithmic density zero. The argument here treats one length at a time and leaves no exceptions. Whether every finite decimal string occurs in $e$ remains open.

## How far must we read?

For each positive integer $C$, either row guarantees **more than $Cn$ distinct blocks of length $n$** within the indicated prefix, uniformly in the base. Logarithms are natural.

| Digits read | Sufficient condition |
| --- | --- |
| $32Cn$ | $\log\log n\ge 96\,000C$ |
| $11Cn$ | $\log\log n\ge 10^8 C$ |

The first row also holds for real $C\ge1$ when $32C$ is an integer. This finer choice of $C$ gives the bound for every length above.

The thresholds are very large. The point is that the prefix length grows linearly with $n$ once $C$ is fixed.

## Further consequences

- Every real transcendental $\xi$ algebraic over $\mathbb Q(e)$ satisfies the same order of lower bound, with an effective constant depending on a defining polynomial. For $\theta$ the fractional part of $\xi$, take an irreducible relation $P(e,\theta)=0$ over the rationals of degree $s$ in the second variable. The first $15sCn$ digits already contain more than $Cn$ distinct length-$n$ blocks once $\log\log n\ge A_P C$, where $C$ is a positive integer and $A_P$ is effective. Examples include $e+1/e$ and $\sqrt{e+\sqrt{2}}$.
- If $\xi$ is irrational and $p_b(n,\xi)/n$ stays bounded along an infinite sequence of lengths in some integer base, then $\xi$ and $e$ are algebraically independent. This also uses [Adamczewski and Bugeaud, Theorem 1](https://doi.org/10.4007/annals.2007.165.547).
- Fix $C_0\ge1$. A word of length $N$ with at most $C_0j$ distinct length-$j$ blocks for every $1\le j\le N$ must differ from the first $N$ fractional digits of $\xi$ in at least a constant times $\log N\log\log N$ places for all sufficiently large $N$. This holds for every $\xi$ in the first item, with a constant depending only on $P$, and with an absolute constant for $e$.

## Lean

The [Lean formalization](https://github.com/twinheterodox/diophantine-approximation/blob/b6cd13103ba07ae713e0f3936c3effbe2b70ab9a/digit-blocks-of-e/lean/README.md) proves Theorems 1–3 as stated, including both prefix bounds and an explicit threshold for Theorem 3. The guide gives the five checked statements and a calculator for the threshold. Corollaries 4 and 9, the examples and the finite checks are outside this selection.

## Reading and checking the proof

Section 2 shows how to copy the prefix using a short text. Sections 4–6 turn those copies into equations and count how many independent equations survive at each precision. Section 7 bounds the dimension lost at each precision when the equation comes from a polynomial relation with $e$. Sections 8–9 prove the arithmetic estimate stated in Section 3.

- [Sources and their roles](sources/README.md)
- [Finite tests and their scope](checks/README.md) · [Expected output](checks/expected-output.txt)
- [Reproducible build script](tools/build_paper.py) · [Build record and checksums](paper/build-record.json)

Run from this directory with Python 3.10 or later, SymPy, pdfLaTeX and Poppler's `pdfinfo` installed. The TeX installation needs the AMS packages, `newtx`, `geometry`, `microtype`, `xcolor` and `hyperref`.

```sh
python3 tools/build_paper.py
```

The script compares two clean PDF builds, assembles the verification ZIP twice and checks the extracted program's output against the recorded transcript.

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE).
