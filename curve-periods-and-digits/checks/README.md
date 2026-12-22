# Exact checks for *Curve periods and low-complexity digit expansions*

From the root of the extracted archive or the paper directory, run

```sh
python3 checks/check.py
```

Python 3.10 or later suffices. All calculations use the standard library. Assertions must be enabled. The reference transcript is [expected-output.txt](expected-output.txt).

## What is tested

- **Opening example.** The tangent addition formula gives Machin’s identity. Alternating series for the two arctangents enclose $\pi$ between rational endpoints. The floors needed for the first 1,200 steps agree at both endpoints, including after inversion. The check compares the first 30 digits with each display and counts blocks through length 150 in these finite prefixes.
- **Overwriting the binary record.** For $1\le j\le 12$ the program forms the list of all $2^j$ binary words of length $j$, checks its aligned blocks and tests the spacing and cost estimates using the endpoints of the intervals. For $j=2$ the list starts at position 256, counting from zero. The intervening digits are never stored.
- **Distance from comparison words.** For $1\le j\le 128$ the program computes the exact size of a binary Hamming ball of radius $\lfloor j/4\rfloor$ and tests the upper bound by raising it to the fourth power. It also counts the ball by enumeration through length 12. For $C=2$ and $64\le j\le128$, the union bound alone excludes more than half the list from all $2j$ balls together. The general argument in Section 2.1 works for every fixed $C\ge2$ and all sufficiently large $j$.
- **Common scale.** There are $2^{16}$ choices of occupied dyadic shells with indices 16 through 31. An occupied shell contributes five errors at its left endpoint, allowing multiplicity. With $M=2^{64}$ and $B=3|E|/128$, the lemma’s hypothesis follows from $\log 2>2/3$. The score and all comparisons are evaluated with integers. Once the right end passes the last shell, the count stays fixed.
- **Shifts and omitted columns.** All 127 nonempty subsets of seven exponent pairs are tested with $U_{a,b}=2^{-3a}5^{-3b}$ and two weights. These are examples where the product bound is an equality after cancelling the finite factors, since the integer weights 3 and 7 are coprime to 10. The test compares the actual product with the formula and checks the locations of the triangular pivots.
- **Elimination.** A fixed relation among three rational weights is used at eight precisions for each of twenty scales. All 160 before-and-after sums are compared exactly.
- **Appendix.** For the decomposition identities, the test uses lexicographic order on blocks and pads finite words by zeros. It checks each gap, consistency at repeated contexts, both phases of long finite gaps, the reconstructed value and the sizes of the weights. The 1,920 original cases use bases 2, 3 and 10 and four different block parameters. Four additional periodic words attain 21 occurrences of a single selected context within a window of length $21r+20$. The local count includes both terms at a cut when present. The appendix proves the existence of an order selecting few distinct contexts by averaging.

These tests check finite instances. The general theorems and external inputs require mathematical arguments.

The program and its documentation are distributed under the Apache License, Version 2.0. The full license is at the root of the archive and the repository.
