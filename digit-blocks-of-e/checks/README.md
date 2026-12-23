# Verification for *The block complexity of the digits of e*

Run the following from the paper directory or from the root of the extracted ZIP. Use Python 3.10 or later with SymPy and leave assertions enabled. The recorded run used Python 3.14.4 and SymPy 1.14.0.

```sh
python3 checks/check.py
```

To compare with the supplied transcript on a system with `diff`, run

```sh
python3 checks/check.py | diff - checks/expected-output.txt
```

A matching transcript produces no differences. The checks use integers and exact rational linear algebra. They need no downloads or files from the manuscript build.

## What the program checks

**The first complete set of four-digit blocks.** With $q=30{,}000!$, the program computes $p/q$ by summing the exponential series through $1/q$. The omitted tail lies between $0$ and $1/q$. Both endpoints give the same first 110,000 digits after the decimal point. A scan of overlapping windows, including those beginning with zero, first reaches 10,000 distinct blocks at position 102,127. The last new block is `1769`.

**Copying words (§§ 2 and 4).** The program examines all binary words of lengths 2 through 11 and ternary words of lengths 2 through 7. It uses every shorter block length $n$ admitting a repeated block and every $L$ with $1\le 2L-1\le n$.

- The first-occurrence bound and its injection are checked for 110,822 choices of word, lengths and repeated start. The family $0\,1^{5n}\,2$ with $n=2L-1$ attains equality for each $1\le L\le100$ tested.
- For each word and eligible pair of lengths, the program cuts on every grid of step $1\le h\le L$ and tests every divisor $a$ of $h$. The 58,860 checks verify the reconstruction, the value of the word and the bounds on the pieces and shift remainders.
- A separate test takes $1\le a\le11$, $1\le h/a\le9$ integral, every source offset modulo $h$, every target offset modulo $a$ and all lengths from $1$ to $4h$. This covers 4,965,840 alignments.

**Constants and dimensions (§§ 4–7).** Exact inequalities check the two prefix lengths and thresholds, the denominator cost, the average precision, the rounding losses and the polynomial extension. For 544 tests across precision levels, the program uses the quotient of $\mathbb Q[t,u]$ by $(t^W,u^r,t^{\lfloor W/2\rfloor}u^2)$ with $y=u$, $x=t^a u^b$ and $f=(1+t)xy$. It compares the dimensions with the ranks obtained at $Z=5$. In 16 further examples both coefficient matrices of $ZY^2-(1-Y)^2$ are singular, yet evaluation at $Z=2$ gives full rank.

**Polynomial relations at several precisions (§7).** In $\mathbb Q[t,u]/(t^W,u^6)$ put $y=u$, $x=tu^b$ and $f=(1+t)xy$. The tests use $W\in\{2,3,6\}$, $b\in\{1,2\}$, initial degree caps $(0,1),(1,1),(5,1)$ and $1\le s\le4$. For every level from 1 to $W$ the program computes $2f^s-(1-f)^s$ in two ways. It projects after each multiplication, then compares with a direct expansion projected just once at the end. It checks that the maps preserve the discarded terms and that the rank losses satisfy the bound in §7.2. The 264 tests include 288 individual steps where the induced inclusion has a nonzero kernel. In 176 tests the final image has positive codimension.

**The derivative argument (§§ 8–9).** A fixed seed generates 60 small systems. The program checks the dimension and spanning assertions for three choices of subspace in each system. In 95 tests the split span is proper and in 85 it is the whole space.

The finite tests check examples and numerical inequalities. The general arguments, including the uniformity in the base and the passage to arbitrarily large lengths, are in the paper.

## License

The project-owned code, transcript and guide are distributed under the Apache License, Version 2.0. The full text is in `LICENSE` at the root of the archive or repository.
