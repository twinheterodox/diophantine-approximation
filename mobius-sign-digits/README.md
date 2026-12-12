# Linear independence of Möbius digit sums

twinheterodox
Prepared with Codex
December 6, 2026

Let P and N be the sums of 2^(-n) over positive integers at which the
Möbius function equals +1 and -1, respectively. Theorem 1 proves that
1, P and N are linearly independent over the rationals. In particular
P - t N is irrational for every rational t. The same result holds jointly
in all reduced classes of a fixed modulus and at all positive integer
dilations of the digit positions, over the field of a fixed Pisot base.

Theorem 2 treats multiplicative functions whose values on prime powers
depend only on the exponent and belong to {-1,0,1}. Assuming the sequence
of prime-power values has both a zero and a nonzero entry, it determines
which reduced-class series vanish and proves joint independence of every
remaining value, across functions, classes and dilations, together with 1.

Read [`output/pdf/mobius-sign-digits.pdf`](output/pdf/mobius-sign-digits.pdf). The editable source is
[`paper/mobius-sign-digits.tex`](paper/mobius-sign-digits.tex).

## Reproduction from this directory

```sh
make
make -s check
```

The manuscript builds with pdfLaTeX from TeX Live, including the
twemojis package for the bear glyph. The bundled examples and both
independent checkers use only the Python standard library (Python 3.9
or later). The command above checks the numerical examples and the
quoted decimal by exact arithmetic. Its output is in [`checks/expected.txt`](checks/expected.txt).

To reproduce the independent audits' finite calculations, run

```sh
python3 checks/independent_examples.py
python3 checks/independent_remainders.py
```

Compare the outputs with [`checks/independent_examples.expected.txt`](checks/independent_examples.expected.txt) and
[`checks/independent_remainders.expected.txt`](checks/independent_remainders.expected.txt), respectively. The first
program checks the 40-place enclosure of P - N, the isolated coefficients,
the interpolation example, and 1,026 lifting steps. The second checks
the binary remainder formula for six rational slopes at three prime
centers and the sign-digit and residue-class identities through 50,000.

The bear glyph is Twemoji artwork by Twitter, Inc. and other contributors
(<https://github.com/twitter/twemoji>), licensed under CC BY 4.0
(<https://creativecommons.org/licenses/by/4.0/>).

## Lean formalization

[Hexagon 2612.00624v1](https://hexagonmath.org/2612.00624v1) · [Proof guide and statements](https://github.com/twinheterodox/diophantine-approximation/blob/a1ffa0704a2f5971dd56e246d657dbdf6b4b5be6/mobius-sign-digits/lean/README.md)

Lean proves the independence of $1,P,N$ over the rationals and the irrationality of $P-tN$ for every rational $t$. It also covers the Pisot base extension in Theorem 1 and the vanishing and joint independence results in Theorem 2.

## License

Project-owned material in this repository, including the corresponding files
in earlier public versions and downloads, is available under the Apache
License, Version 2.0. The full text is in [`LICENSE`](LICENSE). Third-party material
retains its own terms. Existing license grants continue to apply.
The Twemoji artwork carries the CC BY 4.0 attribution given above.
