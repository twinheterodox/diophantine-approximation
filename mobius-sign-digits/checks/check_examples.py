"""Exact finite examples from Linear independence of Möbius digit sums."""

from fractions import Fraction
from math import isqrt, prod


def mobius(n):
    """Compute the Möbius function by trial division."""
    assert n >= 1
    sign = 1
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            n //= divisor
            if n % divisor == 0:
                return 0
            sign = -sign
        divisor += 1
    return -sign if n > 1 else sign


def check_binary_expansions():
    positive = [n for n in range(1, 11) if mobius(n) == 1]
    negative = [n for n in range(1, 6) if mobius(n) == -1]
    assert positive == [1, 6, 10]
    assert negative == [2, 3, 5]
    print("First three occupied positions for P and N:", positive, negative)

    terms = 100
    partial = sum(Fraction(mobius(n), 2**n) for n in range(1, terms + 1))
    error = Fraction(1, 2**terms)
    scale = 10**21
    lower = (partial - error) * scale
    upper = (partial + error) * scale
    common = lower // 1
    assert common == upper // 1 == 102011334817810364743
    print(f"First 21 decimal places of P - N: 0.{common:021d}")


def check_isolated_positions():
    for center, factors, sign in [(199, [199], -1), (649, [11, 59], 1)]:
        for p in factors:
            assert p > 1 and all(p % d for d in range(2, isqrt(p) + 1))
        assert center == prod(factors) and center % 2 == 1
        assert mobius(center) == sign
        for neighbor, square in [(center - 1, 9), (center + 1, 25)]:
            for dilation in (1, 2):
                assert neighbor % dilation == 0
                quotient = neighbor // dilation
                assert quotient % square == 0 and mobius(quotient) == 0
        print(f"Center {center} has sign {sign:+d}. Both neighboring "
              "positions vanish at dilations 1 and 2.")


def check_residues():
    square_classes = {n * n % 5 for n in range(1, 5)}
    assert square_classes == {1, 4}
    print("Reduced square classes modulo 5:", sorted(square_classes))

    for n, expected in [(7**2, 0), (7**2 * 31**2, 2)]:
        root = isqrt(n)
        assert n == root**2 and n % 5 == 4
        # A squarefree root uses only exponent two in n. If each prime
        # square has weight -1, their product is the Möbius sign of root.
        assert mobius(root) != 0
        assert 1 + mobius(root) == expected
        print(f"At {n} the two prime-square weights sum to {expected}.")

    for prime, exponent in [(7, 2), (17, 1)]:
        assert prime % 5 == 2
        value = prime**2 + 1
        assert value % (5**exponent) == 0
        assert value % (5**(exponent + 1)) != 0
        print(f"The exact exponent of 5 in {prime}^2 + 1 is {exponent}.")


if __name__ == "__main__":
    check_binary_expansions()
    check_isolated_positions()
    check_residues()
