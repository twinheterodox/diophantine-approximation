"""Check the new binary proof and progression examples using exact arithmetic."""

from fractions import Fraction
from math import gcd, isqrt, lcm


def mobius_and_primes(limit):
    primes = [True] * (limit + 1)
    primes[:2] = [False, False]
    mu = [1] * (limit + 1)
    mu[0] = 0
    for p in range(2, limit + 1):
        if primes[p]:
            for j in range(2 * p, limit + 1, p):
                primes[j] = False
            for j in range(p, limit + 1, p):
                mu[j] = -mu[j]
            for j in range(p*p, limit + 1, p*p):
                mu[j] = 0
    return mu, primes


def geometric_remainder(mu, x, length, t):
    # Compute a finite S and its prefix independently of the proposed tail formula.
    v = t.denominator
    values = {0: 0, 1: v, -1: -t.numerator}
    k = x - length - 1
    end = x + 36
    full = prefix = 0
    for n in range(1, end + 1):
        full = 2 * full + values[mu[n]]
        if n == k:
            prefix = full
    remainder = Fraction(full - (prefix << (end-k)), v * 2**(end-k))
    error = sum(Fraction(values[mu[x+h]], v * 2**h) for h in range(length + 1, end-x + 1))
    assert remainder == (-t + error) / 2**(length+1)
    c_max = max(1, abs(t))
    omitted = Fraction(c_max, 2**(end-x))
    assert abs(error) + omitted <= Fraction(c_max, 2**length)
    if Fraction(c_max, 2**length) < abs(t):
        assert abs(remainder) > omitted / 2**(length+1)


def main():
    mu, primes = mobius_and_primes(50000)
    slopes = (Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(1, 5), Fraction(-7, 5))
    for length, x in enumerate((17, 727, 47527), 1):
        assert primes[x] and mu[x] == -1
        offsets = [h for h in range(-length, length+1) if h]
        for h in offsets:
            assert mu[x+h] == 0
        for t in slopes:
            geometric_remainder(mu, x, length, t)
        print(f"L={length}, prime x={x}: exact remainder formula and rigorous tail bound "
              f"verified at {len(slopes)} rational slopes.")

    # Reconstruct a reduced CRT progression explicitly for radius 2.
    residue, modulus = 0, 1
    for h, q in zip((-2, -1, 1, 2), (3, 5, 7, 11)):
        step = (-h - residue) * pow(modulus, -1, q*q) % (q*q)
        residue += modulus * step
        modulus *= q*q
    assert gcd(residue, modulus) == 1
    assert 1 < residue < modulus
    assert all(residue % i for i in range(2, isqrt(residue) + 1))
    print(f"The prescribed radius-2 congruences give a prime center {residue} modulo {modulus}.")

    period = lcm(18, 50)
    solutions = [x for x in range(1, 2*period+1) if x % 18 == 1 and x % 50 == 49]
    assert period == 450 and solutions == [199, 649]
    assert [mu[x] for x in solutions] == [-1, 1]
    for x in solutions:
        assert (x-1) % 18 == 0 and (x+1) % 50 == 0
        assert all(mu[(x+h)//r] == 0 for h in (-1, 1) for r in (1, 2))
    print("The first two centers in the progression 199 mod 450 have opposite signs "
          "and both neighbors vanish for dilations 1 and 2.")

    for n in range(1, len(mu)):
        positive, negative = int(mu[n] == 1), int(mu[n] == -1)
        assert positive * negative == 0 and positive + negative == mu[n]**2
        odd_class = (n % 2 == 1) * mu[n]**2
        mod4_sum = (n % 4 == 1) * mu[n]**2 + (n % 4 == 3) * mu[n]**2
        assert odd_class == mod4_sum
    print("Checked disjoint sign digits and the mod-2/mod-4 identity through n=50000.")


if __name__ == "__main__":
    main()
