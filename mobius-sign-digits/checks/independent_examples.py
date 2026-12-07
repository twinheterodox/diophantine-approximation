"""Independent integer-arithmetic checks for the 6 December 2026 manuscript."""

from itertools import product
from math import gcd, isqrt, lcm, prod


def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def mobius_table(limit):
    # Invert 1 * mu = [n = 1], adding each proper divisor's contribution.
    mu = [0] * (limit + 1)
    mu[1] = 1
    for d in range(1, limit + 1):
        for n in range(2 * d, limit + 1, d):
            mu[n] -= mu[d]
    return mu


def printed_examples():
    limit = 2048
    mu = mobius_table(limit)
    first = [[n for n in range(1, 20) if mu[n] == sign][:3] for sign in (1, -1)]
    assert first == [[1, 6, 10], [2, 3, 5]]
    print("First occupied positions for P and N:", *first)

    bits = 160
    numerator = 0
    for n in range(1, bits + 1):
        numerator = 2 * numerator + mu[n]
    # The omitted signed tail is bounded in absolute value by one last-place unit.
    scale = 10**40
    lower = (numerator - 1) * scale // 2**bits
    upper = (numerator + 1) * scale // 2**bits
    assert lower == upper
    digits = f"{lower:040d}"
    assert digits.startswith("102011334817810364743")
    print("Certified decimal prefix for P - N: 0." + digits)

    for center, sign in ((199, -1), (649, 1)):
        assert mu[center] == sign and center % 2 == 1
        for neighbor, square in ((center - 1, 9), (center + 1, 25)):
            for dilation in (1, 2):
                assert neighbor % (square * dilation) == 0
                assert mu[neighbor // dilation] == 0
        print(f"Both neighbors vanish at dilations 1 and 2 for {center} (sign {sign:+}).")
    assert is_prime(199) and is_prime(11) and is_prime(59) and 649 == 11 * 59

    for n in range(1, limit + 1):
        assert mu[n]**2 == sum(mu[d] for d in range(1, isqrt(n) + 1) if n % d**2 == 0)
        if n % 2 == 0:
            k = n // 2
            assert mu[n]**2 == (k % 2) * mu[k]**2
    print(f"Lambert coefficient identity and even-squarefree reindexing through {limit}.")

    assert {n*n % 5 for n in range(1, 5)} == {1, 4}
    for root, expected in ((7, 0), (7 * 31, 2)):
        assert root**2 % 5 == 4
        assert mu[root]**2 + mu[root] == expected
    assert (7**2 + 1) % 25 == 0 and (7**2 + 1) % 125 != 0
    assert (17**2 + 1) % 5 == 0 and (17**2 + 1) % 25 != 0
    print("Square classes, the two prime-square weights, and both exact 5-adic exponents agree.")


def direct_sign_centers():
    # Reviewer's direct proof of Theorem 1, with a residue class and competing dilations.
    modulus, target_class = 5, 3
    dilations = (2, 3, 4)
    M = lcm(*dilations)
    r0 = 2
    for c, sign in ((1, -1), (7, 1)):
        period = modulus
        residue = target_class * pow(c, -1, modulus) % modulus
        constraints = {}
        q = 2
        for h in (-2, -1, 1, 2):
            while not is_prime(q) or (M * modulus * c * h) % q == 0:
                q += 1
            q_squared = q*q
            rhs = -h * pow(r0 * c, -1, q_squared) % q_squared
            residue += period * ((rhs - residue) * pow(period, -1, q_squared) % q_squared)
            period *= q_squared
            constraints[h] = q
            q += 1
        assert gcd(residue, period) == 1
        ell = residue
        while ell <= max(c, M) or not is_prime(ell):
            ell += period
        n = c * ell
        x = r0 * n
        assert n % modulus == target_class and gcd(n, M) == 1
        assert c == 1 or (is_prime(c) and c != ell)
        assert [r for r in dilations if x % r == 0] == [r0]
        for h, q in constraints.items():
            assert (x + h) % q**2 == 0
            for r in dilations:
                if (x + h) % r == 0:
                    assert ((x + h) // r) % q**2 == 0
        print(f"Class 3 mod 5, dilations {dilations}, sign {sign:+}, L=2: "
              f"prime ell={ell}, center x={x}, offset primes={list(constraints.values())}.")


def nonconstant_interpolation():
    # Evaluation on every nonzero ternary triple, using only nonconstant monomials.
    points = [p for p in product((-1, 0, 1), repeat=3) if any(p)]
    exponents = [e for e in product((0, 1, 2), repeat=3) if any(e)]
    matrix = [[prod(v**j for v, j in zip(point, power)) % 101 for power in exponents]
              for point in points]
    for col in range(len(exponents)):
        pivot = next(i for i in range(col, len(matrix)) if matrix[i][col] % 101)
        matrix[pivot], matrix[col] = matrix[col], matrix[pivot]
        inverse = pow(matrix[col][col], -1, 101)
        for row in matrix[col + 1:]:
            factor = row[col] * inverse % 101
            for j in range(col, len(exponents)):
                row[j] = (row[j] - factor * matrix[col][j]) % 101
    print("All 26 nonconstant monomials give full rank on 26 nonzero ternary triples modulo 101.")


def exact_lifts():
    tests = 0
    for A, e, h, q in product((1, 6, 35, 98), (1, 2, 3, 4), (-3, -2, -1, 1, 2, 3),
                              (2, 3, 5, 7, 11, 13)):
        if gcd(e * A * h, q) != 1:
            continue
        for root in range(1, q):
            if (A * root**e + h) % q != 0:
                continue
            modulus = q
            for s in (1, 2, 3):
                next_modulus = modulus * q
                lifts = range(root, next_modulus, modulus)
                surviving = []
                for t in lifts:
                    value = A * t**e + h
                    assert t % q and value % modulus == 0
                    if value % next_modulus == 0:
                        surviving.append(t)
                    else:
                        assert value % q**(s+1) != 0
                assert len(surviving) == 1
                root, = surviving
                modulus = next_modulus
                tests += 1
    print(f"Verified {tests} simple-root lifting steps, each with precisely q-1 exact-exponent lifts.")


if __name__ == "__main__":
    printed_examples()
    direct_sign_centers()
    nonconstant_interpolation()
    exact_lifts()
