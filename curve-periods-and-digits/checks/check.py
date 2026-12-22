"""Exact finite checks for Curve periods and low-complexity digit expansions.

Run with Python 3.10 or later, without -O. No third-party packages.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, floor, prod


def arctan_bounds(q):
    # The first eight terms end with a negative term. The ninth is positive.
    def term(j):
        return F((-1)**j, (2*j+1)*q**(2*j+1))

    lower = sum(term(j) for j in range(8))
    return lower, lower + term(8)


def digits():
    # Machin's identity. tan(2a)=5/12, tan(4a)=120/119 for a=atan(1/5).
    # As 0 < 4a < 4/5 and tan(4a)>1, 4a-atan(1/239) is in (0, pi/2).
    t = F(1, 5)
    for _ in range(2):
        t = 2*t/(1-t*t)
    u = F(1, 239)
    assert (t-u)/(1+t*u) == 1
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    lo, hi = 16*a-4*d, 16*b-4*c
    assert 3 < lo < hi < 4
    examples = [(lo-3, hi-3, '000000010000001000000100000010'),
                (1/hi, 1/lo, '000100100100100100100100010010')]
    for small, large, prefix in examples:
        sums = [floor(j*small) for j in range(1201)]
        assert sums == [floor(j*large) for j in range(1201)]
        word = ''.join(str(y-x) for x, y in zip(sums, sums[1:]))
        assert word[:30] == prefix
        for n in range(1, 151):
            assert len({word[j:j+n] for j in range(len(word)-n+1)}) <= n+1
        print('Opening digits:', word[:30], '| 1200 certified digits, 150 block counts')


def overwrites():
    # Materialize each list, never the intervening part of the record.
    previous_end = total = blocks = 0
    for j in range(1, 13):
        size = j * 2**j
        start = 1 << size
        record = ''.join(format(i, f'0{j}b') for i in range(2**j))
        assert len(record) == size
        assert len({record[i:i+j] for i in range(0, size, j)}) == 2**j
        if j == 2:
            assert start == 256 and record == '00011011'
        blocks += 2**j
        assert previous_end <= start
        previous_end = start + size
        total += size
        assert total <= 2*size
        next_size = (j+1) * 2**(j+1)
        # Largest M for which j is still the last complete list.
        last = (1 << next_size) + next_size - 1
        assert previous_end <= last < (1 << (next_size+1)) <= (1 << (4*size+1))
    print('Disjoint lists:', j, '| aligned binary words:', blocks)

    for j in range(1, 129):
        ball = sum(comb(j, h) for h in range(j//4+1))
        if j <= 12:
            assert ball == sum(4*i.bit_count() <= j for i in range(1 << j))
        # Raise the analytic bound to the fourth power to avoid rounding.
        assert ball**4 * 3**(3*j) <= 4**(4*j)
        if j >= 64:
            # Even 2j different comparison blocks cover less than half.
            assert 2*j*ball < 2**(j-1)
            assert 2**(j-1)*F(j, 4) == F(j*2**j, 8)
    print('Hamming ball bounds:', j, '| half-list exclusions for C=2:', j-63)


def error_patterns():
    # M=2^64. Each occupied shell has five errors at its left endpoint
    # across five records. B=3|E|/128 is sufficient since log(2)>2/3.
    # Multiply the score by 64 to avoid division.
    count = moved = 0
    for mask in range(1 << 16):
        cumul = [0]
        for i in range(16):
            cumul.append(cumul[-1] + 5*((mask >> i) & 1))
        penalty = 64 + 12*cumul[-1]
        # After shell 31 the score decreases strictly.
        k = max(range(17), key=lambda r: 64*cumul[r] - penalty*r)
        j = 16 + k
        assert 16 <= j <= 32
        for t in range(1, 17-k):
            assert 64*(cumul[k+t]-cumul[k]) <= penalty*t
        # For larger t the left side stays fixed and the bound increases.
        count += 1
        moved += int(j > 16)
    assert moved > 0
    print('Dyadic multiset patterns:', count, '| choices above the initial scale:', moved)


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def order(g):
    # U_g(n)=(2^g[0] * 5^g[1])^(-n). No tied slopes in this example.
    return F(2)**(-g[0]) * F(5)**(-g[1])


def finite_part(x):
    # Product of the normalised 2-adic and 5-adic absolute values.
    assert isinstance(x, int) and x > 0
    y = x
    for p in (2, 5):
        while y % p == 0:
            y //= p
    return F(y, x)


def shifts():
    pool = [(1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (2, 1), (1, 2)]
    cases = pivots = 0
    for mask in range(1, 1 << len(pool)):
        support = [g for i, g in enumerate(pool) if mask >> i & 1]
        shifts = support + [(-1, 0)]   # Include the extra unit 2^n.
        H = {(0, 0)}
        while True:
            J = H | {plus(a, g) for a in H for g in shifts}
            if len(J) <= 2*len(H):
                break
            H = J
        H = sorted(H, key=order)
        q = max(support, key=order)
        for idx, a in enumerate(H):
            # In the submatrix, the (idx,k) entry can be nonzero
            # exactly when H[k]+q is in a+support.
            columns = {plus(a, g) for g in support}
            assert columns <= J and plus(a, q) in columns
            assert all(plus(t, q) not in columns for t in H[idx+1:])
        omitted = {plus(a, q) for a in H}
        assert len(omitted) == len(H)
        pivots += len(H)
        n = 3
        U = {t: order(t)**n for t in J}
        Q = 2**max(0, max(n*t[0] for t in J))*5**max(0, max(n*t[1] for t in J))
        Z = (3, 7)
        X = {(j, t): Z[j]*Q*U[t] for j in (0, 1) for t in J}
        assert all(x.denominator == 1 for x in X.values())
        coeff = {(j, g): (j+1)*(i+1) for j in (0, 1) for i, g in enumerate(support)}
        rho = sum(Z[j]*U[g]*c for (j, g), c in coeff.items())
        finite = prod(finite_part(int(x)) for x in X.values())
        retained = prod(x for (j, t), x in X.items() if j or t not in omitted)
        copies = []
        for a in H:
            row = sum(c*X[j, plus(a, g)] for (j, g), c in coeff.items())
            assert row == Q*U[a]*rho
            copies.append(row)
        expected = Z[0]**(len(J)-len(H))*Z[1]**len(J)*(rho/U[q])**len(H)
        assert finite*retained*prod(copies) == expected
        cases += 1
    print('Shift sets:', cases, '| triangular pivots:', pivots, '| product identities:', cases)


def eliminate():
    cases = 0
    for n in range(1, 21):
        x, y = F(1, 2**n), F(1, 5**n)
        R = [1+x, y-1, 2*x+y]
        z = [F(n+1, n+2), F(2, 3**n)]
        z.append(-(z[0]*R[0]+z[1]*R[1])/R[2])
        assert sum(a*b for a, b in zip(z, R)) == 0
        for precision in range(1, 9):
            P = [sum((x**j*y**(precision-j) for j in range(precision+1))),
                 (1-y)**precision, 1+x**precision]
            lhs = sum(a*b for a, b in zip(z, P))
            rhs = sum(z[j]/R[2]*(R[2]*P[j]-R[j]*P[2]) for j in (0, 1))
            assert lhs == rhs
            cases += 1
    print('Elimination identities:', cases, '| 8 precisions per relation')


def value(w, b):
    x = 0
    for digit in w:
        x = x*b + digit
    return F(x, b**len(w))


def periodic(w, b, r):
    """The first 4r letters must prescribe a period of at most 2r."""
    assert len(w) == 4*r
    choices = {value(w[:p], b)/(1-F(1, b**p))
               for p in range(1, 2*r+1) if w[p:] == w[:-p]}
    assert len(choices) == 1
    return choices.pop()


def cuts(word, b, r):
    """Check actual finite decomposition, including all-zero continuation."""
    M = len(word)
    w = word + (0,)*(40*r+1)
    # Lexicographic order tests identities valid for every order.
    # No j >= M+r can be a cut, by repetition of the all-zero block.
    W = [w[j:j+8*r] for j in range(M+2*r+1)]
    positions = [0]
    for j in range(r, M+r):
        windows = W[j-r:j+1], W[j:j+r+1]
        if any(len(set(u)) == r+1 and min(u) == W[j] for u in windows):
            positions.append(j)
    last = {}
    left = {}
    right = {}
    total = F(0)
    subtractions = 0
    terms = []
    for a, c in zip(positions, positions[1:] + [None]):
        key = w[a-r:a+20*r] if a else None
        if key in last:
            assert a-last[key] > r
        last[key] = a
        if c is not None and c-a <= 10*r:
            U = value(w[a:c], b)
            assert left.setdefault(key, (c-a, U)) == (c-a, U)
        else:
            tail = periodic(w[a+3*r:a+7*r], b, r)
            U = value(w[a:a+3*r], b) + tail/b**(3*r)
            assert left.setdefault(key, (None, U)) == (None, U)
        term = U/b**a
        terms.append((a, U))
        if c is not None and c-a > 10*r:
            V = periodic(w[c:c+4*r], b, r)
            ctx = w[c-r:c+20*r]
            assert right.setdefault(ctx, V) == V
            term -= V/b**c
            terms.append((c, -V))
            subtractions += 1
        stop = c if c is not None else max(a, M)
        assert term == value(w[a:stop], b)/b**a
        total += term
    assert total == value(word, b)
    assert len({x for _, x in terms}) <= 2*len(last)
    assert all(abs(x) <= 1 and x.denominator <= b**(21*r) for _, x in terms)
    # Use the widest window with floor(n/21)=r, including both endpoints.
    counts = {}
    first = peak = 0
    for pos in positions:
        while pos - positions[first] > 21*r+20:
            old = positions[first]
            key = w[old-r:old+20*r] if old else None
            counts[key] -= 1
            first += 1
        key = w[pos-r:pos+20*r] if pos else None
        counts[key] = counts.get(key, 0) + 1
        peak = max(peak, counts[key])
    assert peak <= 21
    first = 0
    for i, (pos, _) in enumerate(terms):
        while pos - terms[first][0] > 21*r+20:
            first += 1
        assert i-first+1 <= 2*21*len(last)
    return len(positions), subtractions, peak


def block_checks():
    assert value((0, 1, 0, 1, 0, 1, 0), 2) == F(1, 3) - F(2, 3*2**7)
    words = gaps = subtract = peak = 0
    for b, r in product((2, 3, 10), (1, 2, 3, 5)):
        for j in range(1, 41):
            p = 1+(j-1) % (2*r)
            period = tuple((i*i+j*i+j) % b for i in range(p))
            flank = tuple(((i+j)*(i+1)//3) % b for i in range(12*r))
            for word in (period*(24*r//p+1),
                         flank + period*(38*r//p+1) + flank[::-1],
                         tuple(((i+j).bit_count()+j) % b for i in range(55*r)),
                         (0,)*(6*r) + (b-1,)*(33*r) + (1,)*(7*r)):
                g, s, local = cuts(word, b, r)
                gaps += g
                subtract += s
                peak = max(peak, local)
                words += 1
    # Cuts in the periodic interior are exactly r+1 positions apart.
    for r in (1, 2, 3, 5):
        g, s, local = cuts(((0,)*r + (1,))*60, 2, r)
        assert local == 21
        gaps += g
        subtract += s
        peak = max(peak, local)
        words += 1
    assert subtract > 0
    print('Word reconstructions:', words, '| gaps:', gaps, '| finite long gaps:', subtract,
          '| maximum local occurrences per context:', peak)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. The checks use assertions.')
    digits()
    overwrites()
    error_patterns()
    shifts()
    eliminate()
    block_checks()
    print('All finite checks passed.')
