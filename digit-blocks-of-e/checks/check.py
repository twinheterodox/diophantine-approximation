"""Exact examples and bounds for The block complexity of the digits of e.

Requires Python 3.10+ and SymPy. Run from the root of the verification bundle.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from random import Random
import sys

import sympy as sp


def first_complete_prefix():
    # p/q is the exponential series through 1/30000!, with q=30000!.
    # Its positive remainder is < 1/q by comparison with a geometric series.
    p = q = 1
    for j in range(1, 30001):
        p = j*p + 1
        q *= j
    precision = 110000
    scale = 10**precision
    lower = p*scale // q
    assert lower == (p+1)*scale // q
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(precision+10)
    digits = str(lower)[1:]
    assert len(digits) == precision and digits[:9] == '718281828'
    seen = set()
    for end in range(4, len(digits)+1):
        block = digits[end-4:end]
        seen.add(block)
        if len(seen) == 10000:
            assert (block, end) == ('1769', 102127)
            print('Final new four-digit block and last position', block, end)
            return
    raise AssertionError("Missing four-digit block")


def first(word, k):
    starts = {}
    for i in range(len(word) - k + 1):
        starts.setdefault(word[i:i+k], i)
    return starts


def check_word(word, n, length):
    """Verify the two translations and the copying construction of Section 2."""
    size = len(word)
    first_n = set(first(word, n).values())
    others = set(range(size - n + 1)) - first_n
    if not others:
        return 0, 0
    assert 2 * length - 1 <= n
    first_l = list(first(word, length).values())
    covered = {z for i in first_l for z in range(i, i+length)}
    for s in others:
        shifted = {}
        for i in first_l:
            assert i < s or i > s + n - length
            for z in range(i, i+length):
                image = z - (length-1 if i < s else n-length)
                assert shifted.setdefault(z, image) == image
                assert (image < s) == (i < s)
                assert image <= i and i+length <= image+n
                if 0 <= image <= size-n:
                    assert image in first_n
        assert len(set(shifted.values())) == len(covered)
        assert len(covered) <= len(first_n) + 2*(length-1)

    ref = ''.join(word[i] for i in sorted(covered))
    assert set(first(word, length)) <= set(first(ref, length))
    blocks = (size + length - 1) // length
    trials = 0
    for h in range(1, length+1):
        starts, pieces = [], []
        for start in range(0, size, length):
            offset = min(start, size-length)
            pos = ref.index(word[offset:offset+length]) + start-offset
            limit = pos + min(length, size-start)
            while pos < limit:
                stop = min(limit, (pos//h+1)*h)
                pieces.append(ref[pos:stop])
                starts.append(start)
                start += stop-pos
                pos = stop
        assert ''.join(pieces) == word
        assert max(map(len, pieces)) <= h
        assert len(pieces) <= size//h + 2*blocks
        assert len(set(pieces)) <= len(covered)//h + 2*blocks
        for a in range(1, h+1):
            if h % a:
                continue
            assert len({z % a for z in starts}) <= 2*blocks
            # Multiply the reconstructed base-three fraction by 3^size.
            value = 0
            for z, piece in zip(starts, pieces):
                u, r = divmod(z, a)
                value += int(piece, 3) * 3**(size - a*u - r - len(piece))
            assert value == int(word, 3)
            trials += 1
    return len(others), trials


def words():
    assert len(first('718281828', 4)) == 5
    assert [10] + [10-3+8*i for i in (1, 2, 3)] == [10, 15, 23, 31]
    translations = copies = 0
    for base, maximum in [(2, 11), (3, 7)]:
        for size in range(2, maximum+1):
            for letters in product('012'[:base], repeat=size):
                word = ''.join(letters)
                for n in range(1, size):
                    for length in range(1, (n+1)//2 + 1):
                        a, b = check_word(word, n, length)
                        translations += a
                        copies += b
    print('Word, n, L and repeated-start tests', translations)
    print('Reconstruction and shift tests', copies)
    for length in range(1, 101):
        n = 2*length-1
        word = '0' + '1'*(5*n) + '2'
        covered = {z for i in first(word, length).values() for z in range(i, i+length)}
        assert len(covered) == len(first(word, n)) + 2*(length-1) == 2*length+1
    print('Equality examples', 100)


def alignment():
    trials = 0
    for a in range(1, 12):
        for ratio in range(1, 10):
            h = ratio*a
            for source in range(h):
                for target in range(a):
                    for length in range(1, 4*h+1):
                        cuts = range(h, source+length, h)
                        residues = {target % a}
                        residues.update((target-source+cut) % a for cut in cuts)
                        assert residues <= {target % a, (target-source) % a}
                        trials += 1
    print('Aligned source and target intervals', trials)


def constants():
    # Normalize the table by C. Use lower bounds on exp from its series.
    def exp_lower(x, degree):
        return sum(Q(x**j, factorial(j)) for j in range(degree+1))

    assert exp_lower(Q(227, 100), 8) > Q(256, 27)
    assert exp_lower(1, 5) > Q(27, 10)
    assert Q(27, 10)**7 > 1001
    # K/C, g in L=ceil(n/g), S, bounds on d/C, m/C and p/C,
    # then bounds on log(W)/C, log(N)/C, 49 log(N)/C and the threshold.
    for K, g, S, d, m, p, logw, logdim, bound, threshold in [
        (32, 2, 136, 400, 4480, 128, 25, 1957, 95893, 96000),
        (11, 250, 800000, 811900, 8805500, 5500, 35, 1887048, 92465352, 10**8)
    ]:
        M = 3*2**21*S
        W = K*M
        assert 2*g*K == p
        assert (1+Q(2, g))*S + p == d
        assert K*S+p == m <= W
        assert W % 3 == 0 and 10000 <= W < Q(27, 10)**logw
        assert 1000*M < 2**threshold
        cost = Q(1001, 1000)*(Q(3*d, S*K) + Q(1, 3) + Q(1000*p, W))
        assert cost < (Q(610, 1000) if K == 32 else Q(611, 1000))
        assert logdim == logw + Q(227, 100)*d + 8*p
        assert 49*logdim == bound < threshold
        print('K/C', K, 'denominator ratio <=', cost, '49 log(N)/C <=', bound)

    # C = ceil(X/3125)/32. The worst relative rounding loss is at X=100000.
    assert 32*3125 == 100000
    assert Q(96000, 100000)+Q(96000, 32*100000) < 1
    for k in (32, 33, 65, 10000):
        for delta in (0, Q(1, 100), Q(312499, 100)):
            X = 3125*k + delta
            C = Q(-(-X//3125), 32)
            assert C >= 1 and C*100000 >= X >= 96000*C

    assert Q(629, 1024)-Q(611, 1000) > Q(3, 1000)
    assert 1-Q(3, 4)*Q(1000, 1001) <= Q(251, 1000)
    assert Q(3*(10000+1), 2*10000) < Q(1501, 1000)
    mean = 1-Q(251, 1000)*Q(1501, 1000)
    exponent = Q(630, 1024)-mean
    lifted = (-4+Q(629, 1024))/513
    assert exponent < -Q(1, 128) and lifted < -Q(1, 160)
    print('Mean precision >=', mean, 'mean exponent <=', exponent, 'lifted <=', lifted)

    # Cancel s and C from the upper bounds for the general theorem.
    S = 800000
    assert (1+Q(2, 250))*S + 500*15 == 813900
    assert S+500 <= 3*2**21*S
    cost = Q(1001, 1000)*(Q(4*813900, 15*S)+Q(1, 3)+Q(500000, 3*2**21*S))
    assert cost < Q(606, 1000)
    assert 1-Q(3, 4)*Q(999, 1000) <= Q(251, 1000)
    for s in (1, 2, 3, 10, 31, 65):
        for count in (1, 2, 7, 30):
            for cap in (4, 1000):
                j = cap*s*count
                ratio = Q(comb(j-s+count, count), comb(j+count, count))
                canc = Q(1)
                for i in range(1, count+1):
                    canc *= 1-Q(s, j+i)
                assert ratio == canc >= 1-Q(s*count, j+1) >= 1-Q(1, cap)
    print('General denominator ratio <=', cost)
    U = 513
    assert lifted+Q(1, 512)+Q(1, 2048) < 0
    assert Q(1, 32768)+Q(2, 2**16) < Q(1, 2048)
    assert 2**17 == 4*32768 and 2**16 <= U**5
    assert Q(1, 512)-Q(2, 32768*U)-Q(4, U**6) > Q(1, 1024)
    print('Polynomial extension and arithmetic margins passed')


def rows_at_levels():
    """Model y=u, x=t^a u^b in Q[t,u]/(t^W, u^r, t^l u^2).
    Exact dependencies and nonconstant shift increments occur in this model.
    At Z=5, Z-2-f with f=(1+t)xy has a triangular multiplication matrix.
    """
    count = 0
    for W, r, a, b, j, k in product((6, 9), (5, 8), (0, 2), (1, 3), (2, 4), (1, 2)):
        def ok(i, q):
            return i < W and q < r and (i < W//2 or q < 2)

        def labels(s, u, v):
            return {(i+a*x, y+b*x)
                    for i in range(s) for x in range(v+1) for y in range(u+1)
                    if ok(i+a*x, y+b*x)}

        full = sorted(labels(W, j, k))
        small = sorted(labels(W, j-1, k-1))
        low = sorted(labels(W//3, j, k))
        index = {label: i for i, label in enumerate(full)}
        identity = sp.eye(len(full))
        cols = sp.zeros(len(full), len(small))
        for c, (i, q) in enumerate(small):
            cols[index[i, q], c] += 3
            for h in (0, 1):
                target = i+a+h, q+b+1
                if ok(*target):
                    cols[index[target], c] -= 1
        rows = identity[:, [index[v] for v in low]]
        dims, ranks = [], []
        for s in range(W+1):
            h = len(labels(s, j, k))
            hp = len(labels(s, j-1, k-1))
            dims.append(h)
            assert hp >= Q(j, j+1)*Q(k, k+1)*h
            # High t-powers can be represented using any label, including x.
            tail = {v for v in full if ok(v[0]+s, v[1])}
            keep = set(full) - {(i+s, q) for i, q in tail}
            take = sorted(index[v] for v in keep)
            space = cols[take, :]
            codim = space.row_join(rows[take, :]).rank() - space.rank()
            assert codim <= h-hp
            ranks.append(len(low)-codim)
            count += 1
        increments = [u-v for u, v in zip(dims[1:], dims)]
        assert increments == sorted(increments, reverse=True)
        assert ranks == sorted(ranks, reverse=True) and ranks[0] == len(low)
        assert 2*(W//3)*sum(dims) <= W*(W+1)*len(low)
    print('Truncated quotient and precision tests', count)


def derivative_ranks():
    """Solve factorial equations over Q and test the evaluation rank at one."""
    rng = Random(271828)
    proper = full = 0
    for _ in range(60):
        n = rng.randrange(2, 5)
        lam = [0] + [rng.randrange(1, 3) for _ in range(n-1)]
        G = sp.eye(n)
        for _ in range(5):
            i, j = rng.sample(range(n), 2)
            G[i, :] += rng.choice([-2, -1, 1, 2])*G[j, :]
        M = rng.randrange(3, 8)
        orders = [rng.randrange(1, 2*M+1) for _ in range(n-1)] + [1]
        while sum(orders) >= n*M:
            orders[orders.index(max(orders))] -= 1
        equations = sp.Matrix([
            [G[i, j]*comb(d, h)*lam[j]**(d-h) if h <= d else 0
             for h in range(M) for j in range(n)]
            for i in range(n) for d in range(orders[i])])
        generators = equations.nullspace()
        for basis in (generators, generators[:1], generators[::2]):
            split = [sp.Matrix([P[h*n+i] if lam[i] == l else 0 for i in range(n)])
                     for P in basis for h in range(M) for l in set(lam)]
            S = sp.Matrix.hstack(*sp.Matrix.hstack(*split).columnspace())
            r = S.cols
            proper += int(r < n)
            full += int(r == n)
            perm = sorted(range(n), key=lambda i: -orders[i])
            pivots = (G*S)[perm, :].T.rref()[1]
            weight = sum(orders[perm[i]] for i in pivots)
            # Using integral orders, the exact derivative loss is at most r(r-1).
            loss = r*M - len(basis) - weight + r*(r-1)
            assert loss >= 0
            V = sp.Matrix.hstack(*basis)
            coeffs = []
            for h in range(M):
                kernel = V[n*(h+1):, :].nullspace()
                image = V[n*h:n*(h+1), :]*sp.Matrix.hstack(*kernel) if kernel else sp.zeros(n, 0)
                coeffs.append(image)
            assert sum(x.rank() for x in coeffs) == len(basis)
            assert sum(sp.Matrix.hstack(*coeffs[:i+1]).rank() for i in range(M)) >= len(basis)
            values = []
            for k in range(loss+r):
                for P in basis:
                    values.append(sp.Matrix([
                        sum(comb(k, j)*lam[i]**(k-j)*P[h*n+i]/factorial(h-j)
                            for h in range(M) for j in range(min(h, k)+1))
                        for i in range(n)]))
                if sp.Matrix.hstack(*values).rank() == r:
                    break
            assert sp.Matrix.hstack(*values).rank() == r
            assert S.row_join(sp.Matrix.hstack(*values)).rank() == r
    print('Derivative tests with proper and full split spans', proper, full)


def quotient_maps():
    """Compare successive projections with direct multiplication.
    Use y=u, x=t u^b, f=(1+t)xy in Q[t,u]/(t^W,u^6).
    The starting caps are j0,1 and both increase by one at each step.
    """
    tests = kernels = losses = 0
    for W, b, j0, s in product((2, 3, 6), (1, 2), (0, 1, 5), range(1, 5)):
        def labels(i, start, stop):
            return {(a+x, y+b*x) for a in range(start, stop)
                    for y in range(j0+i+1) for x in range(2+i)
                    if a+x < W and y+b*x < 6}

        for level in range(1, W+1):
            low = [labels(i, 0, level) for i in range(s+1)]
            high = [labels(i, level, W) for i in range(s+1)]
            E = [sorted(lo-hi) for lo, hi in zip(low, high)]
            power = complement = sp.eye(len(E[0]))
            total = 0
            for i in range(1, s+1):
                # Both linear maps must send discarded terms to discarded terms.
                assert high[i-1] <= high[i]
                assert all((a+h, q+b+1) in high[i] or a+h >= W or q+b+1 >= 6
                           for a, q in high[i-1] for h in (1, 2))
                target = {v: k for k, v in enumerate(E[i])}
                J = sp.zeros(len(target), len(E[i-1]))
                A = J.copy()
                for k, (a, q) in enumerate(E[i-1]):
                    if (a, q) in target:
                        J[target[a, q], k] = 1
                    for h in (1, 2):
                        v = a+h, q+b+1
                        if v in target:
                            A[target[v], k] = 1
                rank = J.rank()
                kernels += int(rank < J.cols)
                loss = J.rows-rank
                assert loss <= len(low[i])-len(low[i-1])
                assert (J-A).rank() >= rank
                total += loss
                power = A*power
                complement = (J-A)*complement

            # Separately expand P(2,f) = 2 f^s - (1-f)^s before projection.
            direct = sp.zeros(len(E[s]), len(E[0]))
            for k, (a, q) in enumerate(E[0]):
                for j in range(s+1):
                    coeff = 2*(j == s) - (-1)**j*comb(s, j)
                    for h in range(j+1):
                        v = a+j+h, q+(b+1)*j
                        if v in target:
                            direct[target[v], k] += coeff*comb(j, h)
            assert direct == 2*power-complement
            gap = direct.rows-direct.rank()
            assert gap <= total <= len(low[s])-len(low[0])
            losses += int(gap > 0)
            tests += 1
    assert 0 < kernels and 0 < losses < tests
    print('Polynomial quotient tests', tests, 'noninjective inclusions', kernels,
          'positive final codimensions', losses)


def polynomial_rank():
    # P(Z,Y) = Z Y^2 - (1-Y)^2. In Q[t,u]/(t^w, u^d (u-1)^d) put f=t+u.
    # Both coefficients are singular but the specialization Z=2 is invertible.
    tests = 0
    for w, d in product(range(2, 6), range(1, 5)):
        t, u = sp.zeros(w), sp.zeros(d)
        for i in range(w-1):
            t[i+1, i] = 1
        for i in range(d-1):
            u[i+1, i] = 1
        cell = sp.kronecker_product(t, sp.eye(d)) + sp.kronecker_product(sp.eye(w), u)
        f = sp.diag(cell, cell + sp.eye(d*w))
        first_coeff = f**2
        constant = -(f-sp.eye(2*d*w))**2
        assert first_coeff.rank() < f.rows and constant.rank() < f.rows
        assert (2*first_coeff+constant).det() == (-2)**(w*d)
        tests += 1
    print('Singular coefficient pairs with full polynomial rank', tests)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    first_complete_prefix()
    constants()
    words()
    alignment()
    rows_at_levels()
    derivative_ranks()
    polynomial_rank()
    quotient_maps()
    print("All finite checks passed.")
