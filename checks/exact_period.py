"""Rational enclosure for the AKZ period at h = 5/2 in two independent forms.

The analytic error bounds for both calculations are in Section 8 of the paper.
Run with python -B exact_period.py.  No floating point or quadrature libraries.
"""
if not __debug__:
    raise RuntimeError("Run without -O so all controls are checked.")

from fractions import Fraction as Q
from math import comb, isqrt, lcm

S = 2**128


def signpoly(w):
    return 16 + 40*w*(1+w*w) - 25*(1+w*w)**2


def root(a, b):
    """Dyadic approximation with error less than 1/S."""
    assert signpoly(a)*signpoly(b) < 0
    c = signpoly(a)
    while b-a > Q(1, S):
        m = (a+b)/2
        if c*signpoly(m) > 0:
            a = m
        else:
            b = m
    return b


def direct(n=53):
    """Enclose T/pi from Q_h and the cosine substitution."""
    a, b = root(Q(1, 4), Q(1, 2)), root(Q(3, 4), Q(1))
    m, d = (a+b)/2, (b-a)/2
    p = a+b-Q(8, 5)
    r = 2-a*b+p*(a+b)
    P = lambda w: w*w+p*w+r
    assert 2*a+p > 0 and Q(75, 64) < P(a) < P(b) < Q(125, 64)
    # X = 1-16/25 P(m+d cos t), |X| <= 1/4.
    X = [1-Q(16, 25)*P(m), -Q(16, 25)*d*(2*m+p), -Q(16, 25)*d*d]
    den = lcm(*(x.denominator for x in X))
    xi = [int(x * den) for x in X]
    moments = [comb(2*j, j)*4**(n-j) for j in range(n+1)]
    power, val = [1], 0
    for k in range(n+1):
        moment = sum(moments[j]*power[2*j] for j in range(k+1))
        val = 4*den*val + comb(2*k, k)*moment
        nxt = [0]*(len(power)+2)
        for j, y in enumerate(power):
            for i, t in enumerate(xi):
                nxt[i+j] += t*y
        power = nxt
    approx = Q(32, 25)*Q(val, (4*den)**n * 4**n)
    # |P-P_true| <= 16/S, P and P_true > 1, derivative bound 1/2.
    err = Q(8, 5)*Q(8, S) + Q(32, 25)*Q(1, 3*4**n)
    return approx-err, approx+err


def compact(n=24, *, square=False, complement=False):
    """Enclose T/pi via the B moments.  The beta recursion is exact."""
    sl = isqrt(3*S*S)
    u_lo, u_hi = Q(5*S, 3*(sl+1)), Q(5*S, 3*sl)
    if square:
        u_lo, u_hi = u_lo**2, u_hi**2
    assert 0 < u_lo < u_hi < 1
    # R = 2Z-1, Z ~ Beta(2/3,1/3).  B = (1+R R')/2.
    R = [Q(1), Q(1, 3)]
    for k in range(1, n):
        R.append((R[k]/3 + k*R[k-1])/(k+1))
    sign = -1 if complement else 1
    B = [sum(comb(k, j)*R[j]**2*sign**j for j in range(k+1))/2**k for k in range(n+1)]
    if not complement:
        assert B[:3] == [1, Q(5, 9), Q(31, 81)]
    partial = lambda u: sum((1-u)**k*b for k, b in enumerate(B))
    return Q(4, 3)*partial(u_hi), Q(4, 3)*(partial(u_lo)+(1-u_lo)**(n+1)/u_lo)


def arctan_inv(m, n=30):
    s = sum(Q((-1)**k, (2*k+1)*m**(2*k+1)) for k in range(n))
    return sorted([s, s+Q((-1)**n, (2*n+1)*m**(2*n+1))])


if __name__ == '__main__':
    a, b = arctan_inv(5)
    c, d = arctan_inv(239)
    pi_bounds = (16*a-4*d, 16*b-4*c)
    N = 30
    common = None
    for method in (direct, compact):
        lo, hi = method()
        lo, hi = lo*pi_bounds[0], hi*pi_bounds[1]
        left, right = lo*10**N//1, hi*10**N//1
        assert left == right and hi-lo < Q(1, 10**31)
        assert common in (None, left)
        common = left
        print(f"{method.__name__}   {left} / 10^{N} < T(5/2) < {right+1} / 10^{N}")
    # Four deliberate changes of model must give disjoint enclosures for T/pi.
    lo, hi = direct()
    m = isqrt(3*S*S)
    for name, (l, r) in [
        ("half-period", (lo/2, hi/2)),
        ("Hamiltonian scaled by 1/M", (lo*Q(3*m, 2*S), hi*Q(3*(m+1), 2*S))),
        ("u squared in resolvent", compact(square=True)),
        ("one beta flipped", compact(complement=True)),
    ]:
        assert r < lo or hi < l
        print(f"negative control excluded   {name}")
