"""Exact controls for the compact IBP kernel. Python standard library only."""
if not __debug__:
    raise RuntimeError("Run without -O so all controls are checked.")

from fractions import Fraction as Q
from math import comb


def verify_cleared_polynomial():
    # Polynomials of individual degree at most (2,2,1) agree iff they do so
    # on a product grid of (3,3,2) distinct values.
    for z in range(3):
        for w in range(3):
            for u in range(2):
                L = (1-z)*(1-w)
                B = z*w+L
                R = 1-(1-u)*B
                n = z*(1-z)*(2*w-1)+w*(1-w)*(2*z-1)
                assert n == (z+w-1)*(1-B)
                assert (4-3*z-3*w)*R + 3*(1-u)*n == R-3*u*(B-2*L)


def centered_moments(N):
    # Raw beta(2/3,1/3) moments followed by an exact binomial transform.
    raw = [Q(1)]
    for k in range(N):
        raw.append(raw[-1]*Q(3*k+2, 3*(k+1)))
    return [sum(comb(n,j)*(-1)**(n-j)*2**j*raw[j] for j in range(n+1))
            for n in range(N+1)]


def check(N=90):
    verify_cleared_polynomial()
    r = centered_moments(N+1)
    m = [sum(comb(n,j)*r[j]**2 for j in range(n+1))/2**n for n in range(N+2)]
    assert m[:3] == [1, Q(5,9), Q(31,81)]
    unsigned, reversed_tilt = 0, 0
    for n in range(N+1):
        def weighted(sign):
            return sum(comb(n,j)*(r[j]+sign*r[j+1])**2
                       for j in range(n+1))/2**(n+2)
        L = weighted(-1)
        P = weighted(+1)
        assert m[n+1] == P+L
        # Coefficients of (1-u)^n in the normalized -P', D' and -(P+D)'.
        a = (n+1)*m[n+1]
        b = (sum(m[:n+1])-a)/2
        g = 3*(n+1)*L
        assert 0 < b < a and a-b == g
        unsigned += a+b == g
        reversed_tilt += a-b == 3*(n+1)*P
        if n in (0,1,2,3):
            print(f"order {n}: -P'/A {a}, D'/A {b}, -(P+D)'/A {g}")
    assert not unsigned and not reversed_tilt
    print(f"verified cleared identity and {N+1} rational Taylor coefficients")
    print(f"passes with wrong turn sign: {unsigned}/{N+1}")
    print(f"passes with both beta parameters reversed: {reversed_tilt}/{N+1}")


if __name__ == '__main__':
    check()
