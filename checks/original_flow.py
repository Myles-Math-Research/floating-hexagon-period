"""Check the original labelled flow at a section away from the turning points.

The event is oriented. Taking the first unoriented hit would not compute the
period. Quadrature on the two independent beta variables supplies a second
calculation and an independent derivative check. All results here are numerical.
"""
if not __debug__:
    raise RuntimeError("Run without -O so all controls are checked.")

import math
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.special import roots_jacobi

M = 1.5 * math.sqrt(3)
A = 4 * math.pi / 3
a0 = 2 * math.pi / 3


def flow(t, state):
    x, y, _ = state
    c = math.cos(x + y)
    return [c - math.cos(y), math.cos(x) - c, -c]


def section(t, state):
    return state[0] + state[1] - 2 * a0


section.direction = 1


def first_return(h):
    # The initial point is on the *decreasing* half-sum crossing.
    b = math.acos(math.cos(a0) + h / (2 * math.sin(a0)))
    y0 = np.array([a0 + b, a0 - b, 0.0])
    sol = solve_ivp(flow, (0, 25), y0, events=section, method="DOP853",
                    rtol=5e-14, atol=3e-15, max_step=0.03)
    assert sol.success
    i, j = sol.y_events[0][:2]
    t1, t2 = sol.t_events[0][:2]
    x, y = sol.y[:2]
    drift = abs(np.sin(x) + np.sin(y) - np.sin(x + y) - h).max()
    return t2 - t1, j[2] - i[2], drift, np.linalg.norm(i[:2] - j[:2])


def quadrature(h, size=32):
    q, p = roots_jacobi(size, -2 / 3, -1 / 3)
    z = (q + 1) / 2
    weights = np.outer(p, p) / p.sum()**2
    L = np.outer(1 - z, 1 - z)
    B = np.outer(z, z) + L
    def expectation(values):
        return (weights * values).sum()
    def period(s):
        return A * expectation(1 / (1 + (s / M - 1) * B))
    T = period(h)
    Delta = (T - quad(lambda s: period(s) / s, h, M, epsabs=1e-13)[0]) / 2
    R = 1 + (h / M - 1) * B
    dT = -A / M * expectation(B / R**2)
    dDelta = (dT + T / h) / 2
    ibp_gap = (dT + dDelta) + 3 * A / M * expectation(L / R**2)
    return T, Delta, dT, dDelta, ibp_gap


if __name__ == "__main__":
    for h in [0.5, 1.25, 1 + math.sqrt(2), 2.5, 2.55]:
        t, d, e, r = first_return(h)
        T, D, Tp, Dp, gap = quadrature(h, 48)
        print(f"h={h:.12g}  T={t:.14f}  Delta={d:.14f}  kernel=({T:.14f}, {D:.14f})")
        print(f"  T'={Tp:.12g}  Delta'={Dp:.12g}  IBP={gap:.2e}  drift={e:.2e}  return={r:.2e}")
        assert max(abs(t-T), abs(d-D), e, r, abs(gap)) < 2e-10
        assert 0 < Dp < -Tp

