"""Draw the sample triangle and Hamiltonian levels in affine gap coordinates.

The contour is computed with the exact branch formula. This picture is for
orientation only. It does not enter either the proof or the numerical tests.
"""
from pathlib import Path
from math import pi, sin, cos, acos, sqrt
import matplotlib
matplotlib.use("pdf")
from matplotlib import pyplot as plt
from matplotlib.patches import Circle, Arc, Polygon

matplotlib.rcParams.update({
    "font.size": 10.4, "font.family": "serif", "font.serif": ["DejaVu Serif"],
    "mathtext.fontset": "cm", "pdf.fonttype": 42, "axes.linewidth": 0.7,
})
ink, blue, red = "#162c40", "#096f82", "#b64720"
light, fill = "#d6eaf0", "#fbe8d4"
fig, (left, right) = plt.subplots(1, 2, figsize=(5.85, 2.22),
                                 gridspec_kw={"width_ratios": [0.89, 1.17]})
fig.subplots_adjust(left=0, bottom=0, right=1, top=1, wspace=0.04)
for ax in (left, right):
    ax.set_aspect("equal")
    ax.axis("off")


def label(ax, x, y, s, color=ink, size=10.4):
    ax.text(x, y, s, ha="center", va="center", color=color, size=size)


left.set_xlim(-1.47, 1.53)
left.set_ylim(-1.33, 1.33)
points = [(1, 0), (0, 1), (0, -1)]
left.add_patch(Circle((0, 0), 1, ec=ink, fc="none", lw=1.1))
left.add_patch(Polygon(points, ec=blue, fc=light, lw=1.3))
left.plot([0, 1], [0, 0], lw=0.65, color=ink, ls=":")
for start, stop in [(0, 90), (90, 270), (270, 360)]:
    left.add_patch(Arc((0, 0), 0.61, 0.61, theta1=start+4, theta2=stop-4,
                       color=ink, lw=0.65))
for p, name, loc in zip(points, ("$A$", "$B$", "$C$"), [(1.15, 0), (0, 1.16), (0, -1.16)]):
    left.plot(*p, "o", ms=3.8, color=blue)
    label(left, *loc, name)
for p, name in [((0.34, 0.34), "$x$"), ((-0.48, 0), "$y$"), ((0.34, -0.34), "$z$")]:
    label(left, *p, name)

# Vertices with all the angular mass on x, y and z respectively.
v = [(-1, 0), (1, 0), (0, sqrt(3))]


def position(x, y, z):
    return (y-x)/(2*pi), sqrt(3)*z/(2*pi)


right.set_xlim(-1.34, 1.34)
right.set_ylim(-0.22, 1.87)
right.add_patch(Polygon(v, ec=ink, fc="none", lw=0.9))
inset = [position(*angles) for angles in [(pi, pi/2, pi/2), (pi/2, pi, pi/2),
                                          (pi/2, pi/2, pi)]]
right.add_patch(Polygon(inset, ec=red, fc=fill, ls="--", lw=0.8))


def contour(h):
    def crossing(lo, hi, increasing):
        for _ in range(62):
            a = (lo+hi)/2
            if (2*sin(a)*(1-cos(a)) < h) == increasing:
                lo = a
            else:
                hi = a
        return (lo+hi)/2

    lo, hi = crossing(0., 2*pi/3, True), crossing(2*pi/3, pi, False)
    for j in range(801):
        t = j*pi/400
        a = (hi+lo-(hi-lo)*cos(t))/2
        b = acos(min(1., max(-1., cos(a)+h/(2*sin(a)))))
        if j <= 400:
            b = -b
        yield position(a+b, a-b, 2*pi-2*a)


for h, color in [(2, blue), (2.5, red)]:
    points = list(contour(h))
    right.plot(*zip(*points), lw=1.35, color=color)
    if h == 2:
        right.annotate("", points[99], points[76],
                       arrowprops=dict(arrowstyle="-|>", color=color, lw=0.9,
                                       shrinkA=0, shrinkB=0, mutation_scale=9))
p = position(pi/2, pi, pi/2)
right.plot(*p, "o", color=blue, ms=3.9)
label(right, 0.58, 0.35, "$H=2$", blue)
label(right, 0.0, sqrt(3)/3, "$M$", ink, 9)
right.plot([-0.74, -0.26, -0.108], [0.62, 0.62, 0.593], color=red, lw=0.7)
label(right, -1.025, 0.62, "$H=5/2$", red)
label(right, 0, -0.125, "$z=0$")
label(right, -0.665, 1.08, "$y=0$")
label(right, 0.665, 1.08, "$x=0$")
fig.savefig(Path(__file__).with_name("gaps.pdf"),
            metadata={"Title": "Angular gaps and the labelled orbit", "Author": "",
                      "CreationDate": None, "ModDate": None})
plt.close(fig)
