# Period and edge turn of the floating hexagon

[中文](README.zh.md) · [Paper (PDF)](paper.pdf) · [Lean verification entry](formal/Verify.lean) · [Reproduce the checks](VERIFICATION.md)

A hexagon can recover all its angles and still point in a different direction. When each side joins two points one sixth of a perimeter apart on a convex curve, the remaining rotation decides whether the motion can close. A random triangle on a circle gives a way to measure both the return time and that rotation.

For the hexagon flow of Asipchuk, Kosmakov and Zatitskii (AKZ), **the least period strictly decreases as the energy increases**. This answers the question in [AKZ, April 2026, §4](https://arxiv.org/pdf/2604.10330v1#page=14), using their original time. We obtain a sharp comparison with the turn of a labelled side at every positive derivative order. It gives a short closing argument for their one-sixth disk theorem.

## Two quantities from one triangle

Choose three independent uniform points on the unit circle. Let $Y$ be twice the triangle area. Let $\Gamma$ be the negative dot product of the first and third radius vectors, with labels chosen before reading the circular gaps.

* The density of $Y$ is $T(h)/(2\pi^2)$, where $T$ is the time to recover the **labelled shape**.
* Weighting samples by $\Gamma$ gives a signed density $\Delta(h)/(2\pi^2)$. Here $\Delta$ is the **real angle** swept out by one side during that time. The ratio $\Delta/T$ gives its mean angular velocity.

For example, at $h=2.5$ the shape returns after about $4.278989888570$ units of arclength. The side has advanced about $2.058035887669$ radians. The [original equations](checks/original_flow.py) and a separate integral give these same numbers. [Two rational computations](checks/exact_period.py) enclose the period in an interval of width $10^{-30}$. The turn here is a numerical approximation.

## What is proved

The side length is 2. Write $z=2\pi-x-y$ and $h=\sin x+\sin y+\sin z$ on the cell $x,y,z>0$. The results hold at every $0<h<M=3\sqrt3/2$. Energy labels the orbit and leaves the time parameter unchanged.

For independent $Z,W$ of law $\mathrm{Beta}(2/3,1/3)$ set $B=ZW+(1-Z)(1-W)$. The key identities are

$$
T(h)=\frac{4\pi}{3}\,\mathbb{E}\frac{1}{1-B+(h/M)B},\qquad
2\Delta(h)=T(h)-\int_h^M T(s)\,\frac{ds}{s}.
$$

The period and the sum $T+\Delta$ both have positive Stieltjes representations in the **linear** energy. In particular $T$ decreases from infinity to $4\pi/3$, and $\Delta$ increases from negative infinity to $2\pi/3$. The centre is stationary. Its quoted values are one-sided limits.

* For each $k\ge 1$, $0<(-1)^{k-1}\Delta^{(k)}<(-1)^kT^{(k)}$. The ratio of magnitudes tends to one at zero, so the bound is sharp.
* The frequency $2\pi/T$ is strictly increasing and strictly concave. Its derivatives alternate strictly starting with a positive first derivative.
* The exact ranges below distinguish signs on an interval from extension to the whole positive ray. The extension is analytic. It does not describe orbits above $M$.

| Property of $T+\lambda\Delta$ | Exactly when |
| --- | --- |
| Strict alternating signs at every positive order, starting with a negative first derivative | $\lambda\le 1$ |
| Complete monotonicity on $(0,M)$, including order zero | $-2\le\lambda\le 1$ |
| Stieltjes extension to $(0,\infty)$ | $0\le\lambda\le1$ |

For a nonconstant shape arising from constant sixth-perimeter chords on a convex boundary traversed once, the energy would satisfy $1+\sqrt2<h<M$. There $\pi/2<\Delta<2\pi/3$. In half a perimeter the shape must complete an integer number $j$ of circuits, with $j\Delta=\pi$ as an equality of real angles. No integer works. Only the circle remains.

## Prior work and scope

The scalar density already appears in [Samajdar and Jain, Eq. (29)](https://arxiv.org/pdf/1801.00403v1#page=12). Together with the time identification, its hypergeometric form gives a short proof of decrease. The weighted moments follow from [Sills, Theorem 1.1](https://arxiv.org/pdf/1812.05557#page=3), and an [Appell reduction](https://dlmf.nist.gov/16.16.E5) gives a shortcut to the paired kernels. Section 7 of the paper explains these connections. Our focus is the identification in the AKZ clock, the sharp joint results and the real half-turn argument. We make no priority claim about the scalar distribution or the disk theorem.

We checked the question against arXiv v1. The [IMRN journal record](https://doi.org/10.1093/imrn/rnag203) was accessible, but we could not verify the full revised text. The geometric proof starts from constant one-sixth chords. Applying it to floating bodies uses the external criterion cited in AKZ, Theorem 2, under the stated strict convexity and regular $C^1$ assumptions. The result concerns one perimetral density in the plane. The general Ulam problem remains outside its scope.

## Lean proofs

*I need someone to Lean on*

Start at [Verify.lean](formal/Verify.lean). The fixed question in `formal/Challenge.lean` defines the period and turn from the original flow integrals. [Verification notes](VERIFICATION.md) give the proof map, geometric inputs, pinned dependencies, negative tests and limits of the checks. The [Lean log](evidence/lean.txt) records 46 local modules and 35 named axiom reports.

For a quick check with Python 3.10 or later, run `python3 -B checks/exact_period.py`. It uses only the standard library. The [paper source](manuscript/paper.tex) and [build notes](manuscript/BUILD.md) are included.

This AI-assisted research preprint has not been peer reviewed. OpenAI Codex generated the manuscript, proofs, code and computational checks. Automated checks do not provide independent human review.

## Reuse

Original Lean and program sources are under [MIT](LICENSE). Retain the copyright and permission notices when redistributing copies or substantial portions. Original paper text, figure and documentation are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit *Period and Edge Turn of the Floating Hexagon*, v1.0.0, link to the [versioned source](https://github.com/Myles-Math-Research/floating-hexagon-period/tree/v1.0.0) and mark changes. See [scope and third-party notices](NOTICE.md).
