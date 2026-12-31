# Verification guide

[Paper](paper.pdf) · [English overview](README.md) · [中文简介](README.zh.md) · [Single Lean entry point](formal/Verify.lean)

Run the commands below from the root of an unpacked copy, without Python optimization flags. The three numerical checks are separate from Lean.

## Quick checks

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/exact_period.py
python3 -B checks/check-ibp.py
~~~

The manifest covers all distributed files except itself, with LF text except for the frozen [PeriodClaim.lean](formal/PeriodClaim.lean), whose original mixed line endings are preserved byte for byte. The two scripts use only Python 3.10+ and its standard library.

* [exact_period.py](checks/exact_period.py) isolates the turning points of the quartic with rational intervals and bounds a cosine expansion. A second route uses the beta moments. Both use rational bounds on pi. The analytic error estimates are in Section 8 of the paper. Expect the output in [exact_period.txt](evidence/exact_period.txt), including rejection of four alternative scalings or weights.
* [check-ibp.py](checks/check-ibp.py) checks the cleared integration-by-parts polynomial on a grid and 91 rational Taylor coefficients. It also tests a reversed turn sign and reversed beta parameters. See [check-ibp.txt](evidence/check-ibp.txt). The finite check serves as a diagnostic. The general identity is proved in Lean.

For a floating-point cross-check, the reference run used CPython 3.13.7, NumPy 2.3.2 and SciPy 1.16.2. In an environment with these packages run

~~~sh
python3 -B checks/original_flow.py
~~~

[original_flow.py](checks/original_flow.py) integrates the arclength equations with DOP853. Its two successive section crossings have the same orientation. It compares the period and turn against Gauss–Jacobi quadrature and the tail integral, checks return of the labelled shape and energy drift, and tests the derivative identity. The five energies include the edge of the geometric interval and a case with negative turn. The acceptance threshold for the displayed residuals is $2\cdot10^{-10}$. Last digits may vary. Compare with [original_flow.txt](evidence/original_flow.txt).

## Full Lean check

Use a trusted installation of [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) including Lake and `leanchecker`, Git, Python 3.10+ and a prepared Git checkout of [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The exact versions of all nine packages, the Lean commit and the three fixed statement hashes are in [versions.json](checks/versions.json). Use the package revisions in that checkout's [manifest](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lake-manifest.json). Keep package sources under `.lake/packages/<name>` inside Mathlib or as siblings of its checkout.

Use normal Mathlib build artifacts for those versions. For a separate clean Mathlib checkout with the locked dependencies, one way to populate only the cache needed here is to run the following in Bash. Set `MATHLIB` to the absolute path of that checkout. Skip this step for an already populated environment.

~~~sh
mapfile -t modules < <(awk '/^import Mathlib\./ {sub(/\r$/, "", $2); print $2}' formal/*.lean | sort -u)
(cd "$MATHLIB" && lake exe cache get "${modules[@]}")
~~~

Run the verification itself with

~~~sh
python3 -B -u checks/verify.py --mathlib "$MATHLIB"
~~~

The verifier also accepts `--cache /absolute/path/to/objects` when compiled files live separately. That directory mirrors the Mathlib root, with `.lake/build/lib/lean/Mathlib` and `.lake/packages/<name>/.lake/build/lib/lean` for imported packages. The reference run used this option with a prebuilt dependency subset on Linux x86-64, Python 3.10.12, Git 2.34.1 and the pinned Lean toolchain. The verifier itself does not fetch or rebuild dependencies. Sources and compiled dependencies must match. A Git HEAD check does not authenticate working trees or compiled objects.

A complete run ends with `PASS: compiled and replayed 46 modules`. See the [reference log](evidence/lean.txt). The [driver](checks/verify.py) does the following.

1. Check versions and the fixed question hashes. Determine the local import graph from [Verify.lean](formal/Verify.lean). All 46 modules must be reachable. A source scan checks for selected proof escapes and unsupported constructs.
2. Compile all local sources in a new empty temporary directory, one at a time, with `-j1 -DautoImplicit=false -DwarningAsError=true`. No pre-existing project object can satisfy a local import.
3. Require the 35 named axiom reports at the entry point to contain exactly `propext`, `Classical.choice` and `Quot.sound`.
4. Check that the [ten deliberately ill-typed substitutions](checks/rejections.lean.in) fail with type mismatches on precisely the marked lines. Examples include replacing a strict sign with a weak one, proving just one moment, restricting the energy, squaring the argument, halving the return time, reversing the turn sign, retaining a conditional premise, or dropping winding. These check statement sensitivity. They are separate from the mathematical counterexamples below.
5. Run the matching Lean distribution's `leanchecker -v` on every local module in batches of at most five, checking each module name in the replay reports. This replays declarations against imported environments with Lean's own kernel. It trusts the toolchain and dependency objects. There is no independent kernel implementation or full Mathlib rebuild here. The development option `--compile-only` omits this step and does not constitute a full pass.

## From the paper to Lean

All names below are in `FloatingHexagon`. [Challenge.lean](formal/Challenge.lean) fixes the energy, velocities, time, two-branch period integral, turn integral and question. It imports the [beta definitions](formal/Basic.lean) and [analytic target](formal/PeriodClaim.lean). The entry point proves `period_and_phase : Claim` with no assumption that either integral equals its proposed kernel.

| Paper result | What to inspect |
| --- | --- |
| Original question and full interval | `original_question` on $1+\sqrt2<h<M$, `original_shape` and `original_representation` on $0<h<M$ in [Identification](formal/Identification.lean) |
| Least period and clock | `full_orbit`, `projected_return`, [global ODE solutions](formal/GlobalOrbit.lean), [two traversals](formal/Orbit.lean) and [projection](formal/Projection.lean) |
| Two triangle laws | `two_triangle_laws` in [Verify](formal/Verify.lean) combines [normalized triple integrals](formal/TriangleIID.lean), [gap identities](formal/TriangleLaw.lean), [slicing](formal/Slices.lean) and [moments](formal/Moments.lean) |
| Pointwise kernel and tail | [change of density](formal/KernelTransform.lean), [even moments](formal/MomentUnique.lean), [right averages](formal/RightRecovery.lean), [tail moments](formal/TailMoment.lean), `original_turn` |
| Strict inequalities | `turn_comparison`, `frequency_signs`, [reciprocal derivatives](formal/PeriodReciprocal.lean), [sharp comparison](formal/Sharp.lean), `geometric_period` |
| Sign and extension ranges | `sum_kernel`, `positive_orders_range`, `cm_range`, `strict_cm_range`, `stieltjes_range`, [kernel uniqueness](formal/KernelUnique.lean), [classification](formal/Classification.lean), [endpoints and examples](formal/PhaseAudit.lean) |
| Real half-turn and circle | `original_closure`, `sixth_chord_circle`, `one_sided_circle`, [angles](formal/Hexagon.lean), [tangent data](formal/Boundary.lean), [one-sided data](formal/Corners.lean), [geometric examples](formal/GeometryControls.lean) |

The turn is a real lift. Replacing the half-turn by a congruence would allow five copies of $3\pi/5$. With the total turn omitted, a unit circle traversed three times has sixth-step chords of length 2. Lean checks these obstructions as well as the positive radius-2 example. It also distinguishes the three coefficient conditions using $\lambda=-3,-1,2$.

## Boundaries of the check

- The regular interval is open. The period at the stationary centre is assigned its limiting value. For the turn, the displayed upper endpoint is a left limit only. Empty integral conventions at the centre do not encode a completed orbit.
- The compact Stieltjes definition is equation (8) of the paper. The conversion to the standard noncompact representation is explained there. The analytic extension does not assert a physical orbit above the maximum energy.
- The triple-integral identities use continuous tests on the real line. Tests on the compact interval extend by constant endpoint values. Interpretation as a conditional expectation is external.
- The geometric proof takes a periodic unit-speed curve with total tangent turn $2\pi$ and the constant chord. It accepts a nondecreasing continuous tangent lift or the specified one-sided tangent and support data. It proves the circular parametrization. Constructing these data for abstract convex bodies and the hydrostatic equivalence cited in [AKZ, Theorem 2](https://arxiv.org/pdf/2604.10330v1#page=2) lie outside Lean. The latter is used only in its strictly convex, regular $C^1$ setting.
- The Lean checks do not certify the literature comparison, priority, the text, the figure or the numerical programs. See [manuscript rebuild instructions](manuscript/BUILD.md).
