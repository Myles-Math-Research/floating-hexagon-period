import Turning
import Flow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Geometric energy interval for the AKZ hexagon

For a labelled carousel satisfying the central symmetry conclusion of AKZ,
the energy bounds follow by looking at a global minimum of the third angle.
-/

noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon

theorem closure_of_phase (shape : PeriodShape period topEnergy criticalPeriod)
    (hc : ContinuousOn period (Ioc 0 topEnergy)) (hphase : TurnClaim) :
    ClosureClaim := by
  intro h hh
  have htop : period topEnergy = criticalPeriod := by simp [period]
  have hb := geometric_phase_bounds (T := period) (Δ := edgeTurn) shape hc htop hphase hh
  exact ⟨hb.1, hb.2, half_turn_impossible hb⟩

private theorem constant_from_zero {f : ℝ → ℝ} (hd : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := by
  have h : (∫ _x in (0 : ℝ)..t, (0 : ℝ)) = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) intervalIntegrable_const
  apply sub_eq_zero.mp
  simpa using h.symm

private theorem global_max_of_periodic {f : ℝ → ℝ} {p : ℝ}
    (hc : Continuous f) (hp : 0 < p) (hper : Function.Periodic f p) :
    ∃ t, ∀ s, f s ≤ f t := by
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hp.le) hc.continuousOn
  refine ⟨t, ?_⟩
  intro s
  let k : ℤ := ⌊s / p⌋
  have h₁ : (k : ℝ) * p ≤ s := (le_div_iff₀ hp).mp (Int.floor_le _)
  have h₂ : s < ((k : ℝ) + 1) * p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  rw [← hper.sub_int_mul_eq k (x := s)]
  exact ht (show s - k * p ∈ Icc (0 : ℝ) p from ⟨by linarith, by linarith⟩)

theorem roof_three_quarters : roof (3 * π / 4) = 1 + √2 := by
  unfold roof
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem roof_geometric_interval {a : ℝ} (ha : a ∈ Ioo apex (3 * π / 4)) :
    roof a ∈ Ioo (1 + √2) topEnergy := by
  have hq : 3 * π / 4 < π := by linarith [Real.pi_pos]
  have hmem : a ∈ Icc apex π := ⟨ha.1.le, (ha.2.trans hq).le⟩
  rw [← roof_three_quarters, ← roof_apex]
  exact ⟨roof_falling hmem ⟨ha.1.le.trans ha.2.le, hq.le⟩ ha.2,
    roof_falling ⟨le_rfl, apex_lt.le⟩ hmem ha.1⟩

theorem flow_energy_at {x y : ℝ → ℝ}
    (dx : ∀ t, HasDerivAt x (vx (x t) (y t)) t)
    (dy : ∀ t, HasDerivAt y (vy (x t) (y t)) t) (t : ℝ) :
    energy (x t) (y t) = energy (x 0) (y 0) := by
  refine constant_from_zero (f := fun s => energy (x s) (y s)) ?_ t
  intro s
  have hx := dx s
  have hy := dy s
  unfold vx at hx
  unfold vy at hy
  unfold energy
  convert! (hx.sin.fun_add hy.sin).fun_sub (hx.fun_add hy).sin using 1
  ring

namespace ChordData
variable {P : ℝ} {X Y τ θ : ℝ → ℝ} (c : ChordData P X Y τ θ)
include c

theorem energy_invariant (t : ℝ) :
    energy (turnX P θ t) (turnY P θ t) = energy (turnX P θ 0) (turnY P θ 0) :=
  flow_energy_at (fun s => (c.flow s).2.1) (fun s => (c.flow s).2.2) t

/-- Every cyclic permutation occurs along the original trajectory. -/
theorem cyclic_sum (s : ℝ) :
    turnX P θ (s + P / 6) + turnY P θ (s + P / 6) = 2 * π - turnX P θ s ∧
    turnX P θ (s + P / 3) + turnY P θ (s + P / 3) = 2 * π - turnY P θ s := by
  unfold turnX turnY
  rw [show s + P / 6 + P / 3 = s + P / 2 by ring,
    show s + P / 6 + P / 6 = s + P / 3 by ring,
    show s + P / 3 + P / 3 = s + P / 6 + P / 2 by ring,
    show s + P / 3 + P / 6 = s + P / 2 by ring,
    c.direction_half, c.direction_half]
  constructor <;> ring

/-- At the largest half-sum the two other angles agree. Nonregularity
makes this a strict excursion past the value at the regular hexagon. -/
theorem geometric_range
    (hn : ¬ ∀ t, turnX P θ t = apex ∧ turnY P θ t = apex) :
    energy (turnX P θ 0) (turnY P θ 0) ∈ Ioo (1 + √2) topEnergy := by
  let f := fun t => turnX P θ t + turnY P θ t
  have hd (t : ℝ) : HasDerivAt f (cos (turnX P θ t) - cos (turnY P θ t)) t := by
    obtain ⟨_, hx, hy⟩ := c.flow t
    convert! hx.fun_add hy using 1
    ring
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hp : Function.Periodic f (P / 2) := c.shape_half.comp (fun z => z.1 + z.2)
  obtain ⟨t, ht⟩ := global_max_of_periodic hf (half_pos c.pos) hp
  have hhi : 4 * π / 3 < f t := by
    by_contra he
    apply hn
    intro s
    have h₁ := ht s
    have h₂ := ht (s + P / 6)
    have h₃ := ht (s + P / 3)
    unfold f at *
    rw [(c.cyclic_sum s).1] at h₂
    rw [(c.cyclic_sum s).2] at h₃
    unfold apex
    constructor <;> linarith
  have hmax : IsLocalMax f t := Filter.Eventually.of_forall ht
  have hz := hmax.hasDerivAt_eq_zero (hd t)
  obtain ⟨h₁,h₂,h₃⟩ := c.shape_region t
  have he : turnX P θ t = turnY P θ t := by
    exact Real.strictAntiOn_cos.injOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (sub_eq_zero.mp hz)
  have hr : turnX P θ t ∈ Ioo apex (3 * π / 4) := by
    unfold f at hhi
    unfold apex
    exact ⟨by linarith, by linarith⟩
  rw [← c.energy_invariant t, ← he]
  have eq : energy (turnX P θ t) (turnX P θ t) = roof (turnX P θ t) := by
    unfold energy roof
    rw [Real.sin_add]
    ring
  rw [eq]
  exact roof_geometric_interval hr

/-- At the constant shape, the boundary has the explicit circular parametrization. -/
theorem regular_circle (hr : ∀ t, turnX P θ t = apex ∧ turnY P θ t = apex) :
    ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
      Y t = b - 2 * cos (t / 2 + δ) := by
  have hvel (t : ℝ) : HasDerivAt θ (1 / 2) t := by
    have hd := (c.flow t).1
    rw [(hr t).1, (hr t).2, show apex + apex = 2 * π - apex by unfold apex; ring,
      Real.cos_two_pi_sub, apex_cos] at hd
    convert! hd using 1
    ring
  have hlin (t : ℝ) : θ t - t / 2 = θ 0 - 0 / 2 := by
    apply constant_from_zero (f := fun s => θ s - s / 2)
    intro s
    convert! (hvel s).fun_sub ((hasDerivAt_id' s).div_const 2) using 1
    ring
  let δ := θ 0 - π / 6
  have ht (t : ℝ) : τ t = t / 2 + δ := by
    have ha := (c.angles t).1
    rw [(hr t).1, (hr t).2] at ha
    unfold apex at ha
    unfold δ
    linarith [hlin t]
  have hX (s : ℝ) : HasDerivAt (fun t => X t - 2 * sin (t / 2 + δ)) 0 s := by
    have hx := c.velX s
    rw [ht] at hx
    convert! hx.fun_sub ((((hasDerivAt_id' s).div_const 2).add_const δ).sin.const_mul 2)
      using 1
    ring
  have hY (s : ℝ) : HasDerivAt (fun t => Y t + 2 * cos (t / 2 + δ)) 0 s := by
    have hy := c.velY s
    rw [ht] at hy
    convert! hy.fun_add ((((hasDerivAt_id' s).div_const 2).add_const δ).cos.const_mul 2)
      using 1
    ring
  refine ⟨X 0 - 2 * sin (0 / 2 + δ), Y 0 + 2 * cos (0 / 2 + δ), δ, ?_⟩
  intro t
  exact ⟨by linarith [constant_from_zero hX t], by linarith [constant_from_zero hY t]⟩

end ChordData

/-- Interface to the time quadrature. It uses the original ODE, the actual
least period, and the real turn of the first edge on a single traversal. -/
def GeometricQuadrature : Prop :=
  ∀ (x y : ℝ → ℝ) (h : ℝ), h ∈ Ioo (1 + √2) topEnergy →
    (∀ t, π / 2 < x t ∧ π / 2 < y t ∧ x t + y t < 3 * π / 2) →
    (∀ t, HasDerivAt x (vx (x t) (y t)) t) →
    (∀ t, HasDerivAt y (vy (x t) (y t)) t) →
    (∀ t, energy (x t) (y t) = h) →
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t => (x t, y t)) p} (period h) ∧
      edgeTurn h = ∫ t in 0..period h, -cos (x t + y t)

/-- All remaining geometric conclusions follow from the global phase bounds
and the explicit orbit quadrature. -/
theorem ChordData.circle_of_closure {P : ℝ} {X Y τ θ : ℝ → ℝ}
    (c : ChordData P X Y τ θ) (hclose : ClosureClaim) (hq : GeometricQuadrature) :
    ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
      Y t = b - 2 * cos (t / 2 + δ) := by
  apply c.regular_circle
  by_contra hn
  have hh := c.geometric_range hn
  obtain ⟨hp, he⟩ := hq (turnX P θ) (turnY P θ) _ hh c.shape_region
    (fun t => (c.flow t).2.1) (fun t => (c.flow t).2.2) c.energy_invariant
  obtain ⟨j, hj⟩ := c.real_closure hp
  have hper : Function.Periodic (fun t => (turnX P θ t, turnY P θ t))
      (period (energy (turnX P θ 0) (turnY P θ 0))) := hp.1.2
  rw [labelled_turn_eq hper (fun t => (c.flow t).2.1) (fun t => (c.flow t).2.2), ← he] at hj
  exact (hclose _ hh).2.2 j hj

end FloatingHexagon
