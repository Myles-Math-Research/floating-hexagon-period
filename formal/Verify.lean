import Projection
import GeometryControls
import TriangleIID
import PhaseAudit
import Sharp
import PeriodReciprocal

/-! The verification entry point. The fixed question is in Challenge.lean.
All conclusions below refer to the geometric integral and the original time. -/

open MeasureTheory Set Real Filter
noncomputable section
namespace FloatingHexagon

theorem period_and_phase : Claim := original_claim

theorem full_orbit (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    ∃ x y : ℝ → ℝ, PositiveOrbit h x y ∧
      (∀ u v, (0 < u ∧ 0 < v ∧ u + v < 2 * π ∧ energy u v = h) ↔
        ∃ t, x t = u ∧ y t = v) ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t => (x t, y t)) p} (period h) ∧
      edgeTurn h = ∫ t in 0..period h, -cos (x t + y t) :=
  one_orbit_per_level original_shape h hh

theorem projected_return {h : ℝ} {x y : ℝ → ℝ} (γ : PositiveOrbit h x y) :
    IsLeast {R : ℝ | 0 < R ∧ Function.Periodic (fun t => (x t + y t) / 2) R}
      (period h) := least_projected_period γ original_shape

theorem two_triangle_laws (f : ℝ → ℝ) (hf : Continuous f) :
    circleTripleMean (fun t x y => f (triangleArea2 t x y)) =
      (∫ h, f h * period h ∂enVol) / (2 * π ^ 2) ∧
    circleTripleMean (fun t x y => -(cos t * cos y + sin t * sin y) *
      f (triangleArea2 t x y)) = (∫ h, f h * edgeTurn h ∂enVol) / (2 * π ^ 2) := by
  refine ⟨triangle_iid_period hf, ?_⟩
  simpa only [triangleWeight_dot] using triangle_iid_turn hf

theorem turn_comparison (n : ℕ) (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv (n + 1) edgeTurn h ∧
      (-1 : ℝ) ^ n * iteratedDeriv (n + 1) edgeTurn h <
        (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) period h :=
  compare_all original_representation original_turn n h hh

theorem frequency_signs (n : ℕ) (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    0 < (-1 : ℝ)^n * iteratedDeriv (n+1) (fun x => 2*π / period x) h :=
  original_representation.frequency_alternating n h hh

theorem sixth_chord_circle {P : ℝ} {X Y τ : ℝ → ℝ} (c : SixthChord P X Y τ) :
    ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
      Y t = b - 2 * cos (t / 2 + δ) :=
  circle_of_constant_chord c original_shape original_representation.continuous_Ioc original_turn

theorem one_sided_circle {P : ℝ} {X Y L R : ℝ → ℝ} (c : ConvexSixthChord P X Y L R) :
    ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
      Y t = b - 2 * cos (t / 2 + δ) :=
  circle_of_convex_chord c original_shape original_representation.continuous_Ioc original_turn

theorem positive_orders_range (a : ℝ) :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 < (-1 : ℝ) ^ (n+1) * iteratedDeriv (n+1) (fun x => period x + a*edgeTurn x) h)
        ↔ a ≤ 1 :=
  PhaseSum.orders_iff original_representation original_turn left_value right_value a

theorem geometric_period (h : ℝ) (hh : h ∈ Ioo (1+√2) topEnergy) :
    criticalPeriod < period h ∧ period h < 4.36201 :=
  original_representation.period_bound h hh

#print axioms FloatingHexagon.period_and_phase
#print axioms FloatingHexagon.original_question
#print axioms FloatingHexagon.original_shape
#print axioms FloatingHexagon.original_representation
#print axioms FloatingHexagon.original_moments
#print axioms FloatingHexagon.original_turn
#print axioms FloatingHexagon.original_closure
#print axioms FloatingHexagon.full_orbit
#print axioms FloatingHexagon.projected_return
#print axioms FloatingHexagon.two_triangle_laws
#print axioms FloatingHexagon.triangle_iid_moment
#print axioms FloatingHexagon.geometric_period
#print axioms FloatingHexagon.turn_comparison
#print axioms FloatingHexagon.sharp_turn_comparison
#print axioms FloatingHexagon.frequency_signs
#print axioms FloatingHexagon.sum_kernel
#print axioms FloatingHexagon.on_ray_period
#print axioms FloatingHexagon.on_ray_sum
#print axioms FloatingHexagon.kernel_measure_unique
#print axioms FloatingHexagon.PhaseAudit.endpoints
#print axioms FloatingHexagon.PhaseAudit.images
#print axioms FloatingHexagon.positive_orders_range
#print axioms FloatingHexagon.strict_cm_range
#print axioms FloatingHexagon.cm_range
#print axioms FloatingHexagon.stieltjes_range
#print axioms FloatingHexagon.sixth_chord_circle
#print axioms FloatingHexagon.one_sided_circle
#print axioms FloatingHexagon.disk_satisfies_convex_chord
#print axioms FloatingHexagon.modular_winding_fails
#print axioms FloatingHexagon.weak_lower_bound_fails
#print axioms FloatingHexagon.turn_is_only_omission
#print axioms FloatingHexagon.dropping_total_turn_fails
#print axioms FloatingHexagon.PhaseAudit.physical_not_stieltjes
#print axioms FloatingHexagon.PhaseAudit.positive_orders_not_cm
#print axioms FloatingHexagon.PhaseAudit.excess_one_fails

end FloatingHexagon
