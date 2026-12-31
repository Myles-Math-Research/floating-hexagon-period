import Identification
import BlendConstants
import PhaseMeasure
import PhaseCombination
import KernelCone

/-! The physical interval and the full positive ray give different ranges
for the coefficient of the lifted angle. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace FloatingHexagon

theorem left_value : PhaseSum.LeftValue := blend_left_constant
theorem right_value : PhaseSum.RightValue := blend_right_constant

theorem sum_kernel (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    period h + edgeTurn h = π + 3 * criticalPeriod *
      ∫ p : ℝ × ℝ, ((1-p.1)*(1-p.2) / blend p.1 p.2) *
        (1 - (1-h/topEnergy)*blend p.1 p.2)⁻¹ ∂betaLaw.prod betaLaw :=
  PhaseSum.formula original_representation original_turn left_value right_value h hh

theorem on_ray_period : RayKernel topEnergy (mix mixLaw topEnergy criticalPeriod) :=
  ⟨PhaseSum.periodLaw, PhaseSum.period_finite, PhaseSum.period_support, PhaseSum.period_repr⟩

theorem on_ray_sum : RayKernel topEnergy PhaseSum.extension :=
  ⟨PhaseSum.sumLaw, PhaseSum.sum_finite left_value, PhaseSum.sum_support left_value,
    PhaseSum.sum_repr left_value⟩

theorem stieltjes_range (a : ℝ) :
    HasKernel topEnergy (fun h => period h + a * edgeTurn h) ↔ a ∈ Icc (0:ℝ) 1 := by
  have e (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
      period h + a * edgeTurn h =
      (1-a)*mix mixLaw topEnergy criticalPeriod h + a*PhaseSum.extension h := by
    rw [← PhaseSum.formula original_representation original_turn left_value right_value h hh,
      ← original_representation.2.2 h hh]
    ring
  constructor
  · intro ht
    refine ⟨RayKernel.lower_coefficient top_pos on_ray_period on_ray_sum ht
      PhaseSum.period_infinity (PhaseSum.infinity left_value right_value) pi_pos e, ?_⟩
    obtain ⟨F,hF,eF⟩ := RayKernel.of_local ht
    exact (PhaseSum.coeff_necessary original_representation original_turn left_value right_value
      (a := a) (fun h hh => (eF h hh).symm ▸ hF.nonnegative top_pos hh.1)).2
  · intro ha
    exact ((on_ray_period.scale (sub_nonneg.mpr ha.2)).plus
      (on_ray_sum.scale ha.1) top_pos).restrict_eq e

theorem strict_cm_range (a : ℝ) :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 < (-1 : ℝ)^n * iteratedDeriv n (fun x => period x + a * edgeTurn x) h) ↔
        a ∈ Icc (-2 : ℝ) 1 :=
  PhaseSum.complete_iff original_representation original_turn left_value right_value a

theorem cm_range (a : ℝ) :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 ≤ (-1 : ℝ)^n * iteratedDeriv n (fun x => period x + a * edgeTurn x) h) ↔
        a ∈ Icc (-2 : ℝ) 1 :=
  PhaseSum.nonneg_iff original_representation original_turn left_value right_value a

end FloatingHexagon
