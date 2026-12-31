import Classification
import PhaseRanges

/-! Internal verification against the original representations and the two proved constants.
The counterexamples are actual consequences, not typecheck failures. -/
open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section
namespace FloatingHexagon.PhaseAudit

theorem endpoints :
    Tendsto (fun h => period h + edgeTurn h) (𝓝[>] 0) (𝓝 (4 * π)) ∧
    Tendsto (fun h => period h + edgeTurn h) (𝓝[<] topEnergy) (𝓝 (2 * π)) ∧
    Tendsto PhaseSum.extension atTop (𝓝 π) ∧
    Tendsto edgeTurn (𝓝[>] 0) atBot ∧
    Tendsto edgeTurn (𝓝[<] topEnergy) (𝓝 (criticalPeriod / 2)) :=
  ⟨PhaseSum.low_limit original_representation original_turn left_value right_value,
    PhaseSum.high_limit original_representation original_turn left_value right_value,
    PhaseSum.infinity left_value right_value,
    PhaseSum.edge_low original_representation original_turn left_value right_value,
    PhaseSum.edge_high original_representation original_turn left_value right_value⟩

theorem images :
    (fun h => period h + edgeTurn h) '' Ioo 0 topEnergy = Ioo (2 * π) (4 * π) ∧
    edgeTurn '' Ioo 0 topEnergy = Iio (2 * π / 3) ∧
    (∃! h, h ∈ Ioo 0 topEnergy ∧ edgeTurn h = 0) :=
  ⟨PhaseSum.sum_image original_representation original_turn left_value right_value,
    PhaseSum.edge_image original_representation original_turn left_value right_value,
    PhaseSum.edge_zero_unique original_representation original_turn left_value right_value⟩

theorem physical_not_stieltjes :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 < (-1 : ℝ)^n * iteratedDeriv n (fun x => period x + (-1) * edgeTurn x) h) ∧
    ¬ HasKernel topEnergy (fun x => period x + (-1) * edgeTurn x) := by
  rw [strict_cm_range, stieltjes_range]
  norm_num [mem_Icc]

theorem positive_orders_not_cm :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 < (-1 : ℝ)^(n+1) * iteratedDeriv (n+1) (fun x => period x + (-3) * edgeTurn x) h) ∧
    ∃ h ∈ Ioo 0 topEnergy, period h + (-3) * edgeTurn h < 0 := by
  rw [PhaseSum.orders_iff original_representation original_turn left_value right_value]
  refine ⟨by norm_num, ?_⟩
  by_contra! hc
  have ha := PhaseSum.coeff_necessary original_representation original_turn left_value right_value
    (a := -3) hc
  norm_num [mem_Icc] at ha

theorem excess_one_fails :
    (∃ h ∈ Ioo 0 topEnergy, period h + 2 * edgeTurn h < 0) ∧
    ¬ (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 < (-1 : ℝ)^(n+1) * iteratedDeriv (n+1) (fun x => period x + 2 * edgeTurn x) h) := by
  rw [PhaseSum.orders_iff original_representation original_turn left_value right_value]
  refine ⟨?_, by norm_num⟩
  by_contra! hc
  have ha := PhaseSum.coeff_necessary original_representation original_turn left_value right_value
    (a := 2) hc
  norm_num [mem_Icc] at ha

end FloatingHexagon.PhaseAudit
