import Flow
import PeriodSigns
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A direct lower bound at the zero-energy edge of the positive cell. -/

open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
namespace FloatingHexagon

theorem period_log_lower (rep : Representation) {ε h : ℝ}
    (hε : ε ∈ Ioo 0 (π / 2)) (hh : h ∈ Ioo 0 (roof ε)) :
    2 * (log (π / 2) - log ε) ≤ period h := by
  have hπ : π / 2 < π := half_lt_self pi_pos
  have hε' : ε ∈ Icc 0 π := ⟨hε.1.le, (hε.2.trans hπ).le⟩
  have ht : h ∈ Ioo 0 topEnergy := ⟨hh.1, hh.2.trans_le (roof_le_top hε')⟩
  have hs : Ioc ε (π / 2) ⊆ arc h := by
    intro x hx
    have hap : π / 2 < apex := by unfold apex; linarith [pi_pos]
    have hx0 := hε.1.trans hx.1
    have hxπ := hx.2.trans_lt hπ
    have hr := roof_rising ⟨hε.1.le, (hε.2.trans hap).le⟩
      ⟨hx0.le, hx.2.trans hap.le⟩ hx.1
    exact ⟨hx0, hxπ, (speed_pos_iff hh.1 ⟨hx0.le, hxπ.le⟩).mpr (hh.2.trans hr)⟩
  have hper : period h = 2 * ∫ a in arc h, (√(speedSq h a))⁻¹ := by
    simp [period, ht.2.ne]
  have hi : IntegrableOn (fun a => (√(speedSq h a))⁻¹) (arc h) := by
    by_contra hn
    let : IsProbabilityMeasure mixLaw := rep.1
    have ha : 0 < criticalPeriod := by unfold criticalPeriod; positivity
    have hp : 0 < period h := by
      rw [rep.2.2 h ht]
      exact ha.trans (rep.2.1.mix_bounds top_pos ha ht).1
    rw [hper, integral_undef hn, mul_zero] at hp
    exact lt_irrefl _ hp
  have hj : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc ε (π / 2)) := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc ε (π / 2)) :=
      continuousOn_id.inv₀ (fun _ hx => (hε.1.trans_le hx.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := integral_inv_of_pos hε.1 pi_div_two_pos
  rw [intervalIntegral.integral_of_le hε.2.le, log_div pi_div_two_pos.ne' hε.1.ne'] at he
  rw [hper, ← he]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  calc
    _ ≤ ∫ x in Ioc ε (π / 2), (√(speedSq h x))⁻¹ := by
      apply setIntegral_mono_on hj (hi.mono_set hs) measurableSet_Ioc
      intro x hx
      have ha := hs hx
      have hp := sin_pos_of_pos_of_lt_pi ha.1 ha.2.1
      have hq : speedSq h x ≤ sin x ^ 2 := by
        unfold speedSq
        exact sub_le_self _ (by positivity)
      have hl : √(speedSq h x) ≤ x := by
        apply le_trans (sqrt_le_sqrt hq)
        rw [sqrt_sq hp.le]
        exact sin_le ha.1.le
      exact inv_anti₀ (sqrt_pos_of_pos ha.2.2) hl
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => inv_nonneg.mpr
      (sqrt_nonneg _)) (Eventually.of_forall fun _ hx => hs hx)

theorem period_zero (rep : Representation) : Tendsto period (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun c => ?_
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 (π / 2) := Ioo_mem_nhdsGT pi_div_two_pos
  obtain ⟨ε, hε, hlog⟩ := (he.and (tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (log (π / 2) - c / 2)))).exists
  have hp : 0 < roof ε := by
    have hap : π / 2 < apex := by unfold apex; linarith [pi_pos]
    have hr := roof_rising ⟨le_rfl, apex_pos.le⟩ ⟨hε.1.le, (hε.2.trans hap).le⟩ hε.1
    rwa [show roof 0 = 0 by simp [roof]] at hr
  filter_upwards [Ioo_mem_nhdsGT hp] with h hh
  apply le_trans _ (period_log_lower rep hε hh)
  linarith only [hlog]

end FloatingHexagon
