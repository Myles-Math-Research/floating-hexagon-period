import BetaMoments
import PeriodClaim

/-! The compact mixing law and conversion of the unnormalised double integral. -/
noncomputable section
open MeasureTheory Set Real ProbabilityTheory
namespace FloatingHexagon

instance betaLaw_prob : IsProbabilityMeasure betaLaw :=
  isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 1 / 3)

theorem betaLaw_test (f : ℝ → ℝ) :
    (∫ x in unitI, weight x * f x) = (2 * π / √3) * ∫ x, f x ∂betaLaw := by
  have h := betaIntegral_test (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (0 : ℝ) < 1 / 3) f
  rw [beta_thirds_flip, show (2 : ℝ) / 3 - 1 = -1 / 3 by norm_num,
    show (1 : ℝ) / 3 - 1 = -2 / 3 by norm_num] at h
  exact h

theorem betaLaw_support : ∀ᵐ x ∂betaLaw, 0 < x ∧ x < 1 := by
  have hm : Measurable (betaPDF (2 / 3) (1 / 3)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [betaLaw, betaMeasure, ae_withDensity_iff hm]
  refine ae_of_all _ fun x h => ?_
  by_contra hx
  exact h (by simp [betaPDF, betaPDFReal, hx])

theorem betaLaw_mean : (∫ x, x ∂betaLaw) = 2 / 3 := by
  have h := weight_rec 0
  simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one, pow_one] at h
  rw [weight_integral, betaLaw_test (fun x => x)] at h
  exact mul_left_cancel₀ (by positivity : (2 * π / √3) ≠ 0)
    (h.trans (mul_comm _ _))

theorem betaLaw_second : (∫ x, x ^ 2 ∂betaLaw) = 5 / 9 := by
  have h := weight_rec 1
  simp only [Nat.cast_one, pow_one] at h
  rw [show (1:ℕ) + 1 = 2 by norm_num, betaLaw_test (fun x => x),
      betaLaw_mean, betaLaw_test (fun x => x ^ 2)] at h
  apply mul_left_cancel₀ (by positivity : (2 * π / √3) ≠ 0)
  linarith

theorem blend_range {z w : ℝ} (hz : 0 < z ∧ z < 1) (hw : 0 < w ∧ w < 1) :
    0 < blend z w ∧ blend z w < 1 := by
  have h₁ := sub_pos.mpr hz.2
  have h₂ := sub_pos.mpr hw.2
  constructor
  · exact add_pos (mul_pos hz.1 hw.1) (mul_pos h₁ h₂)
  · unfold blend
    nlinarith [mul_pos hz.1 h₂, mul_pos hw.1 h₁]

theorem blend_meas : Measurable (fun p : ℝ × ℝ => blend p.1 p.2) := by
  unfold blend
  fun_prop

instance mixLaw_prob : IsProbabilityMeasure mixLaw :=
  Measure.isProbabilityMeasure_map blend_meas.aemeasurable

theorem mixLaw_support : ∀ᵐ b ∂mixLaw, 0 < b ∧ b < 1 := by
  rw [mixLaw, ae_map_iff blend_meas.aemeasurable (show MeasurableSet {b : ℝ | 0 < b ∧ b < 1}
    from measurableSet_Ioo)]
  apply (Measure.ae_prod_iff_ae_ae (blend_meas measurableSet_Ioo)).mpr
  filter_upwards [betaLaw_support] with z hz
  filter_upwards [betaLaw_support] with w hw
  exact blend_range hz hw

/-- After centering and rescaling, blending is exactly multiplication. -/
theorem mixLaw_centered (n : ℕ) :
    (∫ b, (2 * b - 1)^n ∂mixLaw) = (∫ z, (2 * z - 1)^n ∂betaLaw)^2 := by
  rw [mixLaw, integral_map blend_meas.aemeasurable
      (show Measurable (fun b : ℝ => (2 * b - 1)^n) by fun_prop).aestronglyMeasurable,
      pow_two, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change (2 * blend p.1 p.2 - 1)^n = (2 * p.1 - 1)^n * (2 * p.2 - 1)^n
  rw [← mul_pow, blend]
  congr 1
  ring

private theorem unit_pow_int {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 < x ∧ x < 1) (n : ℕ) :
    Integrable (fun x => x ^ n) ν := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [hν] with x hx
  change ‖x^n‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)]
  exact pow_le_one₀ hx.1.le hx.2.le

private theorem centered_first {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 < x ∧ x < 1) :
    (∫ x, (2 * x - 1)^1 ∂ν) = 2 * (∫ x, x ∂ν) - 1 := by
  have hx : Integrable (fun x => x) ν := by simpa using unit_pow_int hν 1
  simp only [pow_one]
  rw [integral_sub (hx.const_mul _) (integrable_const _), integral_const_mul]
  simp

private theorem centered_second {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 < x ∧ x < 1) :
    (∫ x, (2 * x - 1)^2 ∂ν) = 4 * (∫ x, x^2 ∂ν) - 4 * (∫ x, x ∂ν) + 1 := by
  have hx : Integrable (fun x => x) ν := by simpa using unit_pow_int hν 1
  have hx2 := unit_pow_int hν 2
  have hpoly : (fun x : ℝ => (2 * x - 1)^2) = (fun x => 4 * x^2 - 4*x + 1) := by
    funext x
    ring
  have hs : Integrable (fun x => 4 * x^2 - 4*x) ν :=
    (hx2.const_mul 4).sub (hx.const_mul 4)
  rw [hpoly, integral_add hs (integrable_const _),
    integral_sub (hx2.const_mul _) (hx.const_mul _), integral_const_mul, integral_const_mul]
  simp

theorem mixLaw_mean : (∫ b, b ∂mixLaw) = 5 / 9 := by
  have h := mixLaw_centered 1
  rw [centered_first mixLaw_support, centered_first betaLaw_support, betaLaw_mean] at h
  linarith

theorem mixLaw_second : (∫ b, b^2 ∂mixLaw) = 31 / 81 := by
  have h := mixLaw_centered 2
  rw [centered_second mixLaw_support, centered_second betaLaw_support,
    betaLaw_mean, betaLaw_second, mixLaw_mean] at h
  linarith

theorem mixLaw_spec : KernelLaw mixLaw :=
  ⟨mixLaw_support, mixLaw_mean, mixLaw_second⟩

theorem rawMix_eq {u : ℝ} (hu : 0 < u) :
    rawMix u = (2 * π / √3)^2 * ∫ b, (1-(1-u)*b)⁻¹ ∂mixLaw := by
  have hm : Measurable (fun b : ℝ => (1 - (1-u)*b)⁻¹) := by fun_prop
  have hi : Integrable (fun b : ℝ => (1 - (1-u)*b)⁻¹) mixLaw := by
    apply Integrable.of_bound hm.aestronglyMeasurable (min 1 u)⁻¹
    filter_upwards [mixLaw_support] with b hb
    change ‖(1-(1-u)*b)⁻¹‖ ≤ (min 1 u)⁻¹
    have hmin : 0 < min 1 u := lt_min one_pos hu
    have hden : min 1 u ≤ 1 - (1-u)*b := by
      rcases le_total 1 u with h|h
      · rw [min_eq_left h]
        nlinarith [hb.1]
      · rw [min_eq_right h]
        nlinarith [hb.2]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hmin hden))]
    simpa only [one_div] using one_div_le_one_div_of_le hmin hden
  have hp := (integrable_map_measure hm.aestronglyMeasurable
    (blend_meas.aemeasurable (μ := betaLaw.prod betaLaw))).mp hi
  change Integrable (fun p : ℝ × ℝ => (1 - (1-u)*blend p.1 p.2)⁻¹)
    (betaLaw.prod betaLaw) at hp
  rw [mixLaw, integral_map blend_meas.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hp, rawMix]
  simp_rw [betaLaw_test, integral_const_mul]
  ring

end FloatingHexagon
