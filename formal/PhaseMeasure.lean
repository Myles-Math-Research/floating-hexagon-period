import PhaseKernel

/-! Concrete finite positive measures on [0,1] for the two endpoint kernels.
The mass π at zero belongs to the sum, whereas the period measure lives
strictly inside (0,1). -/

open MeasureTheory Set Filter Real
open scoped Topology NNReal

noncomputable section
namespace FloatingHexagon.PhaseSum

private def C : ℝ≥0 := ⟨criticalPeriod, by unfold criticalPeriod; positivity⟩
private def D : ℝ≥0 := ⟨3 * criticalPeriod, by unfold criticalPeriod; positivity⟩
private def E : ℝ≥0 := ⟨π, pi_pos.le⟩
private def density (p : ℝ × ℝ) := ENNReal.ofReal (left p)
private def mass : Measure ℝ := (law.withDensity density).map B

def periodLaw : Measure ℝ := C • mixLaw
def sumLaw : Measure ℝ := E • Measure.dirac 0 + D • mass

theorem period_finite : IsFiniteMeasure periodLaw := by unfold periodLaw; infer_instance

theorem period_support : ∀ᵐ b ∂periodLaw, b ∈ Icc (0 : ℝ) 1 :=
  Measure.ae_smul_measure (mixLaw_spec.support.mono fun _ hb => ⟨hb.1.le, hb.2.le⟩) C

theorem period_repr (h : ℝ) (_hh : 0 < h) :
    mix mixLaw topEnergy criticalPeriod h =
      ∫ b, (1 - (1 - h / topEnergy) * b)⁻¹ ∂periodLaw := by
  rw [periodLaw, integral_smul_nnreal_measure]
  rfl

private theorem mass_finite (hl : LeftValue) : IsFiniteMeasure mass := by
  have hi : Integrable left law := Integrable.of_integral_ne_zero
    (ne_of_eq_of_ne hl (by norm_num))
  have hn : 0 ≤ᵐ[law] left := support.mono fun _ hp => (div_pos hp.2.1 hp.1.1).le
  have : IsFiniteMeasure (law.withDensity density) :=
    isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal hn).mp hi.2).ne
  unfold mass
  infer_instance

theorem sum_finite (hl : LeftValue) : IsFiniteMeasure sumLaw := by
  have := mass_finite hl
  unfold sumLaw
  infer_instance

private theorem density_meas : Measurable density := by
  have hm : Measurable left := by unfold left L B blend; fun_prop
  exact hm.ennreal_ofReal

private theorem mass_support : ∀ᵐ b ∂mass, b ∈ Icc (0 : ℝ) 1 := by
  rw [mass, ae_map_iff (show Measurable B from blend_meas).aemeasurable
    (show MeasurableSet {b : ℝ | b ∈ Icc 0 1} from measurableSet_Icc),
    ae_withDensity_iff density_meas]
  exact support.mono (fun _ hp _ => ⟨hp.1.1.le, hp.1.2.le⟩)

theorem sum_support (_hl : LeftValue) : ∀ᵐ b ∂sumLaw, b ∈ Icc (0 : ℝ) 1 := by
  rw [sumLaw, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ E, Measure.ae_smul_measure mass_support D⟩
  simp [ae_dirac_eq]

private theorem mass_integral (h : ℝ) :
    (∫ b, (1 - (1 - h / topEnergy) * b)⁻¹ ∂mass) = ∫ p, atom h p ∂law := by
  have hm : Measurable (fun b : ℝ => (1 - (1 - h / topEnergy) * b)⁻¹) := by fun_prop
  rw [mass, integral_map (show Measurable B from blend_meas).aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul density_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [support] with p hp
  rw [smul_eq_mul, density, ENNReal.toReal_ofReal
    (show 0 ≤ left p from (div_pos hp.2.1 hp.1.1).le)]
  rfl

private theorem mass_integrable (hl : LeftValue) {h : ℝ} (hh : 0 < h) :
    Integrable (fun b : ℝ => (1 - (1 - h / topEnergy) * b)⁻¹) mass := by
  have := mass_finite hl
  have hm : Measurable (fun b : ℝ => (1 - (1 - h / topEnergy) * b)⁻¹) := by fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable (min 1 (h / topEnergy))⁻¹
  filter_upwards [mass_support] with b hb
  have he := lt_min one_pos (div_pos hh top_pos)
  have hd : min 1 (h / topEnergy) ≤ 1 - (1 - h / topEnergy) * b := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (h / topEnergy))
      (sub_nonneg.mpr hb.2), mul_le_mul_of_nonneg_right (min_le_right 1 (h / topEnergy)) hb.1]
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (he.trans_le hd))]
  exact inv_anti₀ he hd

theorem sum_repr (hl : LeftValue) (h : ℝ) (hh : 0 < h) :
    extension h = ∫ b, (1 - (1 - h / topEnergy) * b)⁻¹ ∂sumLaw := by
  have hi : Integrable (fun b : ℝ => (1 - (1 - h / topEnergy) * b)⁻¹)
      (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  rw [sumLaw, integral_add_measure (hi.smul_measure_nnreal (c := E))
    ((mass_integrable hl hh).smul_measure_nnreal (c := D)),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, mass_integral]
  change extension h = π * (1 - (1 - h / topEnergy) * 0)⁻¹ +
    3 * criticalPeriod * ∫ p, atom h p ∂law
  simp [extension]

theorem period_infinity : Tendsto (mix mixLaw topEnergy criticalPeriod) atTop (𝓝 0) := by
  have he : Tendsto (fun h => ∫ b, (1 - (1 - h / topEnergy) * b)⁻¹ ∂mixLaw)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂mixLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (h b : ℝ) => (1 - (1 - h / topEnergy) * b)⁻¹)
      (f := fun _ => 0) (fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun x =>
        (show Measurable (fun b : ℝ => (1 - (1 - x / topEnergy) * b)⁻¹) by
          fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop topEnergy] with h hh
      filter_upwards [mixLaw_spec.support] with b hb
      have hd : 1 ≤ 1 - (1 - h / topEnergy) * b := by
        linarith only [mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ((one_le_div top_pos).mpr hh)) hb.1.le]
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (one_pos.trans_le hd))]
      simpa using inv_anti₀ one_pos hd
    · filter_upwards [mixLaw_spec.support] with b hb
      apply tendsto_inv_atTop_zero.comp
      apply tendsto_atTop.2
      intro t
      filter_upwards [eventually_ge_atTop (t / (b / topEnergy))] with h hh
      change t ≤ 1 - (1 - h / topEnergy) * b
      rw [show 1 - (1 - h / topEnergy) * b = 1 - b + h * (b / topEnergy) by ring]
      exact ((div_le_iff₀ (div_pos hb.1 top_pos)).mp hh).trans
        (le_add_of_nonneg_left (sub_nonneg.mpr hb.2.le))
  unfold mix
  simpa using he.const_mul criticalPeriod

end FloatingHexagon.PhaseSum
