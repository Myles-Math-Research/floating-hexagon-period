import Slices
import RightRecovery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A one-sided majorant at the moving endpoints. We do not assume that
the orbit integral is continuous, or even finite at a given energy. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace FloatingHexagon

theorem density_split {a s : ℝ} (ha : a ∈ Ioo 0 π) (hs : 0 < s) (hr : s ≤ roof a) :
    density s a = 2 / √(floorMag a + s) * (√(roof a - s))⁻¹ := by
  unfold density
  rw [speed_factor, Real.sqrt_div (mul_nonneg (sub_nonneg.mpr hr)
    (add_nonneg (floor_nonneg (Ioo_subset_Icc_self ha)) hs.le)),
    Real.sqrt_mul (sub_nonneg.mpr hr), show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem density_segment {a h b : ℝ} (ha : a ∈ Ioo 0 π) (hh : 0 < h)
    (hb : h ≤ b) (hr : b ≤ roof a) (hi : IntervalIntegrable (fun s => density s a) volume h b) :
    (∫ s in h..b, density s a) ≤ 2 / √(floorMag a + h) *
       (2 * (√(roof a - h) - √(roof a - b))) := by
  have he : -(1 / 2 : ℝ) + 1 = 1/2 := by norm_num
  have hr' := (intervalIntegral.intervalIntegrable_rpow'
    (a := roof a - h) (b := roof a - b)
    (show (-1 : ℝ) < -(1/2) by norm_num)).comp_sub_left (roof a)
  rw [sub_sub_cancel, sub_sub_cancel] at hr'
  calc
    _ ≤ ∫ s in h..b, 2 / √(floorMag a + h) * (roof a - s) ^ (-(1/2) : ℝ) := by
      refine intervalIntegral.integral_mono_on hb hi (hr'.const_mul _) fun s hs => ?_
      have hs' := hs.2.trans hr
      rw [density_split ha (hh.trans_le hs.1) hs', Real.rpow_neg (sub_nonneg.mpr hs'),
        ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
          (floor_nonneg (Ioo_subset_Icc_self ha)) hh))
        (Real.sqrt_le_sqrt (add_le_add_right hs.1 _))) (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => x ^ (-(1/2) : ℝ)) (roof a),
        integral_rpow (Or.inl (by norm_num)), he, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring

theorem density_Iint {a h b : ℝ} (ha : a ∈ Ioo 0 π) (hh : 0 < h)
    (hb : h ≤ b) (hm : b ≤ topEnergy) :
    IntervalIntegrable (fun s => density s a) volume h b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr
    (IntegrableOn.mono_set (show IntegrableOn (fun s => density s a) enI volume from slice_int ha) (Ioo_subset_Ioo hh.le hm))

theorem outside_segment {a h b : ℝ} (ha : a ∈ Ioo 0 π) (hh : 0 < h)
    (hb : h ≤ b) (hr : roof a ≤ h) : (∫ s in h..b, density s a) = 0 := by
  rw [intervalIntegral.integral_of_le hb]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  exact density_outside ha (hh.trans hs.1) (hr.trans hs.1.le)

theorem root_slope {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (he : y ≤ x) (ht : x-y ≤ t) :
    √x - √y ≤ (√x)⁻¹ * t := by
  rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr hx)]
  have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg y)
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy]

theorem density_avg_bound {a h t : ℝ} (ha : a ∈ Ioo 0 π)
    (hh : h ∈ enI) (ht : t ∈ Ioo 0 (topEnergy-h)) :
    0 ≤ rightMean density h t a ∧ rightMean density h t a ≤ 2 * density h a := by
  have hle := le_add_of_nonneg_right (a := h) ht.1.le
  unfold rightMean
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg hle
    fun s _ => density_nn _ _) ht.1.le, ?_⟩
  by_cases hr : roof a ≤ h
  · rw [outside_segment ha hh.1 hle hr, zero_div, density_outside ha hh.1 hr]
    simp
  have hr' := lt_of_not_ge hr
  let b := min (h+t) (roof a)
  have hb : h ≤ b := le_min hle hr'.le
  have hm : h + t ≤ topEnergy := by linarith [ht.2]
  have hbt : b ≤ h+t := min_le_left ..
  have hbr : b ≤ roof a := min_le_right ..
  have hi := density_Iint ha hh.1 hb (hbt.trans hm)
  have hz : (∫ s in b..h+t, density s a) = 0 := by
    rcases le_total (h+t) (roof a) with e|e
    · simp [b, min_eq_left e]
    · exact outside_segment ha (hh.1.trans_le hb) hbt (le_min e le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi
    (density_Iint ha (hh.1.trans_le hb) hbt hm), hz, add_zero, div_le_iff₀ ht.1]
  refine (density_segment ha hh.1 hb hbr hi).trans ?_
  rw [density_split ha hh.1 hr'.le]
  have hroot := root_slope (sub_pos.mpr hr') (sub_nonneg.mpr hbr) (sub_le_sub_left hb _)
    (show roof a - h - (roof a - b) ≤ t by linarith)
  calc
    _ ≤ 2 / √(floorMag a + h) * (2 * ((√(roof a - h))⁻¹ * t)) := by
        gcongr
    _ = _ := by ring

theorem density_avg_limit {a h : ℝ} (ha : a ∈ Ioo 0 π) (hh : h ∈ enI) :
    Tendsto (fun t => rightMean density h t a) (𝓝[>] 0) (𝓝 (density h a)) := by
  by_cases hr : roof a ≤ h
  · have hz : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 (density h a)) := by
      rw [density_outside ha hh.1 hr]
      exact tendsto_const_nhds
    refine hz.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [rightMean, outside_segment ha hh.1 (le_add_of_nonneg_right (le_of_lt ht)) hr, zero_div]
  have hq := (speed_pos_iff hh.1 (Ioo_subset_Icc_self ha)).mpr (lt_of_not_ge hr)
  have hc : ContinuousAt (fun s => density s a) h := by
    refine ContinuousAt.inv₀ (f := fun s => √(speedSq s a)) ?_ (Real.sqrt_pos.mpr hq).ne'
    unfold speedSq
    fun_prop
  have hm : Measurable (fun s => density s a) := by unfold density speedSq; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (fun s => density s a) volume h h from IntervalIntegrable.refl)
    (show StronglyMeasurableAtFilter (fun s => density s a) (𝓝 h) volume from
      ⟨univ, univ_mem, hm.aestronglyMeasurable⟩) hc
  simpa only [rightMean, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
    div_eq_inv_mul] using hd.tendsto_slope_zero_right

theorem orbit_pointwise {g f : ℝ → ℝ} (hg : Continuous g) (hp : ∀ a, 0 ≤ g a)
    (hc : ContinuousOn f enI) (he : orbitInt g =ᵐ[enVol] f)
    {h : ℝ} (hh : h ∈ enI) :
    Integrable (fun a => 2 * g a * density h a) angleVol ∧ orbitInt g h = f h := by
  let K : ℝ → ℝ → ℝ := fun s a => 2 * g a * density s a
  have hi : Integrable (fun p : ℝ × ℝ => K p.2 p.1) (angleVol.prod enVol) :=
    joint_weight (w := fun p => 2 * g p.1) (by fun_prop)
  have hm : Measurable (K h) := by unfold K density speedSq; fun_prop
  have eq (s : ℝ) : (∫ a, K s a ∂angleVol) = orbitInt g s := by
    simp only [K, mul_assoc, integral_const_mul, orbitInt]
  have ha : ∀ᵐ a ∂angleVol, a ∈ Ioo 0 π := ae_restrict_mem measurableSet_Ioo
  have e (t a : ℝ) : rightMean K h t a = 2 * g a * rightMean density h t a := by
    simp only [rightMean, K, intervalIntegral.integral_const_mul]
    ring
  rw [← eq h]
  refine right_recovery (K := K) hh hi hc ?_ ?_ hm ?_ ?_
  · filter_upwards [he] with s hs using (eq s).trans hs
  · exact Eventually.of_forall fun a =>
      mul_nonneg (mul_nonneg (by norm_num) (hp a)) (density_nn _ _)
  · intro t ht
    filter_upwards [ha] with a ha'
    rw [e]
    have hn : 0 ≤ 2 * g a := mul_nonneg (by norm_num) (hp a)
    have hb := density_avg_bound ha' hh ht
    refine ⟨mul_nonneg hn hb.1, ?_⟩
    unfold K
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left hb.2 hn
  · filter_upwards [ha] with a ha'
    simp_rw [e]
    exact (density_avg_limit ha' hh).const_mul _

end FloatingHexagon
