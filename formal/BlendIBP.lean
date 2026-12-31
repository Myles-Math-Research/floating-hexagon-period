import BlendLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A second positive kernel. Integration by parts is done before differentiating
the period. Boundary values of the primitive at zero and one both vanish. -/
noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon

namespace BlendIBP

private abbrev pairLaw := betaLaw.prod betaLaw
private abbrev square := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private def R (u : ℝ) (p : ℝ × ℝ) : ℝ := 1 - (1-u)*blend p.1 p.2
private def L (p : ℝ × ℝ) : ℝ := (1-p.1)*(1-p.2)
private def B (p : ℝ × ℝ) : ℝ := blend p.1 p.2
private def J (u : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((2/3-p.1)*R u p+(1-u)*p.1*(1-p.1)*(2*p.2-1)) / (R u p)^2
private def num (x : ℝ) : ℝ := x ^ ((2:ℝ)/3) * (1-x) ^ ((1:ℝ)/3)
private def primitive (u w x : ℝ) : ℝ := num x / R u (x,w)

private lemma pair_mem : ∀ᵐ p ∂pairLaw, p ∈ square := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [betaLaw_support] with z hz
  filter_upwards [betaLaw_support] with w hw
  exact ⟨⟨hz.1.le,hz.2.le⟩,⟨hw.1.le,hw.2.le⟩⟩

private lemma rect_int {f : ℝ × ℝ → ℝ} (hm : Measurable f) (hc : ContinuousOn f square) :
    Integrable f pairLaw := by
  obtain ⟨c, h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  apply Integrable.of_bound hm.aestronglyMeasurable c
  filter_upwards [pair_mem] with p hp using h p hp

private lemma pos {u : ℝ} (hu : 0 < u) {p : ℝ × ℝ} (hp : p ∈ square) : 0 < R u p := by
  have hB : 0 ≤ blend p.1 p.2 :=
    add_nonneg (mul_nonneg hp.1.1 hp.2.1)
      (mul_nonneg (sub_nonneg.mpr hp.1.2) (sub_nonneg.mpr hp.2.2))
  have hB' : blend p.1 p.2 ≤ 1 := by
    unfold blend
    nlinarith [mul_nonneg hp.1.1 (sub_nonneg.mpr hp.2.2),
      mul_nonneg hp.2.1 (sub_nonneg.mpr hp.1.2)]
  unfold R
  rcases le_total 1 u with h|h
  · nlinarith
  · nlinarith

private lemma j_cont {u : ℝ} (hu : 0 < u) : ContinuousOn (J u) square := by
  unfold J
  exact ContinuousOn.div (by unfold R blend; fun_prop) (by unfold R blend; fun_prop)
    (fun _ hp => pow_ne_zero _ (pos hu hp).ne')

private lemma j_int {u : ℝ} (hu : 0 < u) : Integrable (J u) pairLaw :=
  rect_int (by unfold J R blend; fun_prop) (j_cont hu)

private lemma integral_weight_j {u w : ℝ} (hu : 0 < u) (hw : w ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => weight x * J u (x,w)) volume 0 1 := by
  have hc : ContinuousOn (fun x => J u (x,w)) (Icc (0 : ℝ) 1) :=
    (j_cont hu).comp (by fun_prop : ContinuousOn (fun x : ℝ => (x,w)) (Icc 0 1))
      (fun _ hx => ⟨hx,hw⟩)
  obtain ⟨c,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply Integrable.mul_bdd (c := c) (show Integrable weight (volume.restrict (Ioo 0 1))
    from weight_int) ((show Measurable (fun x : ℝ => J u (x,w)) by
      unfold J R blend
      fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hc' x (Ioo_subset_Icc_self hx)

private lemma num_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    num x = weight x * x * (1-x) := by
  have hx' := sub_pos.mpr hx.2
  rw [num, weight, show (2 : ℝ)/3 = -1/3 + 1 by norm_num,
    show (1 : ℝ)/3 = -2/3 + 1 by norm_num,
    Real.rpow_add_one hx.1.ne', Real.rpow_add_one hx'.ne']
  ring

private lemma num_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt num (weight x * (2/3 - x)) x := by
  have hx' := sub_pos.mpr hx.2
  have h₁ := Real.hasDerivAt_rpow_const (p := (2:ℝ)/3) (Or.inl hx.1.ne')
  have h₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := (1:ℝ)/3)
    (Or.inl hx'.ne')
  convert! h₁.mul h₂ using 1
  rw [weight, show (2:ℝ)/3 - 1 = -1/3 by norm_num, show (1:ℝ)/3 - 1 = -2/3 by norm_num,
    show (2 : ℝ)/3 = -1/3 + 1 by norm_num, show (1 : ℝ)/3 = -2/3 + 1 by norm_num,
    Real.rpow_add_one hx.1.ne', Real.rpow_add_one hx'.ne']
  ring

private lemma r_deriv (u w x : ℝ) :
    HasDerivAt (fun z => R u (z,w)) (-(1-u)*(2*w-1)) x := by
  have hx := hasDerivAt_id' x
  have hb := (hx.mul_const w).add ((hx.const_sub 1).mul_const (1-w))
  convert! (hb.const_mul (1-u)).const_sub 1 using 1
  ring

private lemma primitive_deriv {u w x : ℝ} (hu : 0 < u)
    (hw : w ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive u w) (weight x * J u (x,w)) x := by
  have hr := (pos hu (p := (x,w)) ⟨Ioo_subset_Icc_self hx,hw⟩).ne'
  convert! (num_deriv hx).div (r_deriv u w x) hr using 1
  rw [J, num_eq hx]
  ring

private theorem ibp_one {u w : ℝ} (hu : 0 < u) (hw : w ∈ Icc (0:ℝ) 1) :
    (∫ x, J u (x,w) ∂betaLaw) = 0 := by
  have hc : ContinuousOn (primitive u w) (Icc (0 : ℝ) 1) := by
    unfold primitive
    have hnum : Continuous num :=
      (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/3)).mul
        ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp
          (continuous_const.sub continuous_id))
    exact ContinuousOn.div hnum.continuousOn (by unfold R blend; fun_prop)
      (fun x hx => (pos hu (p := (x,w)) ⟨hx,hw⟩).ne')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun _ hx => primitive_deriv hu hw hx) (integral_weight_j hu hw)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      show Ioo (0:ℝ) 1 = unitI from rfl, betaLaw_test] at he
  have h₀ : primitive u w 0 = 0 := by
    simp [primitive,num, Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0)]
  have h₁ : primitive u w 1 = 0 := by
    simp [primitive,num]
  rw [h₀,h₁, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

private theorem ibp_avg {u : ℝ} (hu : 0 < u) : (∫ p, J u p ∂pairLaw) = 0 := by
  rw [integral_prod_symm _ (j_int hu)]
  calc
    _ = ∫ _ : ℝ, (0 : ℝ) ∂betaLaw := by
      refine integral_congr_ae ?_
      filter_upwards [betaLaw_support] with w hw using ibp_one hu ⟨hw.1.le,hw.2.le⟩
    _ = 0 := integral_zero _ _

private lemma pointwise {u : ℝ} (hu : 0 < u) {p : ℝ × ℝ} (hp : p ∈ square) :
    (3 * (B p * ((R u p)⁻¹ ^ 2)) - (R u p)⁻¹ / u) / 2 =
      3 * (L p * ((R u p)⁻¹ ^ 2)) - (3/(2*u)) * (J u p + J u p.swap) := by
  have hR := (pos hu hp).ne'
  have hswap : R u p.swap = R u p := by
    simp [R, blend, mul_comm]
  rw [J,J,hswap]
  field_simp
  unfold B L R blend
  simp only [Prod.swap]
  ring

private lemma avg {u : ℝ} (hu : 0 < u) :
    (3 * (∫ p, B p * ((R u p)⁻¹ ^ 2) ∂pairLaw) - (∫ p, (R u p)⁻¹ ∂pairLaw) / u) / 2 =
      3 * ∫ p, L p * ((R u p)⁻¹ ^ 2) ∂pairLaw := by
  have hr : ContinuousOn (fun p => (R u p)⁻¹) square :=
    ContinuousOn.inv₀ (by unfold R blend; fun_prop) (fun _ hp => (pos hu hp).ne')
  have hi := rect_int (by unfold R blend; fun_prop) hr
  have hb : Integrable (fun p => B p * ((R u p)⁻¹ ^ 2)) pairLaw :=
    rect_int (by unfold B R blend; fun_prop)
      (ContinuousOn.mul (by unfold B blend; fun_prop) (hr.pow 2))
  have hl : Integrable (fun p => L p * ((R u p)⁻¹ ^ 2)) pairLaw :=
    rect_int (by unfold L R blend; fun_prop)
      (ContinuousOn.mul (by unfold L; fun_prop) (hr.pow 2))
  have hj := j_int hu
  have hs : Integrable (fun p : ℝ × ℝ => J u p.swap) pairLaw := hj.swap
  have ha : Integrable (fun p : ℝ × ℝ => J u p + J u p.swap) pairLaw := hj.add hs
  have he : (∫ p, (3 * (B p * ((R u p)⁻¹ ^ 2)) - (R u p)⁻¹ / u) / 2 ∂pairLaw) =
      ∫ p, 3 * (L p * ((R u p)⁻¹ ^ 2)) - (3/(2*u)) * (J u p + J u p.swap) ∂pairLaw := by
    refine integral_congr_ae ?_
    filter_upwards [pair_mem] with p hp using pointwise hu hp
  rw [integral_div, integral_sub (hb.const_mul _) (hi.div_const _), integral_const_mul,
    integral_div, integral_sub (hl.const_mul _) (ha.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hj hs, integral_prod_swap (J u),
    ibp_avg hu, add_zero, mul_zero, sub_zero] at he
  exact he

end BlendIBP

theorem blend_ibp {u : ℝ} (hu : 0 < u) :
    (3 * (∫ b, b * ((1 - (1-u) * b)⁻¹ ^ 2) ∂mixLaw) -
      (∫ b, (1 - (1-u) * b)⁻¹ ∂mixLaw) / u) / 2 =
      3 * ∫ p, ((1-p.1)*(1-p.2)) *
        ((1 - (1-u) * blend p.1 p.2)⁻¹ ^ 2) ∂betaLaw.prod betaLaw := by
  rw [mixLaw, integral_map blend_meas.aemeasurable
    (show Measurable (fun b : ℝ => b * ((1 - (1-u) * b)⁻¹ ^ 2)) by fun_prop).aestronglyMeasurable,
    integral_map blend_meas.aemeasurable
    (show Measurable (fun b : ℝ => (1 - (1-u) * b)⁻¹) by fun_prop).aestronglyMeasurable]
  exact BlendIBP.avg hu

end FloatingHexagon
