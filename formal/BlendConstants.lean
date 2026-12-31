import BlendLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact masses for the second compact kernel. A cubic change of variables
and a fractional linear transformation keep every integral on a bounded interval. -/

noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon
namespace BlendConstants

private lemma substI (f d : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h₀ : f 0 = 0) (h₁ : f 1 = r) (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hp : ∀ t ∈ unitI, 0 ≤ d t) (g : ℝ → ℝ) :
    (∫ x in Ioo 0 r, g x) = ∫ t in unitI, g (f t) * d t := by
  have hc : ContinuousOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f' := d) (g := g) hc
    (by rw [min_eq_left zero_le_one,max_eq_right zero_le_one]
        exact fun t ht => hd t (Ioo_subset_Icc_self ht))
    (by rw [min_eq_left zero_le_one,max_eq_right zero_le_one]; exact hp)
  rw [h₀,h₁,intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hr,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  exact h.symm

private lemma cube {x : ℝ} (hx : x ∈ unitI) :
    weight x ^ 3 = x⁻¹ * ((1-x)^2)⁻¹ := by
  unfold weight
  rw [mul_pow, ← Real.rpow_mul_natCast hx.1.le,
    ← Real.rpow_mul_natCast (sub_nonneg.mpr hx.2.le)]
  rw [show (-1 : ℝ)/3 * ((3:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one,
    show (-2 : ℝ)/3 * ((3:ℕ):ℝ) = -((2:ℕ):ℝ) by norm_num,
    Real.rpow_neg (sub_nonneg.mpr hx.2.le), Real.rpow_natCast]

private def R (t w : ℝ) := w*t^3 + (1-w)*(1-t)^3
private def V (t w : ℝ) := w*t^3 / R t w
private def JV (t w : ℝ) := t^3 * (1-t)^3 / R t w ^ 2
private def D (t : ℝ) := t^3+(1-t)^3
private def P (t : ℝ) := t^2 + t*(1-t) + (1-t)^2
private def q (t : ℝ) := t^3 / D t
private def dq (t : ℝ) := 3*t^2*(1-t)^2 / D t ^ 2

private lemma dp (t : ℝ) : 0 < D t := by
  unfold D
  nlinarith [sq_nonneg (2*t-1)]

private lemma pp (t : ℝ) : 0 < P t := by
  unfold P
  nlinarith [sq_nonneg (2*t-1)]

private lemma rp {t w : ℝ} (ht : t ∈ unitI) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < R t w := by
  unfold R
  have ha := pow_pos ht.1 3
  have hb := pow_pos (sub_pos.mpr ht.2) 3
  rcases hw.1.eq_or_lt with h | h
  · simpa [← h] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha)
      (mul_nonneg (sub_nonneg.mpr hw.2) hb.le)

private lemma derivV {t w : ℝ} (ht : t ∈ unitI) (hw : w ∈ Icc (0:ℝ) 1) :
    HasDerivAt (V t) (JV t w) w := by
  have h₁ := (hasDerivAt_id' w).mul_const (t^3)
  have h₂ := ((hasDerivAt_id' w).const_sub 1).mul_const ((1-t)^3)
  convert! h₁.div (h₁.add h₂) (rp ht hw).ne' using 1
  unfold JV R
  simp only [Pi.add_apply]
  ring

private lemma v_weight {t w : ℝ} (ht : t ∈ unitI) (hw : w ∈ unitI) :
    weight (V t w) * JV t w = (t^2*(1-t)) * (weight w * (R t w)⁻¹) := by
  have hh := Ioo_subset_Icc_self hw
  have hr := rp ht hh
  have ht' := sub_pos.mpr ht.2
  have hw' := sub_pos.mpr hw.2
  have hv : V t w ∈ unitI :=
    ⟨div_pos (mul_pos hw.1 (pow_pos ht.1 _)) hr, (div_lt_one hr).mpr
      (lt_add_of_pos_right _ (mul_pos hw' (pow_pos ht' _)))⟩
  have he : 1-V t w = (1-w)*(1-t)^3/R t w := by
    unfold V
    field_simp
    unfold R
    ring
  apply (show Odd 3 by decide).pow_injective
  simp only [mul_pow, cube hw, cube hv]
  rw [he]
  unfold V JV
  field_simp [ht.1.ne',hw.1.ne']

private lemma inv_avg {t : ℝ} (ht : t ∈ unitI) :
    (∫ w, (R t w)⁻¹ ∂betaLaw) = (t^2*(1-t))⁻¹ := by
  have ht' := sub_pos.mpr ht.2
  have ht₀ := ht.1
  have hs := substI (V t) (JV t) zero_le_one (by simp [V])
    (by simp [V,R,ht.1.ne']) (fun w hw => derivV ht hw)
    (fun w _ => div_nonneg (mul_nonneg (pow_nonneg ht₀.le _) (pow_nonneg ht'.le _))
      (sq_nonneg _)) weight
  have hm : (2 * π / √3) =
      (t^2*(1-t)) * ((2 * π / √3) * ∫ w, (R t w)⁻¹ ∂betaLaw) := by
    change (∫ x in unitI, weight x) = _ at hs
    rw [← betaLaw_test, ← weight_integral, hs, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    exact fun w hw => v_weight ht hw
  apply mul_left_cancel₀ (by positivity : (2 * π / √3) * (t^2*(1-t)) ≠ 0)
  calc
    _ = (t^2*(1-t)) * ((2 * π / √3) * ∫ w, (R t w)⁻¹ ∂betaLaw) := by ring
    _ = 2 * π / √3 := hm.symm
    _ = _ := by field_simp

private lemma tilted_avg {t : ℝ} (ht : t ∈ unitI) :
    (∫ w, (1-w) / R t w ∂betaLaw) = 1 / ((1-t) * P t) := by
  have ht' := sub_pos.mpr ht.2
  have ht₀ := ht.1
  have hpp := pp t
  by_cases he : t = 1-t
  · have h : t = 1/2 := by linarith
    subst t
    have hx : Integrable (fun x => x) betaLaw :=
      Integrable.of_integral_ne_zero (by rw [betaLaw_mean]; norm_num)
    have hr : ∀ w, R (1/2) w = 1/8 := by intro w; unfold R; ring
    simp_rw [hr]
    rw [integral_div, integral_sub (integrable_const _) hx, betaLaw_mean, integral_const]
    norm_num [P]
  have hi : Integrable (fun w => (R t w)⁻¹) betaLaw :=
    Integrable.of_integral_ne_zero (by rw [inv_avg ht]; positivity)
  have ha : ((1-t)^3-t^3) * (∫ w, (1-w) / R t w ∂betaLaw) =
      1 - t^3 * (t^2*(1-t))⁻¹ := by
    calc
      _ = ∫ w, (1 - t^3 * (R t w)⁻¹) ∂betaLaw := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [betaLaw_support] with w hw
        have hr := rp ht (Ioo_subset_Icc_self hw)
        field_simp
        unfold R
        ring
      _ = _ := by
        rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, inv_avg ht]
        simp
  have hc : (1-t)^3-t^3 = (1-t-t) * P t := by unfold P; ring
  apply mul_left_cancel₀ (show (1-t)^3-t^3 ≠ 0 by
    rw [hc]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm he)) hpp.ne')
  rw [ha,hc]
  field_simp

private lemma derivQ (t : ℝ) : HasDerivAt q (dq t) t := by
  have h₁ := (hasDerivAt_id' t).pow 3
  have h₂ := ((hasDerivAt_id' t).const_sub 1).pow 3
  convert! h₁.div (h₁.add h₂) (dp t).ne' using 1
  unfold dq D
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

private lemma q_weight {t : ℝ} (ht : t ∈ unitI) : weight (q t) * dq t = 3*t/D t := by
  have hd := dp t
  have ht' := sub_pos.mpr ht.2
  have hq : q t ∈ unitI :=
    ⟨div_pos (pow_pos ht.1 _) hd, (div_lt_one hd).mpr
      (lt_add_of_pos_right _ (pow_pos ht' _))⟩
  have he : 1-q t = (1-t)^3 / D t := by
    unfold q
    field_simp
    unfold D
    ring
  apply (show Odd 3 by decide).pow_injective
  dsimp only
  rw [mul_pow, cube hq, he]
  unfold q dq
  field_simp [ht.1.ne']

private lemma q_subst (g : ℝ → ℝ) :
    (2*π/√3) * (∫ z, g z ∂betaLaw) =
      ∫ t in unitI, (3*t/D t) * g (q t) := by
  have hs := substI q dq zero_le_one (by simp [q])
    (by simp [q,D]) (fun t _ => derivQ t)
    (fun t _ => by unfold dq; positivity) (fun x => weight x * g x)
  rw [← betaLaw_test, unitI, hs]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  dsimp only
  rw [← q_weight ht]
  ring

private def L (z w : ℝ) := ((1-z)*(1-w)) / blend z w
private def U (z w : ℝ) := ((1-z)*(1-w)) / (1 - blend z w)

private lemma left_cond {t : ℝ} (ht : t ∈ unitI) :
    (∫ w, L (q t) w ∂betaLaw) = (1-t)^2 / P t := by
  have hd := dp t
  have ht' := sub_pos.mpr ht.2
  have hpp := pp t
  calc
    _ = (1-t)^3 * ∫ w, (1-w)/R t w ∂betaLaw := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [betaLaw_support] with w hw
      have hr := rp ht (Ioo_subset_Icc_self hw)
      have hb : blend (q t) w = R t w / D t := by
        unfold blend q
        field_simp
        unfold D R
        ring
      rw [L,hb,q]
      field_simp
      unfold D
      ring
    _ = _ := by rw [tilted_avg ht]; field_simp

private lemma right_cond {t : ℝ} (ht : t ∈ unitI) :
    (∫ w, U (q t) w ∂betaLaw) = (1-t)^3 / (t * P t) := by
  have hd := dp t
  have ht' : 1-t ∈ unitI := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  calc
    _ = (1-t)^3 * ∫ w, (1-w)/R (1-t) w ∂betaLaw := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [betaLaw_support] with w hw
      have hr := rp ht' (Ioo_subset_Icc_self hw)
      have hb : 1-blend (q t) w = R (1-t) w / D t := by
        unfold blend q
        field_simp
        unfold D R
        ring
      rw [U,hb,q]
      field_simp
      unfold D
      ring
    _ = _ := by
      rw [tilted_avg ht', sub_sub_cancel, show P (1-t) = P t by unfold P; ring]
      ring

private def m (t : ℝ) := 3*t/D t
private def l (t : ℝ) := 3*t*(1-t)^2 / (D t * P t)
private def r (t : ℝ) := 3*(1-t)^3 / (D t * P t)

private lemma m_integral : (∫ t in unitI, m t) = 2*π/√3 := by
  simpa [m] using (q_subst (fun _ => 1)).symm

private lemma l_integral :
    (∫ t in unitI, l t) = (2*π/√3) * ∫ z, ∫ w, L z w ∂betaLaw ∂betaLaw := by
  rw [q_subst (fun z => ∫ w, L z w ∂betaLaw)]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  dsimp only
  rw [left_cond ht]
  unfold l
  ring

private lemma r_integral :
    (∫ t in unitI, r t) = (2*π/√3) * ∫ z, ∫ w, U z w ∂betaLaw ∂betaLaw := by
  rw [q_subst (fun z => ∫ w, U z w ∂betaLaw)]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  dsimp only
  rw [right_cond ht]
  have h₁ := dp t
  have h₂ := pp t
  unfold r
  field_simp [ht.1.ne']

private lemma invD_cont : Continuous (fun t => (D t)⁻¹) :=
  Continuous.inv₀ (by unfold D; fun_prop) (fun t => (dp t).ne')

private lemma invP_cont : Continuous (fun t => (P t)⁻¹) :=
  Continuous.inv₀ (by unfold P; fun_prop) (fun t => (pp t).ne')

private lemma reflect (f g : ℝ → ℝ) (hc : Continuous f)
    (he : ∀ t : ℝ, f t + f (1-t) = g t) :
    2 * (∫ t in unitI, f t) = ∫ t in unitI, g t := by
  have hr : (∫ t in unitI, f (1-t)) = ∫ t in unitI, f t := by
    unfold unitI
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left f 1, sub_self, sub_zero]
  have hi : IntegrableOn f unitI := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (fun t => f (1-t)) unitI :=
    (show Continuous (fun t : ℝ => f (1-t)) by fun_prop).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [two_mul]
  calc
    _ = (∫ t in unitI, f t) + ∫ t in unitI, f (1-t) := by rw [hr]
    _ = _ := by
      rw [← integral_add hi hj]
      exact setIntegral_congr_fun measurableSet_Ioo (fun t _ => he t)

private lemma half :
    (∫ t in unitI, (D t)⁻¹) = 2 * (∫ t in unitI, (P t)⁻¹) := by
  have hv : (∫ s in Ioo (0:ℝ) (1/2), (D s)⁻¹) = ∫ t in unitI, (P t)⁻¹ := by
    have hs := substI (fun t => t/(1+t)) (fun t => 1 / (1+t)^2)
      (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by norm_num)
      (by
        intro t ht
        have hh : 0 < 1+t := by linarith [ht.1]
        convert! (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) hh.ne' using 1
        ring)
      (fun t _ => by positivity) (fun s => (D s)⁻¹)
    rw [hs]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    dsimp only
    have hh : 0 < 1+t := by linarith [ht.1]
    have he : D (t/(1+t)) = P t / (1+t)^2 := by
      unfold D P
      field_simp
      ring
    rw [he]
    field_simp
  have hf : (∫ s in (0:ℝ)..1/2, (D s)⁻¹) = ∫ s in (1/2:ℝ)..1, (D s)⁻¹ := by
    have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/2)
      (fun s => (D s)⁻¹) 1
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, sub_zero] at hr
    simpa only [show ∀ t : ℝ, D (1-t) = D t by intro t; unfold D; ring] using hr
  rw [← hv, unitI, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (invD_cont.intervalIntegrable 0 (1/2)) (invD_cont.intervalIntegrable (1/2) 1),
    hf,two_mul]

private lemma basic_value :
    (3:ℝ) * (∫ t in unitI, (D t)⁻¹) = 2 * (2*π/√3) := by
  have h := reflect m (fun t => 3*(D t)⁻¹)
    (Continuous.div (by fun_prop) (by unfold D; fun_prop) (fun t => (dp t).ne'))
    (fun t => by
      unfold m
      rw [show D (1-t) = D t by unfold D; ring]
      ring)
  rw [m_integral,integral_const_mul] at h
  exact h.symm

private lemma left_iter :
    (∫ z, ∫ w, L z w ∂betaLaw ∂betaLaw) = 1/4 := by
  have h := reflect l (fun t => (3/2)*((D t)⁻¹ - (P t)⁻¹))
    (Continuous.div (by fun_prop) (by unfold D P; fun_prop)
      (fun t => (mul_pos (dp t) (pp t)).ne'))
    (fun t => by
      unfold l
      rw [show D (1-t) = D t by unfold D; ring, show P (1-t) = P t by unfold P; ring]
      have hd := dp t
      have hp := pp t
      field_simp
      unfold D P
      ring)
  have hd : Integrable (fun t => (D t)⁻¹) (volume.restrict unitI) :=
    invD_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : Integrable (fun t => (P t)⁻¹) (volume.restrict unitI) :=
    invP_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [l_integral, integral_const_mul, integral_sub hd hp] at h
  apply mul_left_cancel₀ (show (2*π/√3) ≠ 0 by positivity)
  linarith only [h, basic_value, half]

private lemma right_iter :
    (∫ z, ∫ w, U z w ∂betaLaw ∂betaLaw) = 1/2 := by
  have h := reflect r (fun t => 3*(P t)⁻¹)
    (Continuous.div (by fun_prop) (by unfold D P; fun_prop)
      (fun t => (mul_pos (dp t) (pp t)).ne'))
    (fun t => by
      unfold r
      rw [show D (1-t) = D t by unfold D; ring, show P (1-t) = P t by unfold P; ring]
      have hd := dp t
      have hp := pp t
      field_simp
      unfold D
      ring)
  rw [r_integral, integral_const_mul] at h
  apply mul_left_cancel₀ (show (2*π/√3) ≠ 0 by positivity)
  linarith only [h, basic_value, half]

private lemma pair_eq (f : ℝ → ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hm : Measurable (Function.uncurry f))
    (ht : ∀ z ∈ unitI, ContinuousOn (f z) (Icc 0 1))
    (hp : ∀ z ∈ unitI, ∀ w ∈ unitI, 0 ≤ f z w)
    (hi : (∫ z, ∫ w, f z w ∂betaLaw ∂betaLaw) = c) :
    (∫ p, f p.1 p.2 ∂betaLaw.prod betaLaw) = c := by
  have hj : Integrable (Function.uncurry f) (betaLaw.prod betaLaw) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [betaLaw_support] with z hz
      obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (ht z hz)
      apply Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable a
      filter_upwards [betaLaw_support] with w hw
      exact ha w ⟨hw.1.le,hw.2.le⟩
    · have hk : Integrable (fun z => ∫ w, f z w ∂betaLaw) betaLaw :=
        Integrable.of_integral_ne_zero (hi ▸ hc)
      refine hk.congr ?_
      filter_upwards [betaLaw_support] with z hz
      apply integral_congr_ae
      filter_upwards [betaLaw_support] with w hw
      exact (Real.norm_of_nonneg (hp z hz w hw)).symm
  exact (integral_prod (Function.uncurry f) hj).trans hi

private lemma blend_pos {z w : ℝ} (hz : z ∈ unitI) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < blend z w := by
  unfold blend
  rcases hw.1.eq_or_lt with h|h
  · simpa [← h] using sub_pos.mpr hz.2
  · exact add_pos_of_pos_of_nonneg (mul_pos hz.1 h)
      (mul_nonneg (sub_nonneg.mpr hz.2.le) (sub_nonneg.mpr hw.2))

private lemma complement_pos {z w : ℝ} (hz : z ∈ unitI) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < 1 - blend z w := by
  rw [show 1 - blend z w = blend (1-z) w by unfold blend; ring]
  exact blend_pos ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩ hw

end BlendConstants

open BlendConstants

theorem blend_left_constant :
    (∫ p, ((1-p.1)*(1-p.2)) / blend p.1 p.2 ∂betaLaw.prod betaLaw) = 1 / 4 := by
  refine pair_eq L (by norm_num) (by unfold Function.uncurry L blend; fun_prop) ?_ ?_ left_iter
  · intro z hz
    exact ContinuousOn.div (by fun_prop) (by unfold blend; fun_prop)
      (fun _ hw => (blend_pos hz hw).ne')
  · exact fun z hz w hw => div_nonneg
      (mul_nonneg (sub_nonneg.mpr hz.2.le) (sub_nonneg.mpr hw.2.le))
      (blend_pos hz (Ioo_subset_Icc_self hw)).le

theorem blend_right_constant :
    (∫ p, ((1-p.1)*(1-p.2)) / (1 - blend p.1 p.2) ∂betaLaw.prod betaLaw) = 1 / 2 := by
  refine pair_eq U (by norm_num) (by unfold Function.uncurry U blend; fun_prop) ?_ ?_ right_iter
  · intro z hz
    exact ContinuousOn.div (by fun_prop) (by unfold blend; fun_prop)
      (fun _ hw => (complement_pos hz hw).ne')
  · exact fun z hz w hw => div_nonneg
      (mul_nonneg (sub_nonneg.mpr hz.2.le) (sub_nonneg.mpr hw.2.le))
      (complement_pos hz (Ioo_subset_Icc_self hw)).le

theorem blend_left_constant_int :
    Integrable (fun p => ((1-p.1)*(1-p.2)) / blend p.1 p.2) (betaLaw.prod betaLaw) :=
  Integrable.of_integral_ne_zero (by rw [blend_left_constant]; norm_num)

theorem blend_right_constant_int :
    Integrable (fun p => ((1-p.1)*(1-p.2)) / (1 - blend p.1 p.2)) (betaLaw.prod betaLaw) :=
  Integrable.of_integral_ne_zero (by rw [blend_right_constant]; norm_num)

end FloatingHexagon
