import Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change of variables from the beta product to a compact positive kernel.
All uses of Tonelli precede conversion to real-valued integrals. -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace FloatingHexagon

namespace Transform

private theorem inc {a b : ℝ} (hab : a ≤ b) (f d : ℝ → ℝ)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < d t) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (f a) (f b), g t) =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (d t) * g (f t) := by
  have hc : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hm : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact hp t ht
  rw [← hc.image_Ioo_of_strictMonoOn hab hm,
    lintegral_image_eq_lintegral_abs_deriv_mul (f' := d) measurableSet_Ioo
      (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (hm.injOn.mono Ioo_subset_Icc_self)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [abs_of_pos (hp t ht)]

private theorem dec {a b : ℝ} (hab : a ≤ b) (f d : ℝ → ℝ)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (-(d t)) t)
    (hp : ∀ t ∈ Ioo a b, 0 < d t) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (f b) (f a), g t) =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (d t) * g (f t) := by
  have hc : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hm : StrictAntiOn f (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact neg_neg_of_pos (hp t ht)
  rw [← hc.image_Ioo_of_strictAntiOn hab hm,
    lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun t => -(d t)) measurableSet_Ioo
      (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (hm.injOn.mono Ioo_subset_Icc_self)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [abs_neg, abs_of_pos (hp t ht)]

private def A (u z : ℝ) := 1 - (1-u)*z
private def D (u z : ℝ) := u + (1-u)*z
private def X (u z : ℝ) := u * A u z / D u z
private def JX (u z : ℝ) := u * (1-u^2) / D u z ^ 2
private def R (a d w : ℝ) := w*a + (1-w)*d
private def V (a d w : ℝ) := w*a / R a d w
private def JV (a d w : ℝ) := a*d / R a d w ^ 2

private lemma A_pos {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < A u z := by
  unfold A
  nlinarith [hu.1, hu.2, hz.1, hz.2]

private lemma D_pos {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < D u z := add_pos_of_pos_of_nonneg hu.1 (mul_nonneg (sub_nonneg.mpr hu.2.le) hz.1)

private lemma R_pos {a d w : ℝ} (ha : 0 < a) (hd : 0 < d) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < R a d w := by
  unfold R
  rcases hw.1.eq_or_lt with h|h
  · simpa [← h] using hd
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hw.2) hd.le)

private lemma V_deriv {a d w : ℝ} (ha : 0 < a) (hd : 0 < d) (hw : w ∈ Icc (0:ℝ) 1) :
    HasDerivAt (V a d) (JV a d w) w := by
  have h₁ := (hasDerivAt_id' w).mul_const a
  have h₂ := ((hasDerivAt_id' w).const_sub 1).mul_const d
  convert! h₁.div (h₁.add h₂) (R_pos ha hd hw).ne' using 1
  unfold JV R
  simp only [Pi.add_apply]
  ring

private lemma X_deriv {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (X u) (-(JX u z)) z := by
  have h := (hasDerivAt_id' z).const_mul (1-u)
  convert! ((h.const_sub 1).const_mul u).div (h.const_add u) (D_pos hu hz).ne' using 1
  unfold JX D
  ring

private lemma V_subst {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (g : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ioo (0:ℝ) 1, g v) =
      ∫⁻ w in Ioo (0:ℝ) 1, ENNReal.ofReal (JV a d w) * g (V a d w) := by
  have h := inc zero_le_one (V a d) (JV a d)
    (fun w hw => V_deriv ha hd hw)
    (fun w hw => div_pos (mul_pos ha hd) (sq_pos_of_pos (R_pos ha hd (Ioo_subset_Icc_self hw)))) g
  have e₀ : V a d 0 = 0 := by simp [V]
  have e₁ : V a d 1 = 1 := by simp [V, R, ha.ne']
  rwa [e₀, e₁] at h

private lemma X_subst {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo (u^2) 1, g x) =
      ∫⁻ z in Ioo (0:ℝ) 1, ENNReal.ofReal (JX u z) * g (X u z) := by
  have hu₂ : 0 < 1-u^2 := by nlinarith [hu.1, hu.2]
  have h := dec zero_le_one (X u) (JX u)
    (fun z hz => X_deriv hu hz)
    (fun z hz => div_pos (mul_pos hu.1 hu₂) (sq_pos_of_pos (D_pos hu (Ioo_subset_Icc_self hz)))) g
  have e₀ : X u 0 = 1 := by simp [X, A, D, hu.1.ne']
  have e₁ : X u 1 = u^2 := by
    unfold X A D
    rw [show u + (1-u)*1 = 1 by ring]
    ring
  rwa [e₁, e₀] at h

private lemma Y_subst {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioo (0:ℝ) 1, g y) =
      ∫⁻ u in Ioo (0:ℝ) (√x), ENNReal.ofReal (2*u/x) * g (u^2/x) := by
  have h := inc (Real.sqrt_nonneg x) (fun u => u^2/x) (fun u => 2*u/x)
    (by
      intro u _
      convert! ((hasDerivAt_id' u).pow 2).div_const x using 1
      norm_num)
    (fun u hu => div_pos (mul_pos (by norm_num) hu.1) hx) g
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, Real.sq_sqrt hx.le, div_self hx.ne'] using h

private lemma weight_pos {x : ℝ} (hx : x ∈ unitI) : 0 < weight x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)

private lemma weight_cube {x : ℝ} (hx : x ∈ unitI) :
    weight x ^ 3 = x⁻¹ * ((1-x)^2)⁻¹ := by
  unfold weight
  rw [mul_pow, ← Real.rpow_mul_natCast hx.1.le,
    ← Real.rpow_mul_natCast (sub_nonneg.mpr hx.2.le)]
  rw [show (-1 : ℝ)/3 * ((3:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one,
    show (-2 : ℝ)/3 * ((3:ℕ):ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (sub_nonneg.mpr hx.2.le),
      Real.rpow_natCast]

private lemma flip_mem {x : ℝ} (hx : x ∈ unitI) : 1-x ∈ unitI :=
  ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

private lemma V_mem {a d w : ℝ} (ha : 0 < a) (hd : 0 < d) (hw : w ∈ unitI) :
    V a d w ∈ unitI := by
  have hr := R_pos ha hd (Ioo_subset_Icc_self hw)
  exact ⟨div_pos (mul_pos hw.1 ha) hr, (div_lt_one hr).mpr
    (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hw.2) hd))⟩

private lemma X_props {u z : ℝ} (hu : u ∈ unitI) (hz : z ∈ unitI) :
    X u z ∈ unitI ∧ u^2 / X u z ∈ unitI ∧
      1-X u z = z*(1-u^2)/D u z ∧
      u^2 / X u z = u*D u z/A u z ∧
      1-u^2/X u z = (1-z)*(1-u^2)/A u z := by
  have ha := A_pos hu (Ioo_subset_Icc_self hz)
  have hd := D_pos hu (Ioo_subset_Icc_self hz)
  have ht : 0 < 1-u^2 := by nlinarith [hu.1, hu.2]
  have h₁ : 1-X u z = z*(1-u^2)/D u z := by
    unfold X
    field_simp
    unfold A D
    ring
  have h₂ : u^2 / X u z = u*D u z/A u z := by
    unfold X
    field_simp [hu.1.ne']
  have h₃ : 1-u^2/X u z = (1-z)*(1-u^2)/A u z := by
    rw [h₂]
    field_simp
    unfold A D
    ring
  have hx : 0 < X u z := div_pos (mul_pos hu.1 ha) hd
  refine ⟨⟨hx, ?_⟩, ⟨div_pos (sq_pos_of_pos hu.1) hx, ?_⟩, h₁,h₂,h₃⟩
  · exact sub_pos.mp (h₁.symm ▸ div_pos (mul_pos hz.1 ht) hd)
  · exact sub_pos.mp (h₃.symm ▸ div_pos (mul_pos (sub_pos.mpr hz.2) ht) ha)

-- Cubing removes every fractional exponent before clearing denominators.
private lemma density {u z w : ℝ} (hu : u ∈ unitI) (hz : z ∈ unitI) (hw : w ∈ unitI) :
    JX u z * (2*u/X u z) * weight (1-X u z) * weight (u^2/X u z) *
      JV (A u z) (D u z) w * weight (V (A u z) (D u z) w) =
      2 * weight z * weight w * (1-(1-u)*blend z w)⁻¹ := by
  have ha := A_pos hu (Ioo_subset_Icc_self hz)
  have hd := D_pos hu (Ioo_subset_Icc_self hz)
  have hr := R_pos ha hd (Ioo_subset_Icc_self hw)
  have hu₂ : 0 < 1-u^2 := by nlinarith [hu.1, hu.2]
  obtain ⟨hx,hy,h₁,h₂,h₃⟩ := X_props hu hz
  have h₄ : 1-V (A u z) (D u z) w = (1-w)*D u z / R (A u z) (D u z) w := by
    unfold V
    field_simp
    unfold R
    ring
  have h₅ : 1-(1-u)*blend z w = R (A u z) (D u z) w := by
    unfold R A D blend
    ring
  apply (show Odd 3 by decide).pow_injective
  simp only [mul_pow, weight_cube (flip_mem hx), weight_cube hy, weight_cube (V_mem ha hd hw),
    weight_cube hz, weight_cube hw, sub_sub_cancel]
  rw [h₁,h₃,h₂,h₄,h₅]
  unfold JX X JV V
  field_simp [hu.1.ne', (sub_pos.mpr hz.2).ne', (sub_pos.mpr hw.2).ne', hz.1.ne', hw.1.ne']

private def W (x : ℝ) := ENNReal.ofReal (weight x)

private def K (u z w : ℝ) := ENNReal.ofReal ((1-(1-u)*blend z w)⁻¹)

private def Q (u x : ℝ) := ENNReal.ofReal (2*u/x) * W (1-x) * W (u^2/x)

private def kernel (u : ℝ) :=
  ∫⁻ z in unitI, W z * ∫⁻ w in unitI, W w * K u z w

private def mass := ∫⁻ z in unitI, W z

private lemma key {u z w : ℝ} (hu : u ∈ unitI) (hz : z ∈ unitI) (hw : w ∈ unitI) :
    (ENNReal.ofReal (JX u z) * Q u (X u z)) *
      (ENNReal.ofReal (JV (A u z) (D u z) w) * W (V (A u z) (D u z) w)) =
      (2 * W z) * (W w * K u z w) := by
  have ha := A_pos hu (Ioo_subset_Icc_self hz)
  have hd := D_pos hu (Ioo_subset_Icc_self hz)
  have hr := R_pos ha hd (Ioo_subset_Icc_self hw)
  have hu₂ : 0 < 1-u^2 := by nlinarith [hu.1, hu.2]
  obtain ⟨hx,hy,_⟩ := X_props hu hz
  have hj : 0 < JX u z := div_pos (mul_pos hu.1 hu₂) (sq_pos_of_pos hd)
  have hv : 0 < JV (A u z) (D u z) w := div_pos (mul_pos ha hd) (sq_pos_of_pos hr)
  have hq : 0 < 2*u/X u z := div_pos (mul_pos (by norm_num) hu.1) hx.1
  have h := congrArg ENNReal.ofReal (density hu hz hw)
  unfold Q W K
  simp only [mul_assoc] at h ⊢
  rw [ENNReal.ofReal_mul hj.le, ENNReal.ofReal_mul hq.le,
    ENNReal.ofReal_mul (weight_pos (flip_mem hx)).le, ENNReal.ofReal_mul (weight_pos hy).le,
    ENNReal.ofReal_mul hv.le, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (weight_pos hz).le, ENNReal.ofReal_mul (weight_pos hw).le,
    ENNReal.ofReal_ofNat] at h
  exact h

private lemma slice {u : ℝ} (hu : u ∈ unitI) :
    (∫⁻ x in Ioo (u^2) 1, Q u x) * mass = 2 * kernel u := by
  rw [X_subst hu]
  unfold mass kernel
  rw [← lintegral_mul_const _ (by unfold Q JX X W D A weight; fun_prop),
      ← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
  intro z hz
  dsimp only [unitI]
  have ha := A_pos hu (Ioo_subset_Icc_self hz)
  have hd := D_pos hu (Ioo_subset_Icc_self hz)
  rw [V_subst ha hd, ← mul_assoc (2:ℝ≥0∞),
    ← lintegral_const_mul _ (by unfold W V JV R weight; fun_prop),
    ← lintegral_const_mul _ (by unfold W K blend weight; fun_prop)]
  apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
  exact fun w hw => key hu hz hw

private lemma switch (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x in unitI, ∫⁻ u in Ioo (0:ℝ) (√x), f x u) =
      ∫⁻ u in unitI, ∫⁻ x in Ioo (u^2) 1, f x u := by
  let k (x u : ℝ) := if u^2 < x then f x u else 0
  have hk : Measurable (Function.uncurry k) :=
    Measurable.ite (measurableSet_lt (measurable_snd.pow_const 2) measurable_fst) hf measurable_const
  calc
    _ = ∫⁻ x in unitI, ∫⁻ u in unitI, k x u := by
      apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
      intro x hx
      dsimp only
      have hs : √x ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using hx.2.le⟩
      have e : Ioo (0:ℝ) (√x) = Iio (√x) ∩ unitI := by
        rw [unitI, Iio_inter_Ioo, min_eq_left hs]
      rw [e, ← setLIntegral_indicator measurableSet_Iio]
      apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
      intro u hu
      simp only [Set.indicator, mem_Iio, Real.lt_sqrt hu.1.le, k]
    _ = ∫⁻ u in unitI, ∫⁻ x in unitI, k x u :=
      lintegral_lintegral_swap hk.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
      intro u hu
      dsimp only
      have e : Ioo (u^2) 1 = Ioi (u^2) ∩ unitI := by
        ext x
        exact ⟨fun h => ⟨h.1, lt_of_le_of_lt (sq_nonneg _) h.1, h.2⟩,
          fun h => ⟨h.1,h.2.2⟩⟩
      rw [e, ← setLIntegral_indicator measurableSet_Ioi]
      rfl

private theorem transform (hfin : mass ≠ ∞) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in unitI, ∫⁻ y in unitI, W (1-x) * W y * g (x*y)) * mass =
      2 * ∫⁻ u in unitI, kernel u * g (u^2) := by
  have h : (∫⁻ x in unitI, ∫⁻ y in unitI, W (1-x) * W y * g (x*y)) =
      ∫⁻ u in unitI, (∫⁻ x in Ioo (u^2) 1, Q u x) * g (u^2) := by
    calc
      _ = ∫⁻ x in unitI, ∫⁻ u in Ioo (0:ℝ) (√x), Q u x * g (u^2) := by
        apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
        intro x hx
        dsimp only [unitI]
        rw [Y_subst hx.1]
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro u hu
        dsimp only
        rw [show x*(u^2/x) = u^2 by field_simp [hx.1.ne']]
        simp only [Q,mul_assoc]
      _ = _ := by
        rw [switch (fun x u => Q u x * g (u^2))
          (by unfold Function.uncurry Q W weight; fun_prop)]
        apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
        intro u hu
        dsimp only
        rw [lintegral_mul_const _ (by unfold Q W weight; fun_prop)]
  rw [h, ← lintegral_mul_const' mass _ hfin, ← lintegral_const_mul' 2 _ (by norm_num)]
  apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
  intro u hu
  dsimp only
  rw [mul_right_comm, slice hu, mul_assoc]

private lemma mass_finite (hw : IntegrableOn weight unitI) : mass ≠ ∞ := by
  unfold mass W
  rw [← ofReal_integral_eq_lintegral_ofReal hw
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun _ hz => (weight_pos hz).le))]
  exact ENNReal.ofReal_ne_top

private lemma denom_bound {u z w : ℝ} (hu : u ∈ unitI) (hz : z ∈ unitI)
    (hw : w ∈ unitI) : u ≤ 1 - (1-u)*blend z w := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hz.2.le) hw.1.le
  have h₂ := mul_nonneg hz.1.le (sub_nonneg.mpr hw.2.le)
  have h₃ : blend z w ≤ 1 := by unfold blend; nlinarith
  nlinarith [hu.2]

private def inner (u z : ℝ) :=
  ∫ w in unitI, weight w * (1 - (1-u)*blend z w)⁻¹

private lemma inner_nonneg {u z : ℝ} (hu : u ∈ unitI) (hz : z ∈ unitI) :
    0 ≤ inner u z := by
  apply setIntegral_nonneg (s := unitI) measurableSet_Ioo
  intro w hw
  exact mul_nonneg (weight_pos hw).le (inv_nonneg.mpr (hu.1.le.trans (denom_bound hu hz hw)))

private lemma inner_integrable (hi : IntegrableOn weight unitI)
    {u z : ℝ} (hu : u ∈ unitI) (hz : z ∈ unitI) :
    IntegrableOn (fun w => weight w * (1 - (1-u)*blend z w)⁻¹) unitI := by
  refine (Integrable.mul_const hi u⁻¹).mono' (by unfold blend weight; fun_prop) ?_
  apply ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
  intro w hw
  have h := denom_bound hu hz hw
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos hw).le (inv_nonneg.mpr (hu.1.le.trans h)))]
  apply mul_le_mul_of_nonneg_left _ (weight_pos hw).le
  simpa only [one_div] using one_div_le_one_div_of_le hu.1 h

private lemma inner_measurable :
    Measurable (fun p : ℝ × ℝ => inner p.1 p.2) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
    (f := fun (p : ℝ × ℝ) (w : ℝ) => weight w * (1-(1-p.1)*blend p.2 w)⁻¹)
  unfold Function.uncurry weight blend
  fun_prop

private lemma outer_integrable (hi : IntegrableOn weight unitI)
    {u : ℝ} (hu : u ∈ unitI) :
    IntegrableOn (fun z => weight z * inner u z) unitI := by
  refine (Integrable.mul_const hi ((∫ w in unitI, weight w) * u⁻¹)).mono'
    (by
      have hm : Measurable (inner u) :=
        inner_measurable.comp (measurable_const.prodMk measurable_id)
      unfold weight
      fun_prop) ?_
  apply ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
  intro z hz
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos hz).le (inner_nonneg hu hz))]
  apply mul_le_mul_of_nonneg_left _ (weight_pos hz).le
  rw [← integral_mul_const]
  apply integral_mono_ae (inner_integrable hi hu hz) (Integrable.mul_const hi _)
  apply ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
  intro w hw
  apply mul_le_mul_of_nonneg_left _ (weight_pos hw).le
  simpa only [one_div] using one_div_le_one_div_of_le hu.1 (denom_bound hu hz hw)

private lemma raw_nonneg {u : ℝ} (hu : u ∈ unitI) : 0 ≤ rawMix u := by
  apply setIntegral_nonneg (s := unitI) measurableSet_Ioo
  exact fun z hz => mul_nonneg (weight_pos hz).le (inner_nonneg hu hz)

private lemma raw_measurable : Measurable rawMix := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right (f := fun u z => weight z * inner u z)
  exact ((show Measurable (fun p : ℝ × ℝ => weight p.2) by unfold weight; fun_prop).mul
    inner_measurable).stronglyMeasurable

private lemma kernel_eq (hi : IntegrableOn weight unitI)
    {u : ℝ} (hu : u ∈ unitI) : ENNReal.ofReal (rawMix u) = kernel u := by
  change ENNReal.ofReal (∫ z in unitI, weight z * inner u z) = _
  rw [ofReal_integral_eq_lintegral_ofReal (outer_integrable hi hu)
    (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
      (fun z hz => mul_nonneg (weight_pos hz).le (inner_nonneg hu hz)))]
  apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
  intro z hz
  dsimp only
  rw [ENNReal.ofReal_mul (weight_pos hz).le]
  unfold inner
  rw [ofReal_integral_eq_lintegral_ofReal (inner_integrable hi hu hz)
    (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
      (fun w hw => mul_nonneg (weight_pos hw).le
        (inv_nonneg.mpr (hu.1.le.trans (denom_bound hu hz hw)))))]
  apply congrArg ((W z) * ·)
  apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
  intro w hw
  exact ENNReal.ofReal_mul (weight_pos hw).le

private lemma powers (hi : IntegrableOn weight unitI) (n : ℕ) :
    (((∫⁻ x in unitI, ENNReal.ofReal (weight (1-x) * x^n)) *
      (∫⁻ y in unitI, ENNReal.ofReal (weight y * y^n))) * mass) =
      2 * ∫⁻ u in unitI, ENNReal.ofReal (u^(2*n) * rawMix u) := by
  have h := transform (mass_finite hi) (fun t : ℝ => ENNReal.ofReal (t^n)) (by fun_prop)
  calc
    _ = (∫⁻ x in unitI, ∫⁻ y in unitI, W (1-x) * W y * ENNReal.ofReal ((x*y)^n)) * mass := by
      apply congrArg (· * mass)
      rw [← lintegral_mul_const _ (by unfold weight; fun_prop)]
      apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
      intro x hx
      dsimp only
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
      intro y hy
      dsimp only
      unfold W
      rw [mul_pow, ENNReal.ofReal_mul (weight_pos (flip_mem hx)).le,
        ENNReal.ofReal_mul (weight_pos hy).le, ENNReal.ofReal_mul (pow_nonneg hx.1.le n)]
      exact mul_mul_mul_comm _ _ _ _
    _ = 2 * ∫⁻ u in unitI, kernel u * ENNReal.ofReal ((u^2)^n) := h
    _ = _ := by
      apply congrArg ((2:ℝ≥0∞) * ·)
      apply setLIntegral_congr_fun (s := unitI) measurableSet_Ioo
      intro u hu
      dsimp only
      rw [pow_mul, ENNReal.ofReal_mul (pow_nonneg (sq_nonneg u) n), kernel_eq hi hu, mul_comm]

end Transform

open Transform

theorem rawMix_integrable (weight_int : IntegrableOn weight unitI)
    (weight_flip_int : IntegrableOn (fun x => weight (1-x)) unitI) :
    IntegrableOn rawMix unitI := by
  have h := powers weight_int 0
  simp only [pow_zero, mul_zero, mul_one, one_mul] at h
  have hf : (∫⁻ x in unitI, ENNReal.ofReal (weight (1-x))) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal weight_flip_int
      (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
        (fun x hx => (weight_pos (flip_mem hx)).le))]
    exact ENNReal.ofReal_ne_top
  have hm := mass_finite weight_int
  change (∫⁻ x in unitI, ENNReal.ofReal (weight (1-x))) * mass * mass =
    2 * (∫⁻ u in unitI, ENNReal.ofReal (rawMix u)) at h
  apply (lintegral_ofReal_ne_top_iff_integrable raw_measurable.aestronglyMeasurable
    (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo (fun _ hu => raw_nonneg hu))).mp
  intro e
  rw [e, ENNReal.mul_top (by norm_num : (2:ℝ≥0∞) ≠ 0)] at h
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hf hm) hm h

theorem rawMix_moment (weight_int : IntegrableOn weight unitI)
    (_weight_flip_int : IntegrableOn (fun x => weight (1-x)) unitI) (n : ℕ) :
    (∫ u in unitI, u^(2*n) * rawMix u) = (∫ z in unitI, weight z) / 2 * betaMoment n := by
  have h := congrArg ENNReal.toReal (powers weight_int n)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  unfold betaMoment
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun u => u^(2*n) * rawMix u)
        (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
          (fun u hu => mul_nonneg (pow_nonneg hu.1.le (2*n)) (raw_nonneg hu)))
        (by have := raw_measurable; fun_prop),
      integral_eq_lintegral_of_nonneg_ae (f := weight)
        (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo (fun z hz => (weight_pos hz).le))
        weight_int.1,
      integral_eq_lintegral_of_nonneg_ae (f := fun x => weight (1-x) * x^n)
        (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
          (fun x hx => mul_nonneg (weight_pos (flip_mem hx)).le (pow_nonneg hx.1.le n)))
        (by unfold weight; fun_prop),
      integral_eq_lintegral_of_nonneg_ae (f := fun y => weight y * y^n)
        (ae_restrict_of_forall_mem (s := unitI) measurableSet_Ioo
          (fun y hy => mul_nonneg (weight_pos hy).le (pow_nonneg hy.1.le n)))
        (by unfold weight; fun_prop)]
  unfold mass W at h
  linarith

end FloatingHexagon
