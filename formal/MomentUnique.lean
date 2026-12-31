import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
Integrable functions on a bounded positive interval are determined almost
everywhere by their even moments. No endpoint regularity is required.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace FloatingHexagon

private theorem mul_test_integrable {M : ℝ} {d φ : ℝ → ℝ}
    (hd : IntegrableOn d (Ioo 0 M)) (hφ : Continuous φ) :
    Integrable (fun h => φ h * d h) (volume.restrict (Ioo 0 M)) :=
  IntegrableOn.continuousOn_mul_of_subset hφ.continuousOn hd isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self

private theorem even_poly_zero {M : ℝ} {d : ℝ → ℝ} (hd : IntegrableOn d (Ioo 0 M))
    (hm : ∀ n : ℕ, (∫ h in Ioo 0 M, h^(2*n) * d h) = 0)
    (p : Polynomial ℝ) : (∫ h in Ioo 0 M, p.eval (h^2) * d h) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add, add_mul]
    have hc (r : Polynomial ℝ) : Continuous (fun h : ℝ => r.eval (h^2)) :=
      r.continuous.comp (continuous_id.pow 2)
    rw [integral_add (mul_test_integrable hd (hc p)) (mul_test_integrable hd (hc q)),
      hp, hq, add_zero]
  | monomial n c =>
    simp_rw [Polynomial.eval_monomial, ← pow_mul, mul_assoc]
    rw [integral_const_mul, hm n, mul_zero]

/-- Approximate φ at the positive square root to use just the even moments. -/
private theorem even_test_zero {M : ℝ} (hM : 0 < M)
    {d : ℝ → ℝ} (hd : IntegrableOn d (Ioo 0 M))
    (hm : ∀ n : ℕ, (∫ h in Ioo 0 M, h^(2*n) * d h) = 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : (∫ h in Ioo 0 M, φ h * d h) = 0 := by
  let A := ∫ h in Ioo 0 M, φ h * d h
  let B := ∫ h in Ioo 0 M, ‖d h‖
  change A = 0
  by_contra hA
  have hB : 0 < B + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) zero_lt_one
  let ε := ‖A‖ / (B + 1)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hA) hB
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (M^2)
    (fun x => φ (Real.sqrt x)) (hφ.comp Real.continuous_sqrt).continuousOn ε hε
  have hc : Continuous (fun h : ℝ => p.eval (h^2)) :=
    p.continuous.comp (continuous_id.pow 2)
  have hd' : Integrable d (volume.restrict (Ioo 0 M)) := hd
  have hbound : ‖A‖ ≤ ε * B := by
    calc
      ‖A‖ = ‖∫ h in Ioo 0 M, φ h * d h - p.eval (h^2) * d h‖ := by
        rw [integral_sub (mul_test_integrable hd hφ) (mul_test_integrable hd hc),
          even_poly_zero hd hm p, sub_zero]
      _ ≤ ∫ h in Ioo 0 M, ε * ‖d h‖ := by
        apply norm_integral_le_of_norm_le (hd'.norm.const_mul ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
        have hx := hp (h^2) ⟨sq_nonneg _, (sq_le_sq₀ hh.1.le hM.le).2 hh.2.le⟩
        rw [Real.sqrt_sq hh.1.le] at hx
        exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
      _ = ε * B := by rw [integral_const_mul]
  exact (not_lt_of_ge hbound) (calc
    ε * B < ε * (B + 1) := mul_lt_mul_of_pos_left (lt_add_one B) hε
    _ = ‖A‖ := div_mul_cancel₀ _ hB.ne')

/-- Powers of a continuous function in [0,1] approximate a closed set
indicator. Passing to the limit needs only integrability of d. -/
private theorem ae_zero_of_test_zero {M : ℝ} {d : ℝ → ℝ} (hd : IntegrableOn d (Ioo 0 M))
    (ht : ∀ {φ : ℝ → ℝ}, Continuous φ → (∫ h in Ioo 0 M, φ h * d h) = 0) :
    d =ᵐ[volume.restrict (Ioo 0 M)] 0 := by
  have hd' : Integrable d (volume.restrict (Ioo 0 M)) := hd
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hd' ?_
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let q (x : ℝ) := (1 + Metric.infDist x s)⁻¹
  have hpos (x : ℝ) : 0 < 1 + Metric.infDist x s :=
    add_pos_of_pos_of_nonneg zero_lt_one Metric.infDist_nonneg
  have hq (x : ℝ) : 0 ≤ q x := (inv_pos.mpr (hpos x)).le
  have hle (x : ℝ) : q x ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right Metric.infDist_nonneg)
  have hc (n : ℕ) : Continuous (fun x => q x ^ n) :=
    ((continuous_const.add (Metric.continuous_infDist_pt s)).inv₀
      (fun x => (hpos x).ne')).pow n
  have hlim : Tendsto (fun n : ℕ => ∫ x in Ioo 0 M, q x ^ n * d x) atTop
      (𝓝 (∫ x in Ioo 0 M, s.indicator d x)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun n x => q x ^ n * d x) (f := s.indicator d) (fun x => ‖d x‖)
      (fun n => (mul_test_integrable hd (hc n)).aestronglyMeasurable)
      hd'.norm ?_ ?_
    · intro n
      apply ae_of_all
      intro x
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hq x) n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hq x) (hle x))
    · apply ae_of_all
      intro x
      by_cases hx : x ∈ s
      · simp only [q, Metric.infDist_zero_of_mem hx, add_zero, inv_one, one_pow,
          one_mul, indicator_of_mem hx]
        exact tendsto_const_nhds
      · have hx' : q x < 1 := inv_lt_one_of_one_lt₀
          (lt_add_of_pos_right _ ((hs.notMem_iff_infDist_pos hne).mp hx))
        simpa [hx] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hq x) hx').mul_const (d x)
  rw [integral_indicator hs.measurableSet] at hlim
  exact tendsto_nhds_unique hlim (by simp only [ht (hc _)]; exact tendsto_const_nhds)

/-- On a bounded positive interval, equality of every even moment (including
order zero) determines an integrable density up to a null set. -/
theorem even_unique {M : ℝ} (hM : 0 < M) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 M)) (hg : IntegrableOn g (Ioo 0 M))
    (heq : ∀ n : ℕ, (∫ h in Ioo 0 M, h^(2*n) * f h) = ∫ h in Ioo 0 M, h^(2*n) * g h) :
    f =ᵐ[volume.restrict (Ioo 0 M)] g := by
  have hd : IntegrableOn (fun h => f h - g h) (Ioo 0 M) := hf.sub hg
  have hm (n : ℕ) : (∫ h in Ioo 0 M, h^(2*n) * (f h - g h)) = 0 := by
    have hc : Continuous (fun h : ℝ => h^(2*n)) := continuous_id.pow _
    simp_rw [mul_sub]
    rw [integral_sub (mul_test_integrable hf hc) (mul_test_integrable hg hc), heq n, sub_self]
  have hz := ae_zero_of_test_zero hd (fun hφ => even_test_zero hM hd hm hφ)
  filter_upwards [hz] with h hh
  exact sub_eq_zero.mp hh

end FloatingHexagon
