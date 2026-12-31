import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Uniqueness of a compact Stieltjes representation from an open energy interval.
The endpoints of [0,1] are included. Their atoms give the constant and reciprocal
terms respectively. No regularity assumption on the function being represented
is required. -/

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FloatingHexagon

def HasKernel (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ b ∂μ, b ∈ Icc 0 1) ∧
    ∀ h ∈ Ioo 0 M, f h = ∫ b, (1 - (1 - h / M) * b)⁻¹ ∂μ

variable {M : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem kernel_integrable (hM : 0 < M) (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1)
    {h : ℝ} (hh : 0 < h) : Integrable (fun b => (1 - (1 - h / M) * b)⁻¹) μ := by
  have hm : 0 < min 1 (h / M) := lt_min one_pos (div_pos hh hM)
  refine (integrable_const (min 1 (h / M))⁻¹).mono' (by fun_prop) ?_
  filter_upwards [hμ] with b hb
  have hd : min 1 (h / M) ≤ 1 - (1 - h / M) * b := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (h / M))
      (sub_nonneg.mpr hb.2), mul_le_mul_of_nonneg_right (min_le_right 1 (h / M)) hb.1]
  rw [Real.norm_of_nonneg (inv_pos.mpr (hm.trans_le hd)).le]
  exact inv_anti₀ hm hd

namespace CompactLaw

private def term (n : ℕ) (t b : ℝ) := b ^ n * (1 - t * b)⁻¹

private def tailMoment (μ : Measure ℝ) (n : ℕ) (t : ℝ) := ∫ b, term n t b ∂μ

private theorem bounded_term (n : ℕ) {t b : ℝ} (ht : t ∈ Ioo 0 1)
    (hb : b ∈ Icc 0 1) : ‖term n t b‖ ≤ (1 - t)⁻¹ := by
  have hp := sub_pos.mpr ht.2
  have hd : 1 - t ≤ 1 - t * b := sub_le_sub_left (mul_le_of_le_one_right ht.1.le hb.2) _
  have hd' := inv_pos.mpr (hp.trans_le hd)
  unfold term
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hb.1 _) hd'.le)]
  exact (mul_le_of_le_one_left hd'.le (pow_le_one₀ hb.1 hb.2)).trans (inv_anti₀ hp hd)

private theorem tail_limit (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (n : ℕ) :
    Tendsto (tailMoment μ n) (𝓝[>] 0) (𝓝 (∫ b, b ^ n ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := term n) (f := fun b => b ^ n) (fun _ => 2) ?_ ?_ (integrable_const _) ?_
  · apply Eventually.of_forall
    intro t
    unfold term
    fun_prop
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    filter_upwards [hμ] with b hb
    have hs : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith only [ht.2]⟩
    refine (bounded_term n hs hb).trans ?_
    have hm : 1 / 2 ≤ 1 - t := by linarith only [ht.2]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hm
  · apply ae_of_all
    intro b
    have hc : ContinuousAt (fun t => term n t b) 0 := by
      unfold term
      exact continuousAt_const.mul ((continuousAt_const.sub
        (continuousAt_id.mul continuousAt_const)).inv₀ (by simp))
    simpa [term, ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 0)

private theorem continuous_integrable (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hμ.mono hC)

private theorem tail_recurrence (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    tailMoment μ n t = (∫ b, b ^ n ∂μ) + t * tailMoment μ (n + 1) t := by
  have hi : Integrable (term (n + 1) t) μ := by
    refine (integrable_const (1 - t)⁻¹).mono' ?_
      (hμ.mono fun _ hb => bounded_term (n + 1) ht hb)
    unfold term
    fun_prop
  have hp : Integrable (fun b => b ^ n) μ := continuous_integrable hμ (continuous_id.pow n)
  unfold tailMoment
  rw [← integral_const_mul, ← integral_add hp (hi.const_mul t)]
  apply integral_congr_ae
  filter_upwards [hμ] with b hb
  have htb : 0 < 1 - t * b :=
    sub_pos.mpr ((mul_le_of_le_one_right ht.1.le hb.2).trans_lt ht.2)
  unfold term
  rw [pow_succ]
  field_simp
  ring

/-- Repeatedly take the value at zero and divide out one factor of t. -/
theorem all_moments (hM : 0 < M)
    (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (hν : ∀ᵐ b ∂ν, b ∈ Icc 0 1)
    (he : ∀ h ∈ Ioo 0 M, (∫ b, (1 - (1 - h / M) * b)⁻¹ ∂μ) =
      ∫ b, (1 - (1 - h / M) * b)⁻¹ ∂ν) (n : ℕ) :
    (∫ b, b ^ n ∂μ) = ∫ b, b ^ n ∂ν := by
  have hlim (i : ℕ) (hi : ∀ t ∈ Ioo 0 1, tailMoment μ i t = tailMoment ν i t) :
      (∫ b, b ^ i ∂μ) = ∫ b, b ^ i ∂ν := by
    have hae : tailMoment μ i =ᶠ[𝓝[>] 0] tailMoment ν i := by
      filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
      exact hi t ht
    exact tendsto_nhds_unique ((tail_limit hμ i).congr' hae) (tail_limit hν i)
  apply hlim
  induction n with
  | zero =>
    intro t ht
    have hx : M * (1 - t) ∈ Ioo 0 M :=
      ⟨mul_pos hM (sub_pos.mpr ht.2), mul_lt_of_lt_one_right hM (sub_lt_self _ ht.1)⟩
    have hz := he _ hx
    rw [mul_div_cancel_left₀ _ hM.ne', sub_sub_cancel] at hz
    simpa [tailMoment, term] using hz
  | succ n ih =>
    intro t ht
    have hs := ih t ht
    rw [tail_recurrence hμ n ht, tail_recurrence hν n ht, hlim n ih] at hs
    exact mul_left_cancel₀ ht.1.ne' (add_left_cancel hs)

private theorem same_expansion (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (hν : ∀ᵐ b ∂ν, b ∈ Icc 0 1)
    (he : ∀ n : ℕ, (∫ b, b ^ n ∂μ) = ∫ b, b ^ n ∂ν) (p : Polynomial ℝ) :
    (∫ b, p.eval b ∂μ) = ∫ b, p.eval b ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    rw [integral_add (continuous_integrable hμ p.continuous)
        (continuous_integrable hμ q.continuous),
      integral_add (continuous_integrable hν p.continuous)
        (continuous_integrable hν q.continuous), hp, hq]
  | monomial n c =>
    simp_rw [Polynomial.eval_monomial, integral_const_mul, he n]

private theorem same_tests (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (hν : ∀ᵐ b ∂ν, b ∈ Icc 0 1)
    (he : ∀ n : ℕ, (∫ b, b ^ n ∂μ) = ∫ b, b ^ n ∂ν)
    {f : ℝ → ℝ} (hf : Continuous f) : (∫ b, f b ∂μ) = ∫ b, f b ∂ν := by
  by_contra hn
  let z := (∫ b, f b ∂μ) - ∫ b, f b ∂ν
  have hz : z ≠ 0 := sub_ne_zero.mpr hn
  let r := μ.real univ + ν.real univ
  have hr : 0 < r + 1 := by unfold r; positivity
  let ε := ‖z‖ / (r + 1)
  have hε := div_pos (norm_pos_iff.mpr hz) hr
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε hε
  have hb (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ b ∂ρ, b ∈ Icc 0 1) :
      ‖(∫ b, p.eval b ∂ρ) - ∫ b, f b ∂ρ‖ ≤ ρ.real univ * ε := by
    rw [← integral_sub (continuous_integrable hρ p.continuous)
        (continuous_integrable hρ hf)]
    calc
      _ ≤ ∫ _ : ℝ, ε ∂ρ := by
        refine norm_integral_le_of_norm_le (integrable_const ε) ?_
        filter_upwards [hρ] with x hx
        rw [Real.norm_eq_abs]
        exact (hp x hx).le
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hm := same_expansion hμ hν he p
  have hb' : ‖z‖ ≤ r * ε := by
    change ‖(∫ b, f b ∂μ) - ∫ b, f b ∂ν‖ ≤ (μ.real univ + ν.real univ) * ε
    rw [add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ b, p.eval b ∂μ) _).trans ?_
    apply add_le_add
    · rw [norm_sub_rev]
      exact hb μ hμ
    · rw [hm]
      exact hb ν hν
  have hlt : r * ε < (r + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one _) hε
  rw [show (r + 1) * ε = ‖z‖ from mul_div_cancel₀ _ hr.ne'] at hlt
  exact hb'.not_gt hlt

private theorem same_closed (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (hν : ∀ᵐ b ∂ν, b ∈ Icc 0 1)
    (he : ∀ n : ℕ, (∫ b, b ^ n ∂μ) = ∫ b, b ^ n ∂ν)
    {s : Set ℝ} (hs : IsClosed s) : μ s = ν s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let q := fun x => (1 + Metric.infDist x s)⁻¹
  have hpos (x : ℝ) : 0 < 1 + Metric.infDist x s :=
    add_pos_of_pos_of_nonneg zero_lt_one Metric.infDist_nonneg
  have hq (x : ℝ) : 0 ≤ q x := (inv_pos.mpr (hpos x)).le
  have hlu (x : ℝ) : q x ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right Metric.infDist_nonneg)
  have hc : Continuous q :=
    (continuous_const.add (Metric.continuous_infDist_pt s)).inv₀ fun x => (hpos x).ne'
  have hl (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Tendsto (fun n : ℕ => ∫ x, q x ^ n ∂ρ) atTop (𝓝 (ρ.real s)) := by
    rw [← integral_indicator_one hs.measurableSet]
    refine tendsto_integral_of_dominated_convergence
      (F := fun n x => q x ^ n) (f := s.indicator (fun _ : ℝ => (1 : ℝ)))
      (fun _ => 1) (fun n => (hc.pow n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (pow_nonneg (hq x) n)]
      exact pow_le_one₀ (hq x) (hlu x)
    · apply ae_of_all
      intro x
      by_cases hx : x ∈ s
      · simp only [q, Metric.infDist_zero_of_mem hx, add_zero, inv_one, one_pow, indicator_of_mem hx]
        exact tendsto_const_nhds
      · have hlt : q x < 1 := inv_lt_one_of_one_lt₀
          (lt_add_of_pos_right _ ((hs.notMem_iff_infDist_pos hne).mp hx))
        rw [indicator_of_notMem hx]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (hq x) hlt
  have heq : μ.real s = ν.real s := by
    refine tendsto_nhds_unique ((hl μ).congr' ?_) (hl ν)
    exact Eventually.of_forall fun n : ℕ => same_tests hμ hν he (hc.pow n)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp heq

end CompactLaw

theorem kernel_measure_unique (hM : 0 < M)
    (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (hν : ∀ᵐ b ∂ν, b ∈ Icc 0 1)
    (he : ∀ h ∈ Ioo 0 M, (∫ b, (1 - (1 - h / M) * b)⁻¹ ∂μ) =
      ∫ b, (1 - (1 - h / M) * b)⁻¹ ∂ν) : μ = ν := by
  have hm := CompactLaw.all_moments hM hμ hν he
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · exact fun _ hs => CompactLaw.same_closed hμ hν hm hs
  · exact CompactLaw.same_closed hμ hν hm isClosed_univ
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed]

theorem kernel_unique (hM : 0 < M)
    (hμ : ∀ᵐ b ∂μ, b ∈ Icc 0 1) (hν : ∀ᵐ b ∂ν, b ∈ Icc 0 1)
    (he : ∀ h ∈ Ioo 0 M, (∫ b, (1 - (1 - h / M) * b)⁻¹ ∂μ) =
      ∫ b, (1 - (1 - h / M) * b)⁻¹ ∂ν) (h : ℝ) (_hh : 0 < h) :
    (∫ b, (1 - (1 - h / M) * b)⁻¹ ∂μ) = ∫ b, (1 - (1 - h / M) * b)⁻¹ ∂ν := by
  rw [kernel_measure_unique hM hμ hν he]

end FloatingHexagon
