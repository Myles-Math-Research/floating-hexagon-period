import PeriodClaim
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The compact Stieltjes kernel in the original energy variable.
All differentiations are on open sets. In particular, the values assigned to a
physical period outside its regular energy interval are irrelevant.
The two moments rule out the equality case of the curvature inequality. -/

open MeasureTheory Filter Set Real
open scoped Topology

noncomputable section
namespace FloatingHexagon

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M A h : ℝ} {T : ℝ → ℝ}

namespace KernelLaw

theorem not_point (k : KernelLaw μ) (c : ℝ) : ¬ (∀ᵐ b ∂μ, b = c) := by
  intro h
  have m : (∫ b, b ∂μ) = c := by
    calc
      _ = ∫ _ : ℝ, c ∂μ := integral_congr_ae h
      _ = c := by simp
  have s : (∫ b, b ^ 2 ∂μ) = c ^ 2 := by
    calc
      _ = ∫ _ : ℝ, c ^ 2 ∂μ :=
        integral_congr_ae (h.mono fun b hb => congrArg (fun x : ℝ => x ^ 2) hb)
      _ = c ^ 2 := by simp
  rw [k.mean] at m
  rw [k.second, ← m] at s
  norm_num at s

private theorem pos_integral {f : ℝ → ℝ} (hf : Integrable f μ)
    (hp : ∀ᵐ b ∂μ, 0 < f b) : 0 < ∫ b, f b ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := hp.mono fun b hb => hb.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp he.symm
  obtain ⟨b, hb, eb⟩ := (hp.and hz).exists
  exact hb.ne' eb

private def den (M h b : ℝ) : ℝ := 1 - (1 - h / M) * b

private def atom (M : ℝ) (n : ℕ) (h b : ℝ) : ℝ :=
  (b / M) ^ n * (den M h b)⁻¹ ^ (n + 1)

private def majorant (M : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (1 / M) ^ n * (min 1 (y / M))⁻¹ ^ (n + 1)

private def moment (μ : Measure ℝ) (M : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  ∫ b, atom M n h b ∂μ

private theorem den_pos (hM : 0 < M) (hh : 0 < h) {b : ℝ} (hb : 0 < b ∧ b < 1) :
    0 < den M h b := by
  unfold den
  rw [show 1 - (1 - h / M) * b = 1 - b + h / M * b by ring]
  exact add_pos (sub_pos.mpr hb.2) (mul_pos (div_pos hh hM) hb.1)

private theorem atom_pos (hM : 0 < M) (n : ℕ) (hh : 0 < h) {b : ℝ}
    (hb : 0 < b ∧ b < 1) : 0 < atom M n h b :=
  mul_pos (pow_pos (div_pos hb.1 hM) _) (pow_pos (inv_pos.mpr (den_pos hM hh hb)) _)

private theorem atom_bound (hM : 0 < M) (n : ℕ) {y : ℝ} (hy : 0 < y)
    (hyh : y ≤ h) {b : ℝ} (hb : 0 < b ∧ b < 1) :
    ‖atom M n h b‖ ≤ majorant M n y := by
  have hmin : 0 < min 1 (y / M) := lt_min one_pos (div_pos hy hM)
  have hr : min 1 (y / M) ≤ h / M :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right hyh hM.le)
  have hd : min 1 (y / M) ≤ den M h b := by
    unfold den
    linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (y / M))
      (sub_nonneg.mpr hb.2.le), mul_le_mul_of_nonneg_right hr hb.1.le]
  rw [Real.norm_eq_abs, abs_of_pos (atom_pos hM n (hy.trans_le hyh) hb)]
  exact mul_le_mul
    (pow_le_pow_left₀ (div_pos hb.1 hM).le (div_le_div_of_nonneg_right hb.2.le hM.le) n)
    (pow_le_pow_left₀ (inv_pos.mpr (hmin.trans_le hd)).le (inv_anti₀ hmin hd) _)
    (pow_pos (inv_pos.mpr (hmin.trans_le hd)) _).le (pow_pos (div_pos one_pos hM) _).le

private theorem measurable_atom (M : ℝ) (n : ℕ) (h : ℝ) :
    Measurable (atom M n h) := by
  unfold atom den
  exact ((measurable_id.div_const M).pow_const n).mul
    ((measurable_const.sub (measurable_const.mul measurable_id)).inv.pow_const (n + 1))

private theorem atom_integrable (k : KernelLaw μ) (hM : 0 < M) (n : ℕ) (hh : 0 < h) :
    Integrable (atom M n h) μ :=
  (integrable_const (majorant M n h)).mono' (measurable_atom M n h).aestronglyMeasurable
    (k.support.mono fun _ hb => atom_bound hM n hh le_rfl hb)

theorem integrable (k : KernelLaw μ) (hM : 0 < M) (hh : 0 < h) :
    Integrable (fun b => (1 - (1 - h / M) * b)⁻¹) μ := by
  have hi : Integrable (fun b => atom M 0 h b) μ := k.atom_integrable hM 0 hh
  simpa [atom, den] using hi

private theorem moment_pos (k : KernelLaw μ) (hM : 0 < M) (n : ℕ) (hh : 0 < h) :
    0 < moment μ M n h :=
  pos_integral (k.atom_integrable hM n hh) (k.support.mono fun _ hb => atom_pos hM n hh hb)

private theorem atom_deriv (hM : 0 < M) (n : ℕ) (hh : 0 < h) {b : ℝ}
    (hb : 0 < b ∧ b < 1) :
    HasDerivAt (fun x => atom M n x b) (-((n : ℝ) + 1) * atom M (n + 1) h b) h := by
  have hd : HasDerivAt (fun x => den M x b) (b / M) h := by
    rw [show b / M = -(-(1 / M) * b) by ring]
    exact ((((hasDerivAt_id' h).div_const M).const_sub 1).mul_const b).const_sub 1
  have hp := den_pos hM hh hb
  have hi := ((hd.inv hp.ne').pow (n + 1)).const_mul ((b / M) ^ n)
  convert! hi using 1
  simp only [atom, Pi.inv_apply, Nat.cast_succ, Nat.add_sub_cancel, pow_succ,
    div_eq_mul_inv, inv_pow]
  ring

private theorem moment_deriv (k : KernelLaw μ) (hM : 0 < M) (n : ℕ) (hh : 0 < h) :
    HasDerivAt (moment μ M n) (-((n : ℝ) + 1) * moment μ M (n + 1) h) h := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := atom M n)
    (F' := fun x b => -((n : ℝ) + 1) * atom M (n + 1) x b)
    (bound := fun _ => ((n : ℝ) + 1) * majorant M (n + 1) (h / 2))
    (Ioi_mem_nhds (half_lt_self hh))
    (Eventually.of_forall fun x => (measurable_atom M n x).aestronglyMeasurable)
    (k.atom_integrable hM n hh)
    ((measurable_const.mul (measurable_atom M (n + 1) h)).aestronglyMeasurable)
    (by
      filter_upwards [k.support] with b hb
      intro x hx
      rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left
        (atom_bound hM (n + 1) (half_pos hh) (le_of_lt hx) hb) (by positivity))
    (integrable_const _)
    (by
      filter_upwards [k.support] with b hb
      exact fun x hx => atom_deriv hM n ((half_pos hh).trans hx) hb)
  simpa only [moment, integral_const_mul] using! hd.2

private theorem moment_diff_pos (k : KernelLaw μ) (hM : 0 < M) (n : ℕ) (hh : 0 < h) :
    0 < moment μ M n h - h * moment μ M (n + 1) h := by
  have hp := k.atom_integrable hM n hh
  have hq := (k.atom_integrable hM (n + 1) hh).const_mul h
  unfold moment
  rw [← integral_const_mul, ← integral_sub hp hq]
  refine pos_integral (hp.sub hq) ?_
  filter_upwards [k.support] with b hb
  have hd := den_pos hM hh hb
  have eq : atom M n h b - h * atom M (n + 1) h b =
      atom M n h b * (1 - b) * (den M h b)⁻¹ := by
    have hd1 : 1 - b = den M h b - h * (b / M) := by unfold den; ring
    rw [hd1]
    simp only [atom, pow_succ]
    have hid : den M h b * (den M h b)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    linear_combination - ((b / M) ^ n * (den M h b)⁻¹ ^ n * (den M h b)⁻¹) * hid
  change 0 < atom M n h b - h * atom M (n + 1) h b
  rw [eq]
  exact mul_pos (mul_pos (atom_pos hM n hh hb) (sub_pos.mpr hb.2)) (inv_pos.mpr hd)

/-- At fixed positive energy the ratio of successive atoms separates the parameters. -/
private theorem ratio_injective (hM : 0 < M) (hh : 0 < h)
    {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (e : (x / M) * (den M h x)⁻¹ = (y / M) * (den M h y)⁻¹) : x = y := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (den_pos hM hh hx).ne'
    (den_pos hM hh hy).ne'] at e
  have he : x / M * den M h y - y / M * den M h x = (x - y) / M := by
    unfold den
    ring
  rw [e, sub_self] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hM.ne')

private theorem square_integral_pos (k : KernelLaw μ) (hM : 0 < M) (n : ℕ)
    (hh : 0 < h) (c : ℝ) :
    0 < moment μ M (n + 2) h - 2 * c * moment μ M (n + 1) h + c ^ 2 * moment μ M n h := by
  let f := fun b => atom M (n + 2) h b - 2 * c * atom M (n + 1) h b + c ^ 2 * atom M n h b
  have hp := k.atom_integrable hM (n + 2) hh
  have hq := (k.atom_integrable hM (n + 1) hh).const_mul (2 * c)
  have hr := (k.atom_integrable hM n hh).const_mul (c ^ 2)
  have hi : Integrable f μ := (hp.sub hq).add hr
  have he (b : ℝ) : f b = atom M n h b * ((b / M) * (den M h b)⁻¹ - c) ^ 2 := by
    simp only [f, atom, pow_succ]
    ring
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [k.support] with b hb
    change 0 ≤ f b
    rw [he]
    exact mul_nonneg (atom_pos hM n hh hb).le (sq_nonneg _)
  have hf : (∫ b, f b ∂μ) =
      moment μ M (n + 2) h - 2 * c * moment μ M (n + 1) h + c ^ 2 * moment μ M n h := by
    unfold f moment
    have hpq : Integrable (fun b => atom M (n + 2) h b - 2 * c * atom M (n + 1) h b) μ :=
      hp.sub hq
    rw [integral_add hpq hr, integral_sub hp hq, integral_const_mul, integral_const_mul]
  rw [← hf]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq.symm
  have hm : ∀ᵐ b ∂μ, (0 < b ∧ b < 1) ∧ (b / M) * (den M h b)⁻¹ = c := by
    filter_upwards [k.support, hz] with b hb eb
    change f b = 0 at eb
    rw [he, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at eb
    exact ⟨hb, eb.resolve_left (atom_pos hM n hh hb).ne'⟩
  obtain ⟨b, hb, eb⟩ := hm.exists
  exact k.not_point b (hm.mono fun _ hx => ratio_injective hM hh hx.1 hb (hx.2.trans eb.symm))

private theorem moment_gap (k : KernelLaw μ) (hM : 0 < M) (n : ℕ) (hh : 0 < h) :
    (moment μ M (n + 1) h) ^ 2 < moment μ M n h * moment μ M (n + 2) h := by
  have h0 := k.moment_pos hM n hh
  have hp := k.square_integral_pos hM n hh (moment μ M (n + 1) h / moment μ M n h)
  field_simp at hp
  nlinarith only [hp]

section OpenSet

variable {D : Set ℝ} (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A)
    (hD : IsOpen D) (hpos : ∀ h ∈ D, 0 < h)
    (hT : ∀ h ∈ D, T h = mix μ M A h)

include k hM hD hpos hT

private theorem iter_formula (n : ℕ) :
    ∀ h ∈ D, iteratedDeriv n T h =
      A * (-1 : ℝ) ^ n * (n.factorial : ℝ) * moment μ M n h := by
  induction n with
  | zero =>
    intro h hh
    simp [hT h hh, moment, mix, atom, den]
  | succ n ih =>
    intro h hh
    have he : iteratedDeriv n T =ᶠ[𝓝 h]
        (fun x => A * (-1 : ℝ) ^ n * (n.factorial : ℝ) * moment μ M n x) := by
      filter_upwards [hD.mem_nhds hh] with x hx
      exact ih x hx
    have hd := (k.moment_deriv hM n (hpos h hh)).const_mul (A * (-1 : ℝ) ^ n * n.factorial)
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, Nat.factorial_succ, pow_succ]
    push_cast
    ring

theorem first_derivative (h : ℝ) (hh : h ∈ D) :
    deriv T h = -(A / M) * ∫ b, b * ((1 - (1 - h / M) * b)⁻¹ ^ 2) ∂μ := by
  have e1 := k.iter_formula hM hD hpos hT 1 h hh
  have he : moment μ M 1 h = (∫ b, b * ((1 - (1 - h / M) * b)⁻¹ ^ 2) ∂μ) / M := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    unfold atom den
    ring
  rw [he, iteratedDeriv_one] at e1
  rw [e1]
  norm_num
  ring

include hA

theorem alternating (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n T h := by
  rw [k.iter_formula hM hD hpos hT n h hh]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hp := k.moment_pos hM n (hpos h hh)
  rw [show (-1 : ℝ) ^ n * (A * (-1) ^ n * n.factorial * moment μ M n h) =
      A * n.factorial * moment μ M n h by
    rw [show (-1 : ℝ) ^ n * (A * (-1) ^ n * n.factorial * moment μ M n h) =
        ((-1 : ℝ) ^ n * (-1) ^ n) * (A * n.factorial * moment μ M n h) by ring,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]]
  exact mul_pos (mul_pos hA hf) hp

theorem differentiable (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    DifferentiableAt ℝ (iteratedDeriv n T) h := by
  have hs := k.alternating hM hA hD hpos hT (n + 1) h hh
  rw [iteratedDeriv_succ] at hs
  exact differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hs.ne')

theorem gap (h : ℝ) (hh : h ∈ D) :
    2 * (deriv T h) ^ 2 < T h * deriv (deriv T) h := by
  have e0 := k.iter_formula hM hD hpos hT 0 h hh
  have e1 := k.iter_formula hM hD hpos hT 1 h hh
  have e2 := k.iter_formula hM hD hpos hT 2 h hh
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ] at e2
  norm_num [Nat.factorial] at e0 e1 e2
  have hp := k.moment_gap hM 0 (hpos h hh)
  rw [e0, e1, e2]
  convert! mul_lt_mul_of_pos_left hp (show 0 < (2 : ℝ) * A ^ 2 by positivity) using 1 <;> ring

theorem weighted_pos (h : ℝ) (hh : h ∈ D) :
    0 < deriv (fun x => x * T x) h := by
  have ed : DifferentiableAt ℝ T h := by
    simpa using k.differentiable hM hA hD hpos hT 0 h hh
  have e0 := k.iter_formula hM hD hpos hT 0 h hh
  have e1 := k.iter_formula hM hD hpos hT 1 h hh
  norm_num at e0 e1
  rw [((hasDerivAt_id' h).fun_mul ed.hasDerivAt).deriv, e0, e1]
  convert! mul_pos hA (k.moment_diff_pos hM 0 (hpos h hh)) using 1
  ring

theorem decreasing (hcv : Convex ℝ D) : StrictAntiOn T D := by
  refine strictAntiOn_of_deriv_neg hcv ?_ ?_
  · intro h hh
    have ed : DifferentiableAt ℝ T h := by
      simpa using k.differentiable hM hA hD hpos hT 0 h hh
    exact ed.continuousAt.continuousWithinAt
  · intro h hh
    simpa using k.alternating hM hA hD hpos hT 1 h (interior_subset hh)

private theorem freq_hasDerivAt (h : ℝ) (hh : h ∈ D) :
    HasDerivAt (fun x => 2 * π / T x) (2 * π * (-deriv T h / T h ^ 2)) h := by
  have hp : 0 < T h := by
    simpa using k.alternating hM hA hD hpos hT 0 h hh
  have hd : DifferentiableAt ℝ T h := by
    simpa using k.differentiable hM hA hD hpos hT 0 h hh
  simp only [div_eq_mul_inv]
  simpa only [div_eq_mul_inv] using! (hd.hasDerivAt.inv hp.ne').const_mul (2 * π)

theorem freq_deriv_pos (h : ℝ) (hh : h ∈ D) :
    0 < deriv (fun x => 2 * π / T x) h := by
  have hp : 0 < T h := by
    simpa using k.alternating hM hA hD hpos hT 0 h hh
  have hn : deriv T h < 0 := by
    simpa using k.alternating hM hA hD hpos hT 1 h hh
  rw [(k.freq_hasDerivAt hM hA hD hpos hT h hh).deriv]
  exact mul_pos (mul_pos two_pos pi_pos) (div_pos (neg_pos.mpr hn) (pow_pos hp 2))

theorem freq_deriv2_neg (h : ℝ) (hh : h ∈ D) :
    deriv (deriv (fun x => 2 * π / T x)) h < 0 := by
  have hp : 0 < T h := by
    simpa using k.alternating hM hA hD hpos hT 0 h hh
  have hd : DifferentiableAt ℝ T h := by
    simpa using k.differentiable hM hA hD hpos hT 0 h hh
  have hd' : DifferentiableAt ℝ (deriv T) h := by
    simpa using k.differentiable hM hA hD hpos hT 1 h hh
  have he : deriv (fun x => 2 * π / T x) =ᶠ[𝓝 h]
      (fun x => 2 * π * (-deriv T x / T x ^ 2)) := by
    filter_upwards [hD.mem_nhds hh] with x hx
    exact (k.freq_hasDerivAt hM hA hD hpos hT x hx).deriv
  have hf := (hd'.hasDerivAt.fun_neg.fun_div (hd.hasDerivAt.fun_pow 2)
    (show T h ^ 2 ≠ 0 from pow_ne_zero 2 hp.ne')).const_mul (2 * π)
  rw [he.deriv_eq, hf.deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  refine mul_neg_of_pos_of_neg (mul_pos two_pos pi_pos) (div_neg_of_neg_of_pos ?_
    (pow_pos (pow_pos hp 2) 2))
  linarith only [mul_lt_mul_of_pos_left (k.gap hM hA hD hpos hT h hh) hp]

theorem freq_increasing (hcv : Convex ℝ D) :
    StrictMonoOn (fun x => 2 * π / T x) D :=
  strictMonoOn_of_deriv_pos hcv
    (fun x hx => (k.freq_hasDerivAt hM hA hD hpos hT x hx).continuousAt.continuousWithinAt)
    (fun x hx => k.freq_deriv_pos hM hA hD hpos hT x (interior_subset hx))

theorem freq_concave (hcv : Convex ℝ D) :
    StrictConcaveOn ℝ D (fun x => 2 * π / T x) :=
  strictConcaveOn_of_deriv2_neg' hcv
    (fun x hx => (k.freq_hasDerivAt hM hA hD hpos hT x hx).continuousAt.continuousWithinAt)
    (fun x hx => k.freq_deriv2_neg hM hA hD hpos hT x hx)

theorem weighted_increasing (hcv : Convex ℝ D) :
    StrictMonoOn (fun x => x * T x) D := by
  refine strictMonoOn_of_deriv_pos hcv ?_ ?_
  · intro x hx
    have hp := k.weighted_pos hM hA hD hpos hT x hx
    exact (differentiableAt_of_deriv_ne_zero hp.ne').continuousAt.continuousWithinAt
  · exact fun x hx => k.weighted_pos hM hA hD hpos hT x (interior_subset hx)

private theorem weighted_iter (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    iteratedDeriv (n + 1) (fun x => x * T x) h =
      ((n : ℝ) + 1) * iteratedDeriv n T h + h * iteratedDeriv (n + 1) T h := by
  have hd (j : ℕ) (x : ℝ) (hx : x ∈ D) :
      HasDerivAt (iteratedDeriv j T) (iteratedDeriv (j + 1) T x) x := by
    rw [iteratedDeriv_succ]
    exact (k.differentiable hM hA hD hpos hT j x hx).hasDerivAt
  induction n generalizing h with
  | zero =>
    have h0 : HasDerivAt T (deriv T h) h := by simpa using hd 0 h hh
    simpa using ((hasDerivAt_id' h).fun_mul h0).deriv
  | succ n ih =>
    have he : iteratedDeriv (n + 1) (fun x => x * T x) =ᶠ[𝓝 h]
        (fun x => ((n : ℝ) + 1) * iteratedDeriv n T x + x * iteratedDeriv (n + 1) T x) := by
      filter_upwards [hD.mem_nhds hh] with x hx
      exact ih x hx
    have hdiff := ((hd n h hh).const_mul ((n : ℝ) + 1)).fun_add
      ((hasDerivAt_id' h).fun_mul (hd (n + 1) h hh))
    rw [iteratedDeriv_succ, he.deriv_eq, hdiff.deriv, Nat.cast_succ]
    ring

/-- The derivative of the energy times the period is strictly completely monotone. -/
theorem weighted_alternating (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv (n + 1) (fun x => x * T x) h := by
  rw [k.weighted_iter hM hA hD hpos hT n h hh, k.iter_formula hM hD hpos hT n h hh,
    k.iter_formula hM hD hpos hT (n + 1) h hh, Nat.factorial_succ, pow_succ (-1 : ℝ)]
  push_cast
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hs : 0 < ((-1 : ℝ) ^ n) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hm := k.moment_diff_pos hM n (hpos h hh)
  have hp := mul_pos (mul_pos (mul_pos (mul_pos hA hs) hf) (show (0 : ℝ) < n + 1 by positivity)) hm
  convert! hp using 1
  ring

end OpenSet

theorem mix_continuousAt (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A) (hh : 0 < h) :
    ContinuousAt (mix μ M A) h := by
  have he : ∀ x ∈ Ioi (0 : ℝ), mix μ M A x = mix μ M A x := fun _ _ => rfl
  have hd := k.differentiable hM hA isOpen_Ioi (fun _ hx => hx) he 0 h hh
  simpa using hd.continuousAt

theorem mix_continuousOn (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A) :
    ContinuousOn (mix μ M A) (Ioi 0) :=
  fun _ hh => (k.mix_continuousAt hM hA hh).continuousWithinAt

theorem mix_bounds (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A) (hh : h ∈ Ioo 0 M) :
    A < mix μ M A h ∧ mix μ M A h < A * M / h := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < x := fun _ hx => hx
  have he : ∀ x ∈ Ioi (0 : ℝ), mix μ M A x = mix μ M A x := fun _ _ => rfl
  have htop : mix μ M A M = A := by simp [mix, div_self hM.ne']
  have hlo := k.decreasing hM hA isOpen_Ioi hpos he (convex_Ioi _) hh.1 hM hh.2
  have hhi := k.weighted_increasing hM hA isOpen_Ioi hpos he (convex_Ioi _) hh.1 hM hh.2
  dsimp only at hhi
  rw [htop] at hlo hhi
  exact ⟨hlo, (lt_div_iff₀ hh.1).mpr (by linarith only [hhi])⟩

/-- Peak values test both the time factor and the linear normalization of energy. -/
theorem mix_peak (k : KernelLaw μ) (hM : 0 < M) (A : ℝ) :
    mix μ M A M = A ∧ deriv (mix μ M A) M = -(A * (5 / 9)) / M ∧
      deriv (deriv (mix μ M A)) M = 2 * A * (31 / 81) / M ^ 2 := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < x := fun _ hx => hx
  have he : ∀ x ∈ Ioi (0 : ℝ), mix μ M A x = mix μ M A x := fun _ _ => rfl
  have e1 := k.iter_formula hM isOpen_Ioi hpos he 1 M hM
  have e2 := k.iter_formula hM isOpen_Ioi hpos he 2 M hM
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ] at e2
  have m1 : moment μ M 1 M = (5 / 9) / M := by
    simp only [moment, atom, den, div_self hM.ne', sub_self, zero_mul, sub_zero, inv_one,
      one_pow, pow_one, mul_one, integral_div, k.mean]
  have m2 : moment μ M 2 M = (31 / 81) / M ^ 2 := by
    simp only [moment, atom, den, div_self hM.ne', sub_self, zero_mul, sub_zero, inv_one,
      one_pow, mul_one, div_pow, integral_div, k.second]
  norm_num [Nat.factorial, m1, m2] at e1 e2
  refine ⟨by simp [mix, div_self hM.ne'], ?_, ?_⟩
  · rw [e1]
    ring
  · rw [e2]
    ring

section WeightedKernel

variable {Ω : Type*} {B w : Ω → ℝ}

private def squareAtom (B w : Ω → ℝ) (M : ℝ) (n : ℕ) (h : ℝ) (p : Ω) : ℝ :=
  w p * (den M h (B p))⁻¹ * atom M n h (B p)

private theorem squareAtom_pos (hM : 0 < M) (n : ℕ) (hh : 0 < h)
    {p : Ω} (hb : 0 < B p ∧ B p < 1) (hw : 0 < w p ∧ w p ≤ 1) :
    0 < squareAtom B w M n h p :=
  mul_pos (mul_pos hw.1 (inv_pos.mpr (den_pos hM hh hb))) (atom_pos hM n hh hb)

private theorem squareAtom_deriv (hM : 0 < M) (n : ℕ) (hh : 0 < h)
    {p : Ω} (hb : 0 < B p ∧ B p < 1) (w : Ω → ℝ) :
    HasDerivAt (fun x => squareAtom B w M n x p)
      (-((n : ℝ) + 2) * squareAtom B w M (n + 1) h p) h := by
  have hd : HasDerivAt (fun x => den M x (B p)) (B p / M) h := by
    rw [show B p / M = -(-(1 / M) * B p) by ring]
    exact ((((hasDerivAt_id' h).div_const M).const_sub 1).mul_const (B p)).const_sub 1
  have hi := ((hd.inv (den_pos hM hh hb).ne').const_mul (w p)).fun_mul (atom_deriv hM n hh hb)
  convert! hi using 1
  simp only [squareAtom, atom, Pi.inv_apply, pow_succ, div_eq_mul_inv, inv_pow]
  ring

private def squareMajorant (M : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (min 1 (y / M))⁻¹ * majorant M n y

private theorem squareAtom_bound (hM : 0 < M) (n : ℕ) {y : ℝ} (hy : 0 < y)
    (hyh : y ≤ h) {p : Ω} (hb : 0 < B p ∧ B p < 1) (hw : 0 < w p ∧ w p ≤ 1) :
    ‖squareAtom B w M n h p‖ ≤ squareMajorant M n y := by
  have hd : ‖(den M h (B p))⁻¹‖ ≤ (min 1 (y / M))⁻¹ := by
    simpa [atom, majorant] using atom_bound hM 0 hy hyh hb
  have hw' : ‖w p‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos hw.1]; exact hw.2
  unfold squareAtom squareMajorant
  rw [norm_mul, norm_mul]
  apply mul_le_mul (le_trans (mul_le_of_le_one_left (norm_nonneg _) hw') hd)
    (atom_bound hM n hy hyh hb) (norm_nonneg _)
  exact (norm_nonneg _).trans hd

variable [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hB : Measurable B) (hw : Measurable w)
    (sB : ∀ᵐ p ∂ν, 0 < B p ∧ B p < 1) (sw : ∀ᵐ p ∂ν, 0 < w p ∧ w p ≤ 1)

include hB hw

private theorem squareAtom_meas (M : ℝ) (n : ℕ) (h : ℝ) :
    Measurable (squareAtom B w M n h) := by
  unfold squareAtom
  have he : Measurable (fun p => den M h (B p)) :=
    measurable_const.sub (measurable_const.mul hB)
  exact (hw.mul he.inv).mul ((measurable_atom M n h).comp hB)

include sB sw

private theorem squareAtom_int (hM : 0 < M) (n : ℕ) (hh : 0 < h) :
    Integrable (squareAtom B w M n h) ν :=
  (integrable_const (squareMajorant M n h)).mono'
    (squareAtom_meas hB hw M n h).aestronglyMeasurable
    ((sB.and sw).mono fun _ hx => squareAtom_bound hM n hh le_rfl hx.1 hx.2)

private def squareMoment (ν : Measure Ω) (B w : Ω → ℝ) (M : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  ∫ p, squareAtom B w M n h p ∂ν

private theorem squareMoment_deriv (hM : 0 < M) (n : ℕ) (hh : 0 < h) :
    HasDerivAt (squareMoment ν B w M n)
      (-((n : ℝ) + 2) * squareMoment ν B w M (n + 1) h) h := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := squareAtom B w M n)
    (F' := fun x p => -((n : ℝ) + 2) * squareAtom B w M (n + 1) x p)
    (bound := fun _ => ((n : ℝ) + 2) * squareMajorant M (n + 1) (h / 2))
    (Ioi_mem_nhds (half_lt_self hh))
    (Eventually.of_forall fun x => (squareAtom_meas hB hw M n x).aestronglyMeasurable)
    (squareAtom_int hB hw sB sw hM n hh)
    ((measurable_const.mul (squareAtom_meas hB hw M (n + 1) h)).aestronglyMeasurable)
    (by
      filter_upwards [sB, sw] with p hb hp
      intro x hx
      rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2)]
      exact mul_le_mul_of_nonneg_left
        (squareAtom_bound hM (n + 1) (half_pos hh) (le_of_lt hx) hb hp) (by positivity))
    (integrable_const _)
    (by
      filter_upwards [sB] with p hb
      exact fun x hx => squareAtom_deriv hM n ((half_pos hh).trans hx) hb w)
  simpa only [squareMoment, integral_const_mul] using! hd.2

theorem weighted_square_signs (hM : 0 < M) (hA : 0 < A) {D : Set ℝ} (hD : IsOpen D)
    (hpos : ∀ h ∈ D, 0 < h) (hT : ∀ h ∈ D,
      T h = A * ∫ p, w p * ((1 - (1 - h / M) * B p)⁻¹ ^ 2) ∂ν)
    (n : ℕ) (h : ℝ) (hh : h ∈ D) : 0 < (-1 : ℝ) ^ n * iteratedDeriv n T h := by
  have eq (j : ℕ) (x : ℝ) (hx : x ∈ D) : iteratedDeriv j T x =
      A * (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * squareMoment ν B w M j x := by
    induction j generalizing x with
    | zero =>
      simp only [iteratedDeriv_zero, hT x hx, pow_zero, mul_one, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
        squareMoment, squareAtom, atom, den, one_mul, pow_one, sq, mul_assoc]
    | succ j ih =>
      have he : iteratedDeriv j T =ᶠ[𝓝 x]
          (fun y => A * (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * squareMoment ν B w M j y) := by
        filter_upwards [hD.mem_nhds hx] with y hy
        exact ih y hy
      have hd := (squareMoment_deriv hB hw sB sw hM j (hpos x hx)).const_mul
        (A * (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ))
      rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, Nat.factorial_succ (j + 1), pow_succ]
      push_cast
      ring
  have hp : 0 < squareMoment ν B w M n h := by
    have hi := squareAtom_int hB hw sB sw hM n (hpos h hh)
    have hs : ∀ᵐ p ∂ν, 0 < squareAtom B w M n h p :=
      (sB.and sw).mono fun _ hx => squareAtom_pos hM n (hpos h hh) hx.1 hx.2
    have hn : 0 ≤ᵐ[ν] squareAtom B w M n h := hs.mono fun _ hp => hp.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
    obtain ⟨p, hpp, ep⟩ := (hs.and hz).exists
    exact hpp.ne' ep
  rw [eq n h hh]
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
  have hs : 0 < ((-1 : ℝ) ^ n) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  convert! mul_pos (mul_pos (mul_pos hA hs) hf) hp using 1
  ring

end WeightedKernel

end KernelLaw

theorem periodShape (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A)
    (hT : ∀ h ∈ Ioo 0 M, T h = mix μ M A h) : PeriodShape T M A := by
  have hp : ∀ h ∈ Ioo (0 : ℝ) M, 0 < h := fun _ hh => hh.1
  refine ⟨k.alternating hM hA isOpen_Ioo hp hT, k.decreasing hM hA isOpen_Ioo hp hT (convex_Ioo ..),
    k.gap hM hA isOpen_Ioo hp hT, k.freq_increasing hM hA isOpen_Ioo hp hT (convex_Ioo ..),
    k.freq_concave hM hA isOpen_Ioo hp hT (convex_Ioo ..),
    k.weighted_pos hM hA isOpen_Ioo hp hT, ?_⟩
  intro h hh
  rw [hT h hh]
  exact ⟨(k.mix_bounds hM hA hh).1, (k.mix_bounds hM hA hh).2.le⟩

/-- Taylor coefficients of the function of the decrement in energy. -/
def downCoeff (T : ℝ → ℝ) (h : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * iteratedDeriv n T h / (n.factorial : ℝ)

theorem KernelLaw.normalized_logconvex (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A)
    {D : Set ℝ} (hD : IsOpen D) (hpos : ∀ h ∈ D, 0 < h)
    (hT : ∀ h ∈ D, T h = mix μ M A h) (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    downCoeff T h (n + 1) ^ 2 < downCoeff T h n * downCoeff T h (n + 2) := by
  have he (j : ℕ) : downCoeff T h j = A * KernelLaw.moment μ M j h := by
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [sq, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    unfold downCoeff
    rw [k.iter_formula hM hD hpos hT j h hh, div_eq_iff hf.ne']
    linear_combination (A * (j.factorial : ℝ) * KernelLaw.moment μ M j h) * hs
  rw [he (n + 1), he n, he (n + 2)]
  convert! mul_lt_mul_of_pos_left (k.moment_gap hM n (hpos h hh)) (pow_pos hA 2) using 1 <;> ring

end FloatingHexagon
