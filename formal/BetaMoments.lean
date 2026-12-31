import Basic

/-! Real beta integrals and moments of the product in the triangle calculation. -/
noncomputable section
open MeasureTheory Set Real ProbabilityTheory
namespace FloatingHexagon

/-- Relate Mathlib's probability measure to an unnormalised integral on (0,1).
This identity also holds with the total definition of the Bochner integral. -/
theorem betaIntegral_test {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x in unitI, (x ^ (a - 1) * (1 - x) ^ (b - 1)) * f x) =
      beta a b * ∫ x, f x ∂betaMeasure a b := by
  have hpdf : Measurable (betaPDF a b) :=
    (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hpdf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f, ← integral_const_mul,
    ← integral_indicator (show MeasurableSet unitI from measurableSet_Ioo)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_eq_mul, betaPDF]
  by_cases hx : x ∈ unitI
  · rw [indicator_of_mem hx, ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 ha hb).le,
        betaPDFReal, if_pos (show 0 < x ∧ x < 1 from hx)]
    have hab := (beta_pos ha hb).ne'
    field_simp
  · rw [indicator_of_notMem hx, betaPDFReal, if_neg (show ¬ (0 < x ∧ x < 1) from hx)]
    simp

theorem betaIntegral_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in unitI, x ^ (a - 1) * (1 - x) ^ (b - 1)) = beta a b := by
  let _ := isProbabilityMeasureBeta ha hb
  simpa using betaIntegral_test ha hb (fun _ => 1)

theorem beta_thirds : beta (1 / 3) (2 / 3) = 2 * π / √3 := by
  have h := Gamma_mul_Gamma_one_sub ((1 : ℝ) / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show π * (1 / 3) = π / 3 by ring, sin_pi_div_three] at h
  rw [beta, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Gamma_one, div_one, h]
  ring

theorem beta_thirds_flip : beta (2 / 3) (1 / 3) = 2 * π / √3 := by
  rw [← beta_thirds, beta, beta, mul_comm (Gamma (2 / 3)), add_comm ((2 : ℝ) / 3)]

theorem weight_moment (n : ℕ) :
    (∫ x in unitI, weight x * x ^ n) = beta (n + 2 / 3) (1 / 3) := by
  rw [← betaIntegral_value (by positivity : (0 : ℝ) < n + 2 / 3)
      (by norm_num : (0 : ℝ) < 1 / 3)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [weight, show (n : ℝ) + 2 / 3 - 1 = -1 / 3 + (n : ℝ) by ring,
      show (1 : ℝ) / 3 - 1 = -2 / 3 by norm_num, rpow_add hx.1, rpow_natCast]
  ring

theorem weight_flip_moment (n : ℕ) :
    (∫ x in unitI, weight (1 - x) * x ^ n) = beta (n + 1 / 3) (2 / 3) := by
  rw [← betaIntegral_value (by positivity : (0 : ℝ) < n + 1 / 3)
      (by norm_num : (0 : ℝ) < 2 / 3)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [weight, sub_sub_cancel, show (n : ℝ) + 1 / 3 - 1 = -2 / 3 + (n : ℝ) by ring,
      show (2 : ℝ) / 3 - 1 = -1 / 3 by norm_num, rpow_add hx.1, rpow_natCast]
  ring

theorem weight_integral : (∫ x in unitI, weight x) = 2 * π / √3 := by
  simpa only [Nat.cast_zero, zero_add, pow_zero, mul_one, beta_thirds_flip] using weight_moment 0

theorem weight_flip_integral : (∫ x in unitI, weight (1 - x)) = 2 * π / √3 := by
  simpa only [Nat.cast_zero, zero_add, pow_zero, mul_one, beta_thirds] using weight_flip_moment 0

theorem weight_int : IntegrableOn weight unitI := by
  apply Integrable.of_integral_ne_zero
  rw [weight_integral]
  positivity

theorem weight_flip_int : IntegrableOn (fun x => weight (1 - x)) unitI := by
  apply Integrable.of_integral_ne_zero
  rw [weight_flip_integral]
  positivity

theorem betaMoment_zero : betaMoment 0 = (2 * π / √3)^2 := by
  simp [betaMoment, weight_integral, weight_flip_integral, pow_two]

theorem beta_next {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * beta (a + 1) b = a * beta a b := by
  rw [beta, beta, show a + 1 + b = a + b + 1 by ring,
    Gamma_add_one ha.ne', Gamma_add_one (add_pos ha hb).ne']
  have hab := add_pos ha hb
  have hg := Gamma_pos_of_pos hab
  field_simp

theorem weight_rec (n : ℕ) :
    ((n : ℝ) + 1) * (∫ x in unitI, weight x * x ^ (n+1)) =
      (n + 2 / 3 : ℝ) * (∫ x in unitI, weight x * x ^ n) := by
  rw [weight_moment, weight_moment, Nat.cast_add, Nat.cast_one,
      show (n : ℝ) + 1 + 2 / 3 = n + 2 / 3 + 1 by ring,
      show (n : ℝ) + 1 = n + 2 / 3 + 1 / 3 by ring]
  exact beta_next (by positivity) (by norm_num)

theorem weight_flip_rec (n : ℕ) :
    ((n : ℝ) + 1) * (∫ x in unitI, weight (1 - x) * x ^ (n+1)) =
      (n + 1 / 3 : ℝ) * (∫ x in unitI, weight (1 - x) * x ^ n) := by
  rw [weight_flip_moment, weight_flip_moment, Nat.cast_add, Nat.cast_one,
      show (n : ℝ) + 1 + 1 / 3 = n + 1 / 3 + 1 by ring,
      show (n : ℝ) + 1 = n + 1 / 3 + 2 / 3 by ring]
  exact beta_next (by positivity) (by norm_num)

theorem betaMoment_rec (n : ℕ) : 9*((n : ℝ)+1)^2 * betaMoment (n+1) =
    (3*(n : ℝ)+1)*(3*(n : ℝ)+2)*betaMoment n := by
  unfold betaMoment
  calc
    _ = 9 * (((n : ℝ) + 1) * (∫ x in unitI, weight (1-x) * x ^ (n+1))) *
        (((n : ℝ) + 1) * (∫ x in unitI, weight x * x ^ (n+1))) := by ring
    _ = _ := by rw [weight_flip_rec, weight_rec]; ring

theorem betaMoment_closed (n : ℕ) :
    betaMoment n = (2*π/√3)^2 * ((Nat.factorial (3*n) : ℝ) /
      (27^n * (Nat.factorial n : ℝ)^3)) := by
  induction n with
  | zero => simp [betaMoment_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (9 * ((n : ℝ) + 1)^2) ≠ 0)
    rw [betaMoment_rec, ih, show 3 * (n+1) = 3*n+1+1+1 by omega,
      Nat.factorial_succ (3*n+1+1), Nat.factorial_succ (3*n+1),
      Nat.factorial_succ (3*n), Nat.factorial_succ n, pow_succ (27 : ℝ)]
    push_cast
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    field_simp
    ring

end FloatingHexagon
