import Slices
import BlendLaw
import KernelTransform
import MomentUnique

/-! Identification of the two densities by their full sequences of even
moments. All integrals are in the energy h of the original flow. -/
noncomputable section
open MeasureTheory Set Real Filter
namespace FloatingHexagon

theorem top_square : topEnergy^2 = 27/4 := by
  unfold topEnergy
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem hmom_even (n : ℕ) :
    hmom (2*n) = 3/4 * topEnergy^(2*n) * betaMoment n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, hmom_zero, betaMoment_zero, pow_zero, div_pow, sq_sqrt (by norm_num)]
    ring
  | succ n ih =>
    have hr := hmom_rec (2*n)
    rw [ih] at hr
    push_cast at hr
    rw [Nat.mul_succ, pow_add, top_square]
    apply mul_left_cancel₀ (show 12 * (2*(n:ℝ)+2)^2 ≠ 0 by positivity)
    linear_combination hr - 27 * topEnergy^(2*n) * (betaMoment_rec n)

theorem period_int : Integrable period enVol := by
  apply (orbit_int (g := fun _ => 1) continuous_const).congr
  filter_upwards [ae_restrict_mem (show MeasurableSet enI from measurableSet_Ioo)] with h hh
  exact (period_orbit hh).symm

theorem period_moment (n : ℕ) :
    (∫ h, h^(2*n) * period h ∂enVol) = 2 * hmom (2*n) := by
  have he := full_slice (g := fun _ => 1) continuous_const (fun _ => rfl) n
  simp only [mul_one] at he
  rw [← show (∫ h, h^(2*n) * orbitInt (fun _ => 1) h ∂enVol) = 2 * hmom (2*n) from he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet enI from measurableSet_Ioo)] with h hh
  rw [period_orbit hh]

theorem original_moments : MomentClaim := by
  intro n
  change (∫ h, (h / topEnergy) ^ (2*n) * period h ∂enVol) = _
  simp_rw [div_pow, div_mul_eq_mul_div]
  rw [integral_div, period_moment, hmom_even, betaMoment_closed,
    div_pow, sq_sqrt (by norm_num)]
  have := top_pos
  field_simp
  ring

theorem scale_energy (f : ℝ → ℝ) :
    (∫ h, f h ∂enVol) = ∫ u in unitI, topEnergy * f (topEnergy * u) := by
  have hM := top_pos
  have hi : InjOn (fun u => topEnergy * u) unitI :=
    fun _ _ _ _ e => mul_left_cancel₀ hM.ne' e
  have hd : ∀ u ∈ unitI, HasDerivWithinAt (fun u => topEnergy * u) topEnergy unitI u := by
    intro u _
    simpa using ((hasDerivAt_id' u).const_mul topEnergy).hasDerivWithinAt (s := unitI)
  have he : (fun u => topEnergy * u) '' unitI = enI := by
    ext h
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨mul_pos hM hu.1, mul_lt_of_lt_one_right hM hu.2⟩
    · intro hh
      exact ⟨h/topEnergy, ⟨div_pos hh.1 hM, (div_lt_one hM).mpr hh.2⟩, mul_div_cancel₀ _ hM.ne'⟩
  unfold enVol
  rw [← he, integral_image_eq_integral_abs_deriv_smul (show MeasurableSet unitI from measurableSet_Ioo) hd hi,
    abs_of_pos hM]
  simp only [smul_eq_mul]

theorem kernel_moment (n : ℕ) :
    (∫ h, h^(2*n) * mix mixLaw topEnergy criticalPeriod h ∂enVol) =
      2 * hmom (2*n) := by
  let C := topEnergy^(2*n) * (√3 / π) * (3/2)
  have hM := top_pos
  have hp := pi_pos
  calc
    _ = ∫ u in unitI, C * (u^(2*n) * rawMix u) := by
      rw [scale_energy]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      simp only [mix, mul_div_cancel_left₀ _ hM.ne', mul_pow, rawMix_eq hu.1, C]
      unfold criticalPeriod
      rw [div_pow, sq_sqrt (by norm_num)]
      conv_lhs => lhs; unfold topEnergy
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, rawMix_moment weight_int weight_flip_int,
        weight_integral, hmom_even]
      dsimp [C]
      field_simp
      ring

theorem kernel_int : Integrable (mix mixLaw topEnergy criticalPeriod) enVol := by
  have e := kernel_moment 0
  simp only [Nat.mul_zero, pow_zero, one_mul, hmom_zero] at e
  by_contra hi
  rw [integral_undef hi] at e
  exact (by positivity : 0 < 2*π^2).ne e

theorem period_ae :
    orbitInt (fun _ => 1) =ᵐ[enVol] mix mixLaw topEnergy criticalPeriod := by
  have ha : period =ᵐ[enVol] mix mixLaw topEnergy criticalPeriod :=
    even_unique top_pos period_int kernel_int
      (fun n => (period_moment n).trans (kernel_moment n).symm)
  filter_upwards [ha, ae_restrict_mem (show MeasurableSet enI from measurableSet_Ioo)] with h e hh
  exact (period_orbit hh).symm.trans e

end FloatingHexagon
