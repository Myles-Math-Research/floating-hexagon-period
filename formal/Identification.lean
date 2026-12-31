import Moments
import Endpoint
import PeriodComparison
import GeometricRange
import TailMoment

/-! From the two moment certificates to the pointwise period and the
signed phase in AKZ time. Add the period before applying the nonnegative
recovery lemma and subtract it only after proving finiteness. -/
noncomputable section
open MeasureTheory Set Real Filter
namespace FloatingHexagon

theorem critical_pos : 0 < criticalPeriod := by unfold criticalPeriod; positivity

theorem period_slice {h : ℝ} (hh : h ∈ enI) :
    Integrable (density h) angleVol ∧ period h = mix mixLaw topEnergy criticalPeriod h := by
  have hs := orbit_pointwise (g := fun _ => 1) continuous_const (fun _ => le_rfl.trans zero_le_one)
    ((mixLaw_spec.mix_continuousOn top_pos critical_pos).mono
      (show enI ⊆ Ioi 0 from fun _ hx => hx.1)) period_ae hh
  refine ⟨?_, (period_orbit hh).trans hs.2⟩
  apply (hs.1.const_mul (1/2 : ℝ)).congr
  filter_upwards with a
  ring

theorem original_representation : Representation :=
  ⟨mixLaw_prob, mixLaw_spec, fun _ hh => (period_slice hh).2⟩

theorem original_shape : PeriodShape period topEnergy criticalPeriod :=
  periodShape mixLaw_spec top_pos critical_pos original_representation.2.2

theorem original_question : AKZQuestion := by
  apply original_shape.decreasing.mono
  exact Ioo_subset_Ioo_left (by positivity)

theorem period_nn (h : ℝ) (hh : h ∈ enI) : 0 ≤ period h :=
  (critical_pos.trans (original_shape.bounds h hh).1).le

def sidePlus (a : ℝ) := 1 - cos (2*a)

theorem sidePlus_cont : Continuous sidePlus := by unfold sidePlus; fun_prop

theorem sidePlus_symm (a : ℝ) : sidePlus (π-a) = sidePlus a := by
  unfold sidePlus
  rw [mul_sub, Real.cos_two_pi_sub]

theorem sidePlus_moment (n : ℕ) :
    (∫ h, h^(2*n) * orbitInt sidePlus h ∂enVol) = 2 * (hmom (2*n) + amom (2*n)) := by
  rw [full_slice sidePlus_cont sidePlus_symm]
  unfold hmom amom
  rw [← integral_add (ham_power_int _) (turn_power_int _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  unfold sidePlus
  ring

def sideModel (h : ℝ) := (3 * period h - tailInt period topEnergy h) / 2

theorem tail_energy_int : Integrable (tailInt period topEnergy) enVol :=
  tail_int top_pos period_int period_nn original_representation.continuous_Ioc

theorem energy_mul_power {f : ℝ → ℝ} (hi : Integrable f enVol) (k : ℕ) :
    Integrable (fun h => h^k * f h) enVol :=
  IntegrableOn.continuousOn_mul_of_subset (continuous_pow k).continuousOn
    (show IntegrableOn f (Ioo 0 topEnergy) volume from hi) isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self

theorem sideModel_moment (n : ℕ) :
    (∫ h, h^(2*n) * sideModel h ∂enVol) = 2 * (hmom (2*n) + amom (2*n)) := by
  have ht := tail_moment top_pos period_int period_nn original_representation.continuous_Ioc (2*n)
  change ((↑(2*n) : ℝ)+1) * (∫ h, h^(2*n) * tailInt period topEnergy h ∂enVol) =
    ∫ h, h^(2*n) * period h ∂enVol at ht
  rw [period_moment] at ht
  have he (h : ℝ) : h^(2*n) * sideModel h =
      (3 * (h^(2*n) * period h) - h^(2*n) * tailInt period topEnergy h) / 2 := by
    unfold sideModel; ring
  simp_rw [he]
  rw [integral_div, integral_sub ((energy_mul_power period_int _).const_mul _)
    (energy_mul_power tail_energy_int _), integral_const_mul, period_moment]
  apply mul_left_cancel₀ (show ((↑(2*n) : ℝ)+1) ≠ 0 by positivity)
  linear_combination -ht / 2 - amom_eq (2*n)

theorem sidePlus_ae : orbitInt sidePlus =ᵐ[enVol] sideModel := by
  refine even_unique top_pos (orbit_int sidePlus_cont)
    (((period_int.const_mul 3).sub tail_energy_int).div_const 2) ?_
  exact fun n => (sidePlus_moment n).trans (sideModel_moment n).symm

theorem sidePlus_point {h : ℝ} (hh : h ∈ enI) : orbitInt sidePlus h = sideModel h := by
  have hT := original_representation.continuous_Ioc.mono Ioo_subset_Ioc_self
  have ht := tail_continuous top_pos period_int period_nn original_representation.continuous_Ioc
  have hc : ContinuousOn sideModel enI :=
    ((continuousOn_const.mul hT).sub ht).div_const 2
  exact (orbit_pointwise sidePlus_cont (fun a => sub_nonneg.mpr (Real.cos_le_one _))
    hc sidePlus_ae hh).2

theorem sidePlus_decompose {h : ℝ} (hh : h ∈ enI) :
    orbitInt sidePlus h = period h + edgeTurn h := by
  have hd := (period_slice hh).1
  have hc : Integrable (fun a => -cos (2*a) * density h a) angleVol := by
    refine hd.mono' ?_ ?_
    · exact (show Measurable (fun a => -cos (2*a) * density h a) by
        unfold density speedSq; fun_prop).aestronglyMeasurable
    · filter_upwards with a
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (density_nn _ _)]
      exact mul_le_of_le_one_left (density_nn _ _) (abs_cos_le_one _)
  rw [period_orbit hh, turn_orbit]
  unfold orbitInt
  simp only [one_mul]
  rw [← mul_add, ← integral_add hd hc]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  unfold sidePlus
  ring

theorem original_turn : TurnClaim := by
  intro h hh
  have e := (sidePlus_decompose hh).symm.trans (sidePlus_point hh)
  unfold sideModel tailInt at e
  linarith

theorem original_closure : ClosureClaim :=
  closure_of_phase original_shape original_representation.continuous_Ioc original_turn

theorem original_claim : Claim :=
  ⟨original_question, original_representation, original_moments, original_shape,
    original_turn, original_closure⟩

end FloatingHexagon
