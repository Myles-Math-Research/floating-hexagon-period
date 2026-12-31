import Slices

/-! Doubled area of a random inscribed triangle with one point fixed at (1,0).
The two remaining angles are independent and uniform after dividing the
integrals by (2π)². Continuous tests give the density and its labelled-edge
cosine weighting without a moment-determinacy argument. -/

noncomputable section
open MeasureTheory Set Real Filter
namespace FloatingHexagon

def doubledArea (x y : ℝ) := |sin x + sin (y - x) - sin y|

theorem doubledArea_det (x y : ℝ) :
    doubledArea x y = |(cos x - 1) * sin y - sin x * (cos y - 1)| := by
  unfold doubledArea
  rw [sin_sub]
  congr 1
  ring

theorem doubledArea_reflect (x y : ℝ) :
    doubledArea (2 * π - x) (2 * π - y) = doubledArea x y := by
  rw [doubledArea_det, doubledArea_det, cos_two_pi_sub, cos_two_pi_sub, sin_two_pi_sub,
    sin_two_pi_sub, ← abs_neg ((cos x - 1) * sin y - sin x * (cos y - 1))]
  congr 1
  ring

theorem doubledArea_ham (a b : ℝ) : doubledArea (a + b) (2 * a) = |ham a b| := by
  unfold doubledArea ham
  rw [show 2 * a - (a + b) = a - b by ring, sin_add, sin_sub, sin_two_mul]
  congr 1
  ring

/-- The triangle below the diagonal at y = 2a. Its two halves give the
same independent difference-coordinate integral. -/
private theorem triangle_lower {a : ℝ} (ha : a ∈ Ioo 0 π) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..2 * a, f (doubledArea x (2 * a))) = ∫ h, f h * density h a ∂enVol := by
  let q := fun x => f (doubledArea x (2 * a))
  have hq : Continuous q := by unfold q doubledArea; fun_prop
  have hp (b : ℝ) (hb : b ∈ Set.uIcc 0 a) : q (a + b) = f (ham a b) := by
    rw [uIcc_of_le ha.1.le] at hb
    have hn : 0 ≤ ham a b := by
      have ht := sin_pos_of_pos_of_lt_pi ha.1 ha.2
      exact mul_nonneg (mul_pos two_pos ht).le
        (sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi hb.1 ha.2.le hb.2))
    unfold q
    rw [doubledArea_ham, abs_of_nonneg hn]
  have hr : (∫ x in a..2 * a, q x) = ∫ b in (0:ℝ)..a, f (ham a b) := by
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := a) q a
    rw [add_zero, ← two_mul] at e
    rw [← e]
    exact intervalIntegral.integral_congr hp
  have hl : (∫ x in (0:ℝ)..a, q x) = ∫ b in (0:ℝ)..a, f (ham a b) := by
    have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := a) q a
    rw [sub_self, sub_zero] at e
    rw [← e]
    refine intervalIntegral.integral_congr fun b hb => ?_
    rw [← hp b hb]
    unfold q
    rw [sub_eq_add_neg, doubledArea_ham, doubledArea_ham]
    simp [ham]
  change (∫ x in (0:ℝ)..2 * a, q x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable 0 a) (hq.intervalIntegrable a (2 * a)), hl, hr,
    slice_test ha, two_mul]

private theorem triangle_full {a : ℝ} (ha : a ∈ Ioo 0 π) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..2 * π, f (doubledArea x (2 * a))) =
      (∫ h, f h * density h a ∂enVol) + ∫ h, f h * density h (π - a) ∂enVol := by
  have hq : Continuous (fun x => f (doubledArea x (2 * a))) := by unfold doubledArea; fun_prop
  have hr : π - a ∈ Ioo 0 π := ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * (π - a))
    (fun x => f (doubledArea x (2 * a))) (2 * π)
  rw [show 2 * π - 2 * (π - a) = 2 * a by ring, sub_zero] at e
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable 0 (2 * a)) (hq.intervalIntegrable (2 * a) (2 * π)),
      triangle_lower ha hf, ← e, ← triangle_lower hr hf]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [mul_sub, ← doubledArea_reflect x (2 * π - 2 * a), sub_sub_cancel]

/-- A two-variable test on the area and an even function of one labelled arc. -/
theorem triangle_orbit_test {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ a, g (π - a) = g a) :
    (∫ y in (0:ℝ)..2 * π, g (y / 2) * ∫ x in (0:ℝ)..2 * π, f (doubledArea x y)) =
      2 * ∫ h, f h * orbitInt g h ∂enVol := by
  let q := fun y => g (y / 2) * ∫ x in (0:ℝ)..2 * π, f (doubledArea x y)
  let w := fun p : ℝ × ℝ => g p.1 * (f p.2 * density p.2 p.1)
  let z := fun a => ∫ h, w (a,h) ∂enVol
  have hw : Integrable w (angleVol.prod enVol) := by
    simpa only [w, mul_assoc] using
      joint_weight (w := fun p => g p.1 * f p.2) (by fun_prop)
  have hz : Integrable z angleVol := hw.integral_prod_left
  have hr : Integrable (fun a => z (π - a)) angleVol := by
    change IntegrableOn z (Ioo 0 π) at hz
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le] at hz
    have ht := hz.comp_sub_left π
    rw [sub_zero, sub_self] at ht
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).mp ht.symm
  have he : (fun a => q (2 * a)) =ᵐ[angleVol] fun a => z a + z (π - a) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (Ioo (0:ℝ) π) from measurableSet_Ioo)] with a ha
    simp only [q, z, w, hs, integral_const_mul]
    rw [mul_div_cancel_left₀ _ two_ne_zero, triangle_full ha hf, mul_add]
  have hid : (∫ h, f h * orbitInt g h ∂enVol) = 2 * ∫ a, z a ∂angleVol := by
    calc
      _ = 2 * ∫ h, ∫ a, w (a,h) ∂angleVol ∂enVol := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun h => ?_)
        simp only [orbitInt]
        rw [mul_left_comm, ← integral_const_mul]
        simp only [w, mul_left_comm (f h)]
      _ = _ := by
        rw [← integral_prod_symm _ hw, integral_prod _ hw]
  have heq := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := π) q 2
  rw [mul_zero, smul_eq_mul, ← strip_eq] at heq
  change (∫ y in (0:ℝ)..2 * π, q y) = _
  rw [← heq, integral_congr_ae he, integral_add hz hr, reflect_strip, hid, two_mul (∫ a, z a ∂angleVol)]

/-- The probability density of the doubled area is T(h)/(2π²). -/
theorem triangle_period_test {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in (0:ℝ)..2 * π, ∫ x in (0:ℝ)..2 * π, f (doubledArea x y)) =
      2 * ∫ h, f h * period h ∂enVol := by
  have he := triangle_orbit_test hf (continuous_const (y := (1 : ℝ))) (fun _ => rfl)
  simp only [one_mul] at he
  rw [he]
  congr 1
  apply integral_congr_ae
  have hs : ∀ᵐ h ∂enVol, h ∈ enI := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hs] with h hh
  rw [period_orbit hh]

/-- The labelled edge carries the weight minus the cosine of its arc angle. -/
theorem triangle_turn_test {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in (0:ℝ)..2 * π, -cos y * ∫ x in (0:ℝ)..2 * π, f (doubledArea x y)) =
      2 * ∫ h, f h * edgeTurn h ∂enVol := by
  have hs (a : ℝ) : -cos (2 * (π - a)) = -cos (2 * a) := by rw [mul_sub, cos_two_pi_sub]
  have he := triangle_orbit_test (g := fun a => -cos (2 * a)) hf (by fun_prop) hs
  simp only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at he
  simp only [turn_orbit, he]

theorem triangle_moments (n : ℕ) :
    (∫ y in (0:ℝ)..2 * π, ∫ x in (0:ℝ)..2 * π, doubledArea x y ^ (2 * n)) =
      2 * ∫ h, h ^ (2 * n) * period h ∂enVol :=
  triangle_period_test (f := fun h => h ^ (2 * n)) (by fun_prop)

end FloatingHexagon
