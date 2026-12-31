import TriangleLaw
import Moments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Rotation removes the first of three independent uniform angles.
The absolute determinant gives twice the area in either orientation.
The weight refers throughout to the same pair of sampled points. -/

noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon

def triangleArea2 (t x y : ℝ) : ℝ :=
  |(cos x - cos t) * (sin y - sin t) - (sin x - sin t) * (cos y - cos t)|

def triangleWeight (t y : ℝ) : ℝ := -cos (y - t)

def circleTripleMean (F : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..2 * π, ∫ y in (0:ℝ)..2 * π, ∫ x in (0:ℝ)..2 * π, F t x y) / (2 * π)^3

theorem triangleArea2_rotate (t x y : ℝ) :
    triangleArea2 t x y = doubledArea (x - t) (y - t) := by
  unfold triangleArea2 doubledArea
  rw [sub_sub_sub_cancel_right, sin_sub, sin_sub, sin_sub]
  congr 1
  ring

theorem triangleWeight_dot (t y : ℝ) :
    triangleWeight t y = -(cos t * cos y + sin t * sin y) := by
  unfold triangleWeight
  rw [cos_sub, mul_comm (cos y), mul_comm (sin y)]

private theorem rotate_integral {F : ℝ → ℝ} (hp : Function.Periodic F (2 * π)) (t : ℝ) :
    (∫ x in (0:ℝ)..2 * π, F (x - t)) = ∫ x in (0:ℝ)..2 * π, F x := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub,
    show 2 * π - t = -t + 2 * π by ring]
  simpa only [zero_add] using hp.intervalIntegral_add_eq (-t) 0

private theorem rotate_triangle (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) :
    circleTripleMean (fun t x y => g (y - t) * f (triangleArea2 t x y)) =
    (∫ y in (0:ℝ)..2 * π, g y * ∫ x in (0:ℝ)..2 * π, f (doubledArea x y)) / (2 * π)^2 := by
  let F := fun y => g y * ∫ x in (0:ℝ)..2 * π, f (doubledArea x y)
  have hq (y : ℝ) : Function.Periodic (fun x => f (doubledArea x y)) (2 * π) := by
    intro x
    simp only [doubledArea_det, sin_add_two_pi, cos_add_two_pi]
  have hp : Function.Periodic F (2 * π) := by
    intro y
    simp only [F, hg y, doubledArea_det, sin_add_two_pi, cos_add_two_pi]
  have hfix (t : ℝ) :
      (∫ y in (0:ℝ)..2 * π, ∫ x in (0:ℝ)..2 * π, g (y - t) * f (triangleArea2 t x y)) =
      ∫ y in (0:ℝ)..2 * π, F y := by
    rw [← rotate_integral hp t]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [F, triangleArea2_rotate, intervalIntegral.integral_const_mul]
    rw [rotate_integral (hq (y - t)) t]
  unfold circleTripleMean
  simp_rw [hfix]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  change 2 * π * (∫ y in (0:ℝ)..2 * π, F y) / _ = (∫ y in (0:ℝ)..2 * π, F y) / _
  have hpπ : 0 < π := pi_pos
  field_simp

/-- The doubled area has density T/(2π²) on the energy interval. -/
theorem triangle_iid_period {f : ℝ → ℝ} (hf : Continuous f) :
    circleTripleMean (fun t x y => f (triangleArea2 t x y)) =
      (∫ h, f h * period h ∂enVol) / (2 * π ^ 2) := by
  have he := rotate_triangle f (g := fun _ => 1) (fun _ => rfl)
  simp only [one_mul, triangle_period_test hf] at he
  rw [he]
  ring

/-- The same law weighted by minus the labelled dot product has density Δ/(2π²). -/
theorem triangle_iid_turn {f : ℝ → ℝ} (hf : Continuous f) :
    circleTripleMean (fun t x y => triangleWeight t y * f (triangleArea2 t x y)) =
      (∫ h, f h * edgeTurn h ∂enVol) / (2 * π ^ 2) := by
  have hg : Function.Periodic (fun y => -cos y) (2 * π) := fun _ => by simp only [cos_add_two_pi]
  unfold triangleWeight
  rw [rotate_triangle f hg, triangle_turn_test hf]
  ring

/-- A direct normalization check against the integer moment sequence. -/
theorem triangle_iid_moment (n : ℕ) :
    circleTripleMean (fun t x y => (triangleArea2 t x y / topEnergy) ^ (2 * n)) =
      (Nat.factorial (3 * n) : ℝ) / (27 ^ n * (Nat.factorial n : ℝ) ^ 3) := by
  have hf : Continuous (fun h => (h / topEnergy) ^ (2 * n) : ℝ → ℝ) := by fun_prop
  rw [triangle_iid_period hf]
  change (∫ h in Ioo 0 topEnergy, (h / topEnergy) ^ (2 * n) * period h) / _ = _
  rw [original_moments n, mul_div_cancel_left₀ _ (by positivity)]

end FloatingHexagon
