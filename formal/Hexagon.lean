import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Opposite sides of a closed equilateral hexagon

The alternating sum condition, available directly from the endpoint tangent
angles, suffices. The interior angles need not be known to be obtuse.
-/

noncomputable section
open Real Set
namespace FloatingHexagon

private theorem cos_pair (t a : ℝ) :
    cos t + cos (t + a) = 2 * cos (a / 2) * cos (t + a / 2) := by
  rw [Real.cos_add_cos, show (t + (t + a)) / 2 = t + a / 2 by ring,
    show (t - (t + a)) / 2 = -(a / 2) by ring, Real.cos_neg]
  ring

private theorem cos_quad (t a b : ℝ) :
    (cos t + cos (t + a)) + (cos (t + b) + cos (t + b + a)) =
    4 * cos (a / 2) * cos (b / 2) * cos (t + (a + b) / 2) := by
  rw [cos_pair, cos_pair, ← mul_add, show t + b + a / 2 = t + a / 2 + b by ring,
    cos_pair, show t + a / 2 + b / 2 = t + (a + b) / 2 by ring]
  ring

theorem cos_cube (a b c : ℝ) :
    1 + cos a + cos b + cos c + cos (a + b) + cos (b + c) + cos (a + b + c) +
      cos (a + c) =
    8 * cos (a / 2) * cos (b / 2) * cos (c / 2) * cos ((a + b + c) / 2) := by
  have h₁ := cos_quad 0 a b
  simp only [zero_add, Real.cos_zero, add_comm b a] at h₁
  have h₂ := cos_quad c a b
  rw [show c + a = a + c by ring, show c + b + a = a + b + c by ring,
    show c + b = b + c by ring, show c + (a + b) / 2 = (a + b) / 2 + c by ring] at h₂
  have h₃ := cos_pair ((a + b) / 2) c
  rw [show (a + b) / 2 + c / 2 = (a + b + c) / 2 by ring] at h₃
  linear_combination h₁ + h₂ + 4 * cos (a / 2) * cos (b / 2) * h₃

/-- The squared length of the first four unit vectors equals that of the last two.
Expanding and using the alternating sum gives a product of four cosines. -/
theorem hexagon_factor {u v w x y z : ℝ}
    (h₁ : cos u + cos v + cos w + cos x + cos y + cos z = 0)
    (h₂ : sin u + sin v + sin w + sin x + sin y + sin z = 0)
    (hs : v - u + (x - w) + (z - y) = π) :
    8 * cos ((v - u) / 2) * cos ((w - v) / 2) * cos ((x - w) / 2) *
      cos ((x - u) / 2) = 0 := by
  have h₃ : cos (z - y) + cos (v - u + (x - w)) = 0 := by
    rw [show z - y = π - (v - u + (x - w)) by linarith, Real.cos_pi_sub]
    ring
  rw [show x - u = v - u + (w - v) + (x - w) by ring, ← cos_cube,
    show v - u + (w - v) + (x - w) = x - u by ring,
    show v - u + (w - v) = w - u by ring, show w - v + (x - w) = x - v by ring]
  rw [show cos (v - u + (x - w)) = -cos (z - y) by linarith]
  simp only [Real.cos_sub]
  linear_combination
    (cos u + cos v + cos w + cos x - cos y - cos z) / 2 * h₁ +
    (sin u + sin v + sin w + sin x - sin y - sin z) / 2 * h₂ -
    1 / 2 * Real.sin_sq_add_cos_sq u - 1 / 2 * Real.sin_sq_add_cos_sq v -
    1 / 2 * Real.sin_sq_add_cos_sq w - 1 / 2 * Real.sin_sq_add_cos_sq x +
    1 / 2 * Real.sin_sq_add_cos_sq y + 1 / 2 * Real.sin_sq_add_cos_sq z

theorem hexagon_opposite {u v w x y z : ℝ}
    (h₁ : cos u + cos v + cos w + cos x + cos y + cos z = 0)
    (h₂ : sin u + sin v + sin w + sin x + sin y + sin z = 0)
    (hs : v - u + (x - w) + (z - y) = π)
    (ha : v - u ∈ Ioo 0 π) (hb : w - v ∈ Ioo 0 π)
    (hc : x - w ∈ Ioo 0 π) (hd : 0 < z - y) :
    x = u + π := by
  have hpos (t : ℝ) (ht : t ∈ Ioo 0 π) : 0 < cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have hn : 0 < 8 * cos ((v - u) / 2) * cos ((w - v) / 2) * cos ((x - w) / 2) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (hpos _ ha)) (hpos _ hb)) (hpos _ hc)
  have he := (mul_eq_zero.mp (hexagon_factor h₁ h₂ hs)).resolve_left hn.ne'
  have hg : (x - u) / 2 = π / 2 :=
    Real.strictAntiOn_cos.injOn
      ⟨by linarith [ha.1, hb.1, hc.1], by linarith [hb.2]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (he.trans Real.cos_pi_div_two.symm)
  linarith

end FloatingHexagon
