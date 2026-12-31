import Corners

/-!
# Geometry checks

The boundary data are realized by a disk. The strict lower endpoint bound and
the real, rather than modular, half-turn identity are both essential.
-/

noncomputable section
open Real Set
namespace FloatingHexagon

private theorem disk_distance (a b : ℝ) :
    (2 * sin b - 2 * sin a)^2 + (-2 * cos b - -2 * cos a)^2 =
      8 - 8 * cos (b - a) := by
  rw [Real.cos_sub]
  linear_combination 4 * Real.sin_sq_add_cos_sq a + 4 * Real.sin_sq_add_cos_sq b

theorem disk_satisfies_convex_chord :
    ConvexSixthChord (4 * π)
      (fun t => 2 * sin (t / 2)) (fun t => -2 * cos (t / 2))
      (fun t => t / 2) (fun t => t / 2) := by
  have dx (t : ℝ) : HasDerivAt (fun s => 2 * sin (s / 2)) (cos (t / 2)) t := by
    convert! (((hasDerivAt_id' t).div_const 2).sin.const_mul 2) using 1
    ring
  have dy (t : ℝ) : HasDerivAt (fun s => -2 * cos (s / 2)) (sin (t / 2)) t := by
    convert! (((hasDerivAt_id' t).div_const 2).cos.const_mul (-2)) using 1
    ring
  have h (t : ℝ) : (t + 4 * π) / 2 = t / 2 + 2 * π := by ring
  have hc : Continuous (fun t : ℝ => t / 2) := continuous_id.div_const 2
  refine ⟨by linarith [Real.pi_pos], ?_, ?_, fun _ => hc.continuousWithinAt,
    fun _ => hc.continuousWithinAt, ?_, fun _ => le_rfl, h,
    fun t => (dx t).hasDerivWithinAt, fun t => (dy t).hasDerivWithinAt,
    fun t => (dx t).hasDerivWithinAt, fun t => (dy t).hasDerivWithinAt, ?_, ?_⟩
  · intro t
    simp only [h, Real.sin_add_two_pi]
  · intro t
    simp only [h, Real.cos_add_two_pi]
  · intro s t hs
    exact div_le_div_of_nonneg_right hs (by norm_num)
  · intro t a ha s
    have he : a = t / 2 := le_antisymm ha.2 ha.1
    rw [he]
    have hcos := Real.cos_le_one (s / 2 - t / 2)
    rw [Real.cos_sub] at hcos
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  · intro t
    rw [disk_distance, show (t + 4 * π / 6) / 2 - t / 2 = π / 3 by ring,
      Real.cos_pi_div_three]
    norm_num

theorem modular_winding_fails :
    ∃ (j : ℕ) (δ : ℝ), π / 2 < δ ∧ δ < 2 * π / 3 ∧
      (j : ℝ) * δ = π + 2 * π ∧ (j : ℝ) * δ ≠ π := by
  refine ⟨5, 3 * π / 5, ?_⟩
  norm_num
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by ring,
    by linarith [Real.pi_pos]⟩

theorem weak_lower_bound_fails :
    ∃ (j : ℕ) (δ : ℝ), π / 2 ≤ δ ∧ δ < 2 * π / 3 ∧ (j : ℝ) * δ = π := by
  refine ⟨2, π / 2, le_rfl, by linarith [Real.pi_pos], ?_⟩
  norm_num
  ring

/-- All one-sided boundary assumptions except the total real turn. -/
def ConvexChordWithoutTurn (P : ℝ) (X Y L R : ℝ → ℝ) : Prop :=
  0 < P ∧ Function.Periodic X P ∧ Function.Periodic Y P ∧
  (∀ t, ContinuousWithinAt L (Iic t) t) ∧ (∀ t, ContinuousWithinAt R (Ici t) t) ∧
  Monotone L ∧ (∀ t, L t ≤ R t) ∧
  (∀ t, HasDerivWithinAt X (cos (L t)) (Iic t) t) ∧
  (∀ t, HasDerivWithinAt Y (sin (L t)) (Iic t) t) ∧
  (∀ t, HasDerivWithinAt X (cos (R t)) (Ici t) t) ∧
  (∀ t, HasDerivWithinAt Y (sin (R t)) (Ici t) t) ∧
  (∀ t, ∀ a ∈ Icc (L t) (R t), ∀ s,
    0 ≤ cos a * (Y s - Y t) - sin a * (X s - X t)) ∧
  (∀ t, (X (t + P / 6) - X t)^2 + (Y (t + P / 6) - Y t)^2 = 4)

theorem turn_is_only_omission {P : ℝ} {X Y L R : ℝ → ℝ} :
    ConvexSixthChord P X Y L R ↔
      ConvexChordWithoutTurn P X Y L R ∧ (∀ t, L (t + P) = L t + 2 * π) := by
  constructor
  · intro c
    exact ⟨⟨c.pos, c.closedX, c.closedY, c.left, c.right, c.mono, c.ordered, c.leftX,
      c.leftY, c.rightX, c.rightY, c.support, c.length⟩, c.winding⟩
  · rintro ⟨⟨hp, hx, hy, hl, hr, hm, ho, h₁, h₂, h₃, h₄, hs, hlen⟩, hw⟩
    exact ⟨hp, hx, hy, hl, hr, hm, ho, hw, h₁, h₂, h₃, h₄, hs, hlen⟩

/-- Three traversals of the unit circle. The sixth-perimeter chord is a diameter. -/
theorem triple_unit_circle :
    ConvexChordWithoutTurn (6 * π) Real.sin (fun t => -cos t) id id := by
  have dy (t : ℝ) : HasDerivAt (fun s => -cos s) (sin t) t := by
    have h := (Real.hasDerivAt_cos t).neg
    rw [neg_neg] at h
    exact h
  have h (t : ℝ) : t + 6 * π = t + 2 * π + 2 * π + 2 * π := by ring
  refine ⟨by linarith [Real.pi_pos], ?_, ?_, fun _ => continuous_id.continuousWithinAt,
    fun _ => continuous_id.continuousWithinAt, monotone_id, fun _ => le_rfl,
    fun t => (Real.hasDerivAt_sin t).hasDerivWithinAt, fun t => (dy t).hasDerivWithinAt,
    fun t => (Real.hasDerivAt_sin t).hasDerivWithinAt, fun t => (dy t).hasDerivWithinAt,
    ?_, ?_⟩
  · intro t
    rw [h, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
  · intro t
    simp only [h t, Real.cos_add_two_pi]
  · intro t a ha s
    have he : a = t := le_antisymm ha.2 ha.1
    rw [he]
    have hcos := Real.cos_le_one (s - t)
    rw [Real.cos_sub] at hcos
    nlinarith [Real.sin_sq_add_cos_sq t]
  · intro t
    simp only [show 6 * π / 6 = π by ring, Real.sin_add_pi, Real.cos_add_pi]
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- Removing only the total-turn equation admits a triple traversal. It still
traces a circle as a set, but violates the claimed single-turn parametrization. -/
theorem dropping_total_turn_fails :
    ∃ (P : ℝ) (X Y L R : ℝ → ℝ), ConvexChordWithoutTurn P X Y L R ∧
      (∀ t, L (t + P) = L t + 3 * (2 * π)) ∧
      ¬ (∀ t, L (t + P) = L t + 2 * π) ∧
      ¬ ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
        Y t = b - 2 * cos (t / 2 + δ) := by
  refine ⟨6 * π, Real.sin, fun s => -cos s, id, id, triple_unit_circle, ?_, ?_, ?_⟩
  · intro t
    simp only [id_eq]
    ring
  · intro h
    have he := h 0
    simp only [id_eq] at he
    linarith [Real.pi_pos]
  · rintro ⟨a, b, δ, he⟩
    have hx (t : ℝ) : sin t = a := by
      have h₁ := (he (t + 2 * π)).1
      rw [Real.sin_add_two_pi, show (t + 2 * π) / 2 + δ = t / 2 + δ + π by ring,
        Real.sin_add_pi] at h₁
      linarith [(he t).1]
    have hp := hx (π / 2)
    have hz := hx 0
    rw [Real.sin_pi_div_two] at hp
    rw [Real.sin_zero] at hz
    linarith

end FloatingHexagon
