import Orbit

/-!
# From the constant-chord condition to the circle

A continuous nondecreasing tangent angle suffices. No strict convexity,
positive curvature or differentiability of the tangent is used.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace FloatingHexagon

/-- Analytic boundary data in arclength. The chord length is normalized to 2. -/
structure SixthChord (P : ℝ) (X Y τ : ℝ → ℝ) : Prop where
  pos : 0 < P
  closedX : Function.Periodic X P
  closedY : Function.Periodic Y P
  cont : Continuous τ
  mono : Monotone τ
  winding : ∀ t, τ (t + P) = τ t + 2 * π
  velX : ∀ t, HasDerivAt X (cos (τ t)) t
  velY : ∀ t, HasDerivAt Y (sin (τ t)) t
  length : ∀ t, (X (t + P / 6) - X t)^2 + (Y (t + P / 6) - Y t)^2 = 4

private theorem slope_at {f g : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (g s) s)
    {a b : ℝ} (hab : a < b) :
    ∃ z ∈ Ioo a b, f b - f a = (b - a) * g z := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn (fun s _ => hd s)
  exact ⟨z, hz, by rw [he, mul_div_cancel₀ _ (sub_pos.mpr hab).ne']⟩

namespace SixthChord
variable {P : ℝ} {X Y τ : ℝ → ℝ} (c : SixthChord P X Y τ)
include c

/-- Were the arc as short as its chord, each interior velocity would agree with
the normalized chord. This proof uses a monotone projected displacement. -/
theorem straight_at (hshort : P / 6 = 2) (t : ℝ) :
    ∀ s ∈ Ioo t (t + P / 6),
      X (t + P / 6) - X t = 2 * cos (τ s) ∧ Y (t + P / 6) - Y t = 2 * sin (τ s) := by
  let A := X (t + P / 6) - X t
  let B := Y (t + P / 6) - Y t
  have hlen : A ^ 2 + B ^ 2 = 4 := c.length t
  let f (s : ℝ) := 2 * s - (A * X s + B * Y s)
  let g (s : ℝ) := 2 - (A * cos (τ s) + B * sin (τ s))
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hx := (c.velX s).const_mul A
    have hy := (c.velY s).const_mul B
    have h := ((hasDerivAt_id' s).const_mul (2 : ℝ)).fun_sub (hx.fun_add hy)
    rw [mul_one] at h
    exact h
  have hi (s : ℝ) : (A - 2 * cos (τ s))^2 + (B - 2 * sin (τ s))^2 = 4 * g s := by
    unfold g
    linear_combination hlen + 4 * Real.sin_sq_add_cos_sq (τ s)
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    nlinarith [hi s, sq_nonneg (A - 2 * cos (τ s)), sq_nonneg (B - 2 * sin (τ s))]
  have he : f (t + P / 6) = f t := by
    unfold f A B
    unfold A B at hlen
    nlinarith
  have hconst (s : ℝ) (hs : s ∈ Ioo t (t + P / 6)) : f s = f t :=
    le_antisymm ((hm hs.2.le).trans he.le) (hm hs.1.le)
  intro s hs
  have h₀ : HasDerivAt f 0 s := (hasDerivAt_const s (f t)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hconst)
  have hz := (hd s).unique h₀
  have hsquare := hi s
  rw [hz, mul_zero] at hsquare
  change A = _ ∧ B = _
  exact ⟨by nlinarith [sq_nonneg (B - 2 * sin (τ s))],
    by nlinarith [sq_nonneg (A - 2 * cos (τ s))]⟩

/-- All arcs cannot be straight, because the tangent winds once. -/
theorem not_short : P / 6 ≠ 2 := by
  intro hshort
  let f (s : ℝ) := cos (τ s - τ 0)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    let t := s - P / 12
    have hs : s ∈ Ioo t (t + P / 6) := by
      unfold t
      exact ⟨by linarith [c.pos], by linarith [c.pos]⟩
    apply (hasDerivAt_const s (f s)).congr_of_eventuallyEq
    apply Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs)
    intro z hz
    obtain ⟨ha, hb⟩ := c.straight_at hshort t s hs
    obtain ⟨hc, hd'⟩ := c.straight_at hshort t z hz
    change cos (τ z - τ 0) = cos (τ s - τ 0)
    rw [Real.cos_sub, Real.cos_sub, show cos (τ z) = cos (τ s) by linarith,
      show sin (τ z) = sin (τ s) by linarith]
  have hw := c.winding 0
  rw [zero_add] at hw
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc c.pos.le c.cont.continuousOn
    (show τ 0 + π ∈ Icc (τ 0) (τ P) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hs' : 0 < s := hs.1.lt_of_ne (by
    intro hz
    rw [← hz] at he
    linarith [Real.pi_pos])
  obtain ⟨_, _, hf⟩ := slope_at (g := fun _ => 0) hd hs'
  unfold f at hf
  rw [he, add_sub_cancel_left, sub_self, Real.cos_pi, Real.cos_zero] at hf
  linarith

/-- There may initially be straight subarcs, but no straight arc of length P/6. -/
theorem step_strict (s t : ℝ) (hst : s + P / 6 ≤ t) : τ s < τ t := by
  have hp : s < s + P / 6 := by linarith [c.pos]
  refine (c.mono (hp.le.trans hst)).lt_of_ne ?_
  intro he
  have ht (z : ℝ) (hz : z ∈ Ioo s (s + P / 6)) : τ z = τ s :=
    le_antisymm ((c.mono (hz.2.le.trans hst)).trans he.ge) (c.mono hz.1.le)
  obtain ⟨x, hx, hv⟩ := slope_at c.velX hp
  obtain ⟨y, hy, hw⟩ := slope_at c.velY hp
  have hlen := c.length s
  rw [hv, hw, ht x hx, ht y hy, add_sub_cancel_left] at hlen
  have hsquare : (P / 6)^2 = 4 := by
    linear_combination hlen - (P / 6)^2 * Real.sin_sq_add_cos_sq (τ s)
  exact c.not_short (by nlinarith [c.pos])

/-- The projection of the chord on the bisector has the positive sign.
Use the complementary arc if the tangent turns through more than π. -/
theorem sign (t : ℝ) :
    0 ≤ cos ((τ t + τ (t + P / 6)) / 2) * (X (t + P / 6) - X t) +
      sin ((τ t + τ (t + P / 6)) / 2) * (Y (t + P / 6) - Y t) := by
  let a := (τ t + τ (t + P / 6)) / 2
  let f (s : ℝ) := cos a * X s + sin a * Y s
  have hd (s : ℝ) : HasDerivAt f (cos (τ s - a)) s := by
    rw [Real.cos_sub, mul_comm (cos (τ s)), mul_comm (sin (τ s))]
    exact ((c.velX s).const_mul (cos a)).fun_add ((c.velY s).const_mul (sin a))
  have h : f t ≤ f (t + P / 6) := by
    rcases le_total (τ (t + P / 6) - τ t) π with h | h
    · have hp : t < t + P / 6 := by linarith [c.pos]
      obtain ⟨z, hz, he⟩ := slope_at hd hp
      have hc : 0 ≤ cos (τ z - a) := Real.cos_nonneg_of_mem_Icc
        ⟨by unfold a; linarith [c.mono hz.1.le], by unfold a; linarith [c.mono hz.2.le]⟩
      exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hp.le) hc).trans he.ge)
    · have hp : t + P / 6 < t + P := by linarith [c.pos]
      obtain ⟨z, hz, he⟩ := slope_at hd hp
      have hc : cos (τ z - a) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
        (by unfold a; linarith [c.mono hz.1.le])
        (by unfold a; linarith [c.mono hz.2.le, c.winding t])
      have hf : f (t + P) = f t := by unfold f; rw [c.closedX t, c.closedY t]
      rw [hf] at he
      exact sub_nonpos.mp (he.le.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.le) hc))
  unfold f a at h
  linarith

theorem normal (t : ℝ) :
    -(X (t + P / 6) - X t) * sin ((τ t + τ (t + P / 6)) / 2) +
      (Y (t + P / 6) - Y t) * cos ((τ t + τ (t + P / 6)) / 2) = 0 := by
  have hs (f : ℝ → ℝ) (q : ℝ) (hf : HasDerivAt f q (t + P / 6)) :
      HasDerivAt (fun s => f (s + P / 6)) q t := by
    simpa only [Function.comp_def, mul_one] using
      hf.comp t ((hasDerivAt_id' t).add_const (P / 6))
  have hx := (hs X _ (c.velX (t + P / 6))).fun_sub (c.velX t)
  have hy := (hs Y _ (c.velY (t + P / 6))).fun_sub (c.velY t)
  have hnorm : (fun s => (X (s + P / 6) - X s) * (X (s + P / 6) - X s) +
      (Y (s + P / 6) - Y s) * (Y (s + P / 6) - Y s)) = fun _ => (4 : ℝ) := by
    funext s
    simpa only [pow_two] using c.length s
  have hv := (hx.fun_mul hx).fun_add (hy.fun_mul hy)
  rw [hnorm] at hv
  have hd := hv.unique (hasDerivAt_const t (4 : ℝ))
  rw [Real.cos_sub_cos, Real.sin_sub_sin, add_comm (τ (t + P / 6)) (τ t)] at hd
  have ht : 0 < sin ((τ (t + P / 6) - τ t) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [c.step_strict t _ le_rfl])
      (by linarith [c.step_strict (t + P / 6) (t + P) (by linarith [c.pos]), c.winding t])
  apply (mul_eq_zero.mp (show sin ((τ (t + P / 6) - τ t) / 2) *
      (-(X (t + P / 6) - X t) * sin ((τ t + τ (t + P / 6)) / 2) +
      (Y (t + P / 6) - Y t) * cos ((τ t + τ (t + P / 6)) / 2)) = 0 by
    linear_combination hd / 4)).resolve_left ht.ne'

/-- The actual chord is twice the unit vector at the mean tangent angle. -/
theorem direction (t : ℝ) :
    X (t + P / 6) - X t = 2 * cos ((τ t + τ (t + P / 6)) / 2) ∧
    Y (t + P / 6) - Y t = 2 * sin ((τ t + τ (t + P / 6)) / 2) := by
  let A := X (t + P / 6) - X t
  let B := Y (t + P / 6) - Y t
  let a := (τ t + τ (t + P / 6)) / 2
  have hlen : A ^ 2 + B ^ 2 = 4 := c.length t
  have hn : -A * sin a + B * cos a = 0 := c.normal t
  have hs : 0 ≤ cos a * A + sin a * B := c.sign t
  have hsq : (cos a * A + sin a * B)^2 + (-A * sin a + B * cos a)^2 = 4 := by
    linear_combination hlen + (A^2 + B^2) * Real.sin_sq_add_cos_sq a
  rw [hn] at hsq
  have hp : cos a * A + sin a * B = 2 := by nlinarith
  change A = 2 * cos a ∧ B = 2 * sin a
  constructor
  · linear_combination cos a * hp - sin a * hn - A * Real.sin_sq_add_cos_sq a
  · linear_combination sin a * hp + cos a * hn - B * Real.sin_sq_add_cos_sq a

theorem lifted : ChordData P X Y τ (fun t => (τ t + τ (t + P / 6)) / 2) := by
  refine ⟨c.pos, c.step_strict, c.winding, ?_, c.velX, c.velY, c.closedX, c.closedY,
    fun t => (c.direction t).1, fun t => (c.direction t).2, ?_, ?_⟩
  · exact (c.cont.add (c.cont.comp (continuous_id.add continuous_const))).div_const _
  all_goals
    intro t
    have h₁ := c.step_strict t (t + P / 6) le_rfl
    have h₂ := c.step_strict (t + P / 6) (t + P) (by linarith [c.pos])
    rw [c.winding] at h₂
    exact ⟨by linarith, by linarith⟩

end SixthChord

/-- The complete analytic boundary conclusion, including the non-strict case. -/
theorem circle_of_constant_chord {P : ℝ} {X Y τ : ℝ → ℝ}
    (c : SixthChord P X Y τ) (shape : PeriodShape period topEnergy criticalPeriod)
    (hc : ContinuousOn period (Ioc 0 topEnergy)) (hphase : TurnClaim) :
    ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
      Y t = b - 2 * cos (t / 2 + δ) :=
  circle_of_period_and_phase c.lifted shape hc hphase

end FloatingHexagon
