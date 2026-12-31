import PeriodClaim
import Hexagon
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The side phase and the half-perimeter obstruction

The period and phase are in the original arclength time for sides of length two.
Part I takes the period estimates and the phase integral as inputs.
Part II treats the chord angle, the labelled shape and its winding.
-/

noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon

/-- Formula from the weighted level measure, including its convenient value at the maximum. -/
def phaseOf (T : ℝ → ℝ) (M h : ℝ) : ℝ :=
  (T h - ∫ s in h..M, T s / s) / 2

private theorem phase_integrand_cont {T : ℝ → ℝ} {M : ℝ}
    (hc : ContinuousOn T (Ioc 0 M)) :
    ContinuousOn (fun s => T s / s) (Ioc 0 M) :=
  hc.div continuousOn_id (fun _ hs => hs.1.ne')

private theorem phase_period_diff {T : ℝ → ℝ} {M A h : ℝ} (shape : PeriodShape T M A)
    (hh : h ∈ Ioo 0 M) : DifferentiableAt ℝ T h := by
  have h1 := shape.alternating 1 h hh
  rw [iteratedDeriv_one, pow_one] at h1
  apply differentiableAt_of_deriv_ne_zero
  intro he
  rw [he, mul_zero] at h1
  exact lt_irrefl _ h1

/-- Differentiate the phase using the original energy coordinate. -/
theorem phaseOf_derivative {T : ℝ → ℝ} {M A h : ℝ} (shape : PeriodShape T M A)
    (hc : ContinuousOn T (Ioc 0 M)) (hh : h ∈ Ioo 0 M) :
    HasDerivAt (phaseOf T M) ((deriv T h + T h / h) / 2) h := by
  have hf := phase_integrand_cont hc
  have hi : IntervalIntegrable (fun s => T s / s) volume h M :=
    ContinuousOn.intervalIntegrable_of_Icc hh.2.le (hf.mono (by
      intro s hs
      exact ⟨hh.1.trans_le hs.1, hs.2⟩))
  have ho : ContinuousOn (fun s => T s / s) (Ioo 0 M) :=
    hf.mono Ioo_subset_Ioc_self
  have had := intervalIntegral.integral_hasDerivAt_left hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ho h hh)
    (ho.continuousAt (isOpen_Ioo.mem_nhds hh))
  have hd := (((phase_period_diff shape hh).hasDerivAt.fun_sub had).div_const (2 : ℝ))
  rw [sub_neg_eq_add] at hd
  exact hd

theorem phaseOf_derivative_pos {T : ℝ → ℝ} {M A h : ℝ} (shape : PeriodShape T M A)
    (hc : ContinuousOn T (Ioc 0 M)) (hh : h ∈ Ioo 0 M) :
    0 < deriv (phaseOf T M) h := by
  have hprod := (hasDerivAt_id' h).fun_mul (phase_period_diff shape hh).hasDerivAt
  have hp := shape.weighted_pos h hh
  rw [hprod.deriv] at hp
  rw [(phaseOf_derivative shape hc hh).deriv]
  apply div_pos _ (by norm_num)
  apply pos_of_mul_pos_right _ hh.1.le
  rw [mul_add, mul_div_cancel₀ _ hh.1.ne']
  linarith

theorem phase_derivative {T Δ : ℝ → ℝ} {M A : ℝ} (shape : PeriodShape T M A)
    (hc : ContinuousOn T (Ioc 0 M))
    (hphase : ∀ s ∈ Ioo 0 M, 2 * Δ s = T s - ∫ u in s..M, T u / u) :
    ∀ h ∈ Ioo 0 M, 2 * deriv Δ h = deriv T h + T h / h := by
  intro h hh
  have he : Filter.EventuallyEq (nhds h) Δ (phaseOf T M) := by
    exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hh) (fun x hx => by
      unfold phaseOf
      linarith [hphase x hx])
  rw [he.deriv_eq, (phaseOf_derivative shape hc hh).deriv]
  ring

theorem phaseOf_strictMono {T : ℝ → ℝ} {M A : ℝ} (shape : PeriodShape T M A)
    (hc : ContinuousOn T (Ioc 0 M)) :
    StrictMonoOn (phaseOf T M) (Ioc 0 M) := by
  intro h hh k hk hhk
  have hp : ContinuousOn (fun x => ∫ s in x..M, T s / s) (Icc h M) := by
    have hf : ContinuousOn (fun s => T s / s) (uIcc h M) := by
      rw [uIcc_of_le hh.2]
      exact (phase_integrand_cont hc).mono (fun s hs => ⟨hh.1.trans_le hs.1, hs.2⟩)
    have hprim := intervalIntegral.continuousOn_primitive_interval_left
      (μ := volume) hf.integrableOn_Icc
    rwa [uIcc_of_le hh.2] at hprim
  have ht : ContinuousOn T (Icc h M) :=
    hc.mono (fun s hs => ⟨hh.1.trans_le hs.1, hs.2⟩)
  have hmono : StrictMonoOn (phaseOf T M) (Icc h M) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc h M) ((ht.sub hp).div_const 2)
    rw [interior_Icc]
    intro s hs
    exact phaseOf_derivative_pos shape hc ⟨hh.1.trans hs.1, hs.2⟩
  exact hmono ⟨le_rfl, hh.2⟩ ⟨hhk.le, hk.2⟩ hhk

/-- The lower estimate needs only 4 M / 5 < h. -/
theorem phaseOf_gt {T : ℝ → ℝ} {M A h : ℝ} (shape : PeriodShape T M A)
    (hc : ContinuousOn T (Ioc 0 M)) (hA : 0 < A)
    (hh : h ∈ Ioo 0 M) (hlo : 4 * M / 5 < h) :
    3 * A / 8 < phaseOf T M h := by
  have hi : IntervalIntegrable (fun s => T s / s) volume h M :=
    ContinuousOn.intervalIntegrable_of_Icc hh.2.le
      ((phase_integrand_cont hc).mono (fun s hs => ⟨hh.1.trans_le hs.1, hs.2⟩))
  have ha := (shape.bounds h hh).1
  have hT := hA.trans ha
  have hb : (∫ s in h..M, T s / s) ≤ ∫ _s in h..M, T h / h := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hh.2.le hi intervalIntegrable_const
    intro s hs
    exact div_le_div₀ hT.le (shape.decreasing hh ⟨hh.1.trans hs.1, hs.2⟩ hs.1).le
      hh.1 hs.1.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  have hsmall : (M - h) * (T h / h) < T h / 4 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hh.1 (by norm_num : (0 : ℝ) < 4)]
    nlinarith [mul_lt_mul_of_pos_right hlo hT]
  unfold phaseOf
  linarith

theorem geometric_energy_gt {h : ℝ} (hh : 1 + √2 < h) :
    4 * (3 * √3 / 2) / 5 < h := by
  have hs2 : (7 : ℝ) / 5 < √2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs3 : √3 < (7 : ℝ) / 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  linarith

theorem geometric_phase_bounds {T Δ : ℝ → ℝ} {h : ℝ}
    (shape : PeriodShape T (3 * √3 / 2) (4 * π / 3))
    (hc : ContinuousOn T (Ioc 0 (3 * √3 / 2)))
    (hM : T (3 * √3 / 2) = 4 * π / 3)
    (hphase : ∀ s ∈ Ioo 0 (3 * √3 / 2),
      2 * Δ s = T s - ∫ u in s..(3 * √3 / 2), T u / u)
    (hh : h ∈ Ioo (1 + √2) (3 * √3 / 2)) :
    π / 2 < Δ h ∧ Δ h < 2 * π / 3 := by
  have h0 : h ∈ Ioo 0 (3 * √3 / 2) :=
    ⟨by linarith [Real.sqrt_nonneg 2, hh.1], hh.2⟩
  have he : Δ h = phaseOf T (3 * √3 / 2) h := by
    unfold phaseOf
    linarith [hphase h h0]
  rw [he]
  constructor
  · have hb := phaseOf_gt shape hc (by linarith [Real.pi_pos]) h0
      (geometric_energy_gt hh.1)
    linarith
  · have hu := phaseOf_strictMono shape hc (Ioo_subset_Ioc_self h0)
      (show 3 * √3 / 2 ∈ Ioc (0 : ℝ) (3 * √3 / 2) from
        ⟨h0.1.trans h0.2, le_rfl⟩) h0.2
    unfold phaseOf at hu ⊢
    rw [intervalIntegral.integral_same, hM] at hu
    linarith

/-- A real half-turn cannot be made from a whole number of turns in this range. -/
theorem half_turn_impossible {δ : ℝ} (hb : π / 2 < δ ∧ δ < 2 * π / 3)
    (j : ℕ) : (j : ℝ) * δ ≠ π := by
  intro hj
  have hd : 0 < δ := by linarith [hb.1, Real.pi_pos]
  by_cases h : j ≤ 1
  · have h' : (j : ℝ) ≤ 1 := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hd.le, hb.2, Real.pi_pos]
  · have h' : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j from Nat.lt_of_not_ge h)
    linarith [mul_le_mul_of_nonneg_right h' hd.le, hb.1]

/-! ## Chord kinematics -/

/-- Real lifts for a positively oriented C¹ arclength parametrization.
Closure of the original boundary gives a closed equilateral hexagon.
The endpoint inequalities express strict supporting lines. -/
structure ChordData (P : ℝ) (X Y τ θ : ℝ → ℝ) : Prop where
  pos : 0 < P
  mono : ∀ s t, s + P / 6 ≤ t → τ s < τ t
  winding : ∀ t, τ (t + P) = τ t + 2 * π
  cont : Continuous θ
  velX : ∀ t, HasDerivAt X (cos (τ t)) t
  velY : ∀ t, HasDerivAt Y (sin (τ t)) t
  closedX : Function.Periodic X P
  closedY : Function.Periodic Y P
  sideX : ∀ t, X (t + P / 6) - X t = 2 * cos (θ t)
  sideY : ∀ t, Y (t + P / 6) - Y t = 2 * sin (θ t)
  start : ∀ t, θ t - τ t ∈ Ioo 0 π
  finish : ∀ t, τ (t + P / 6) - θ t ∈ Ioo 0 π

/-- The two shape coordinates, using the three consecutive labelled side angles. -/
def turnX (P : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ (t + P / 3) - θ t

def turnY (P : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  π + θ t - θ (t + P / 6)

private theorem shift_deriv {f : ℝ → ℝ} {t d v : ℝ}
    (hf : HasDerivAt f v (t + d)) : HasDerivAt (fun s => f (s + d)) v t := by
  simpa only [Function.comp_def, mul_one] using hf.comp t ((hasDerivAt_id' t).add_const d)

private theorem six_closed {f g : ℝ → ℝ} {P : ℝ}
    (hp : Function.Periodic f P) (hg : ∀ t, f (t + P / 6) - f t = 2 * g t)
    (t d : ℝ) (hd : d = P / 6) :
    g t + g (t + d) + g (t + 2 * d) + g (t + 3 * d) +
      g (t + 4 * d) + g (t + 5 * d) = 0 := by
  have h₀ := hg t
  have h₁ := hg (t + d)
  have h₂ := hg (t + 2 * d)
  have h₃ := hg (t + 3 * d)
  have h₄ := hg (t + 4 * d)
  have h₅ := hg (t + 5 * d)
  rw [← hd] at h₀
  rw [show t + d + P / 6 = t + 2 * d by linarith] at h₁
  rw [show t + 2 * d + P / 6 = t + 3 * d by linarith] at h₂
  rw [show t + 3 * d + P / 6 = t + 4 * d by linarith] at h₃
  rw [show t + 4 * d + P / 6 = t + 5 * d by linarith] at h₄
  rw [show t + 5 * d + P / 6 = t + P by linarith, hp t] at h₅
  linarith

namespace ChordData
variable {P : ℝ} {X Y τ θ : ℝ → ℝ} (c : ChordData P X Y τ θ)
include c

/-- Unit endpoint velocities and the fixed length imply equal endpoint angles.
This differentiates the chord components, avoiding derivatives of the tangent. -/
theorem midpoint (t : ℝ) : 2 * θ t = τ t + τ (t + P / 6) := by
  have hx := (shift_deriv (c.velX (t + P / 6))).sub (c.velX t)
  have hy := (shift_deriv (c.velY (t + P / 6))).sub (c.velY t)
  have hnorm : (fun s => (X (s + P / 6) - X s) * (X (s + P / 6) - X s) +
      (Y (s + P / 6) - Y s) * (Y (s + P / 6) - Y s)) = fun _ => (4 : ℝ) := by
    funext s
    rw [c.sideX, c.sideY]
    nlinarith [Real.sin_sq_add_cos_sq (θ s)]
  have hv := (hx.mul hx).add (hy.mul hy)
  have hd := hv.unique (show HasDerivAt (fun s =>
      (X (s + P / 6) - X s) * (X (s + P / 6) - X s) +
      (Y (s + P / 6) - Y s) * (Y (s + P / 6) - Y s)) 0 t by
    rw [hnorm]
    exact hasDerivAt_const t _)
  change (cos (τ (t + P / 6)) - cos (τ t)) * (X (t + P / 6) - X t) +
      (X (t + P / 6) - X t) * (cos (τ (t + P / 6)) - cos (τ t)) +
      ((sin (τ (t + P / 6)) - sin (τ t)) * (Y (t + P / 6) - Y t) +
      (Y (t + P / 6) - Y t) * (sin (τ (t + P / 6)) - sin (τ t))) = 0 at hd
  rw [c.sideX, c.sideY] at hd
  have he : cos (θ t - τ t) = cos (τ (t + P / 6) - θ t) := by
    rw [Real.cos_sub, Real.cos_sub]
    linarith
  have h := Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self (c.start t))
    (Ioo_subset_Icc_self (c.finish t)) he
  linarith

/-- Derivative of the continuous lift of the chord direction. -/
theorem speed (t : ℝ) : HasDerivAt θ (sin (θ t - τ t)) t := by
  have hx := (shift_deriv (c.velX (t + P / 6))).sub (c.velX t)
  have hy := (shift_deriv (c.velY (t + P / 6))).sub (c.velY t)
  have hd := ((hy.const_mul (cos (θ t))).sub (hx.const_mul (sin (θ t)))).div_const 2
  have hf : HasDerivAt (fun x => sin (x - θ t)) 1 (θ t) := by
    simpa using ((hasDerivAt_id' (θ t)).sub_const (θ t)).sin
  have hcomp : (fun x => sin (x - θ t)) ∘ θ =
      (fun s => (cos (θ t) * (Y (s + P / 6) - Y s) -
        sin (θ t) * (X (s + P / 6) - X s)) / 2) := by
    funext s
    rw [Function.comp_apply, Real.sin_sub, c.sideX, c.sideY]
    ring
  have hk := HasDerivAt.of_comp_left (c.cont.continuousAt (x := t)) hf hd
    one_ne_zero (Filter.EventuallyEq.of_eq hcomp)
  have ha : τ (t + P / 6) - θ t = θ t - τ t := by linarith [c.midpoint t]
  have he : (cos (θ t) * (sin (τ (t + P / 6)) - sin (τ t)) -
      sin (θ t) * (cos (τ (t + P / 6)) - cos (τ t))) / 2 / 1 = sin (θ t - τ t) := by
    have h := congrArg Real.sin ha
    rw [Real.sin_sub, Real.sin_sub] at h
    rw [Real.sin_sub]
    linarith
  rw [he] at hk
  exact hk

/-- Every exterior angle lies between zero and π by the tangent lift. -/
theorem exterior (t : ℝ) : θ (t + P / 6) - θ t ∈ Ioo 0 π := by
  have h₁ := c.mono t (t + P / 6 + P / 6) (by linarith [c.pos])
  have h₂ := c.mono (t + P / 6 + P / 6) (t + P) (by linarith [c.pos])
  rw [c.winding] at h₂
  exact ⟨by linarith [c.midpoint t, c.midpoint (t + P / 6)],
    by linarith [c.midpoint t, c.midpoint (t + P / 6)]⟩

/-- Closure and the alternating sum of exterior angles force opposite sides. -/
theorem direction_half (t : ℝ) : θ (t + P / 2) = θ t + π := by
  let d := P / 6
  have h₁ := six_closed (g := fun s => cos (θ s)) c.closedX c.sideX t d rfl
  have h₂ := six_closed (g := fun s => sin (θ s)) c.closedY c.sideY t d rfl
  have hm (s : ℝ) : 2 * θ s = τ s + τ (s + d) := c.midpoint s
  have h₃ := hm (t + d)
  have h₄ := hm (t + 2 * d)
  have h₅ := hm (t + 3 * d)
  have h₆ := hm (t + 4 * d)
  have h₇ := hm (t + 5 * d)
  rw [show t + d + d = t + 2 * d by ring] at h₃
  rw [show t + 2 * d + d = t + 3 * d by ring] at h₄
  rw [show t + 3 * d + d = t + 4 * d by ring] at h₅
  rw [show t + 4 * d + d = t + 5 * d by ring] at h₆
  rw [show t + 5 * d + d = t + P by unfold d; ring, c.winding] at h₇
  have ha (s : ℝ) : θ (s + d) - θ s ∈ Ioo 0 π := c.exterior s
  have h₈ := ha (t + d)
  have h₉ := ha (t + 2 * d)
  have h₁₀ := ha (t + 4 * d)
  rw [show t + d + d = t + 2 * d by ring] at h₈
  rw [show t + 2 * d + d = t + 3 * d by ring] at h₉
  rw [show t + 4 * d + d = t + 5 * d by ring] at h₁₀
  rw [show t + P / 2 = t + 3 * d by unfold d; ring]
  exact hexagon_opposite h₁ h₂ (by linarith [hm t]) (ha t) h₈ h₉ h₁₀.1

/-- Half a perimeter is exactly a half-turn of the tangent lift.
The two endpoint angles have sum less than π, eliminating supplementary values. -/
theorem tangent_half (t : ℝ) : τ (t + P / 2) = τ t + π := by
  have hs : sin (θ (t + P / 2) - τ (t + P / 2)) = sin (θ t - τ t) := by
    have h := shift_deriv (c.speed (t + P / 2))
    rw [show (fun s => θ (s + P / 2)) = (fun s => θ s + π) by
      exact funext c.direction_half] at h
    exact h.unique ((c.speed t).add_const π)
  have h₁ := c.mono (t + P / 6) (t + P / 2) (by linarith [c.pos])
  have h₂ := c.mono (t + P / 2 + P / 6) (t + P) (by linarith [c.pos])
  rw [c.winding] at h₂
  let a := θ (t + P / 2) - τ (t + P / 2)
  let b := θ t - τ t
  have ha : 0 < a := (c.start _).1
  have hb : 0 < b := (c.start _).1
  have hsum : a + b < π := by
    unfold a b
    linarith [c.midpoint t, c.midpoint (t + P / 2)]
  have hp : 0 < cos ((a + b) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hz : sin a - sin b = 0 := sub_eq_zero.mpr hs
  rw [Real.sin_sub_sin] at hz
  have hn := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')).resolve_left
    (by norm_num : (2 : ℝ) ≠ 0)
  have he : (a - b) / 2 = 0 := Real.strictMonoOn_sin.injOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hn.trans Real.sin_zero.symm)
  unfold a b at he
  linarith [c.direction_half t]

theorem shape_half :
    Function.Periodic (fun t => (turnX P θ t, turnY P θ t)) (P / 2) := by
  intro t
  simp only [turnX, turnY]
  rw [show t + P / 2 + P / 3 = t + P / 3 + P / 2 by ring,
    show t + P / 2 + P / 6 = t + P / 6 + P / 2 by ring,
    c.direction_half, c.direction_half, c.direction_half]
  congr 1 <;> ring

/-- The three endpoint angles are the three interior angles less π/2 in cyclic order. -/
theorem angles (t : ℝ) :
    θ t - τ t = 2 * π - (turnX P θ t + turnY P θ t) - π / 2 ∧
    θ (t + P / 6) - τ (t + P / 6) = turnX P θ t - π / 2 ∧
    θ (t + P / 3) - τ (t + P / 3) = turnY P θ t - π / 2 := by
  have h₁ := c.midpoint t
  have h₂ := c.midpoint (t + P / 6)
  have h₃ := c.midpoint (t + P / 3)
  rw [show t + P / 6 + P / 6 = t + P / 3 by ring] at h₂
  rw [show t + P / 3 + P / 6 = t + P / 2 by ring, c.tangent_half] at h₃
  unfold turnX turnY
  exact ⟨by linarith, by linarith, by linarith⟩

theorem shape_region (t : ℝ) :
    π / 2 < turnX P θ t ∧ π / 2 < turnY P θ t ∧ turnX P θ t + turnY P θ t < 3 * π / 2 := by
  obtain ⟨ha, hb, hd⟩ := c.angles t
  exact ⟨by linarith [(c.start (t + P / 6)).1],
    by linarith [(c.start (t + P / 3)).1], by linarith [(c.start t).1]⟩

/-- Original arclength time, labelled side, and sign convention. -/
theorem flow (t : ℝ) :
    HasDerivAt θ (-cos (turnX P θ t + turnY P θ t)) t ∧
    HasDerivAt (turnX P θ) (cos (turnX P θ t + turnY P θ t) - cos (turnY P θ t)) t ∧
    HasDerivAt (turnY P θ) (cos (turnX P θ t) - cos (turnX P θ t + turnY P θ t)) t := by
  obtain ⟨ha, hb, hc⟩ := c.angles t
  have h₁ := c.speed t
  have h₂ := c.speed (t + P / 6)
  have h₃ := c.speed (t + P / 3)
  rw [ha, Real.sin_sub_pi_div_two, Real.cos_two_pi_sub] at h₁
  rw [hb, Real.sin_sub_pi_div_two] at h₂
  rw [hc, Real.sin_sub_pi_div_two] at h₃
  refine ⟨h₁, ?_, ?_⟩
  · rw [show cos (turnX P θ t + turnY P θ t) - cos (turnY P θ t) =
      -cos (turnY P θ t) - -cos (turnX P θ t + turnY P θ t) by ring]
    exact (shift_deriv h₃).sub h₁
  · rw [show cos (turnX P θ t) - cos (turnX P θ t + turnY P θ t) =
      -cos (turnX P θ t + turnY P θ t) - -cos (turnX P θ t) by ring]
    exact (h₁.const_add π).sub (shift_deriv h₂)

end ChordData

/-! ## One labelled orbit and the half-perimeter -/

/-- A positive period is a natural multiple of the least positive period. -/
theorem labelled_period_multiple {B : Type*} {f : ℝ → B} {R L : ℝ}
    (hR : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic f p} R)
    (hL : 0 < L) (hp : Function.Periodic f L) :
    ∃ j : ℕ, L = (j : ℝ) * R := by
  have hr : 0 < R := hR.1.1
  have hpR : Function.Periodic f R := hR.1.2
  let j := ⌊L / R⌋₊
  have h₁ : (j : ℝ) * R ≤ L :=
    (le_div_iff₀ hr).mp (Nat.floor_le (div_pos hL hr).le)
  have h₂ : L < ((j : ℝ) + 1) * R :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (L / R))
  refine ⟨j, le_antisymm ?_ h₁⟩
  by_contra hn
  have hh := lt_of_not_ge hn
  have he := hR.2 (show L - j * R ∈ {p : ℝ | 0 < p ∧ Function.Periodic f p} from
    ⟨sub_pos.mpr hh, hp.sub_period (hpR.nat_mul j)⟩)
  linarith

/-- Real-value accumulation of a periodic angular speed. -/
theorem turn_integral_mul {f : ℝ → ℝ} {R : ℝ}
    (hc : Continuous f) (hp : Function.Periodic f R) (j : ℕ) :
    (∫ t in 0..((j : ℝ) * R), f t) = (j : ℝ) * ∫ t in 0..R, f t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hshift : (∫ t in (j : ℝ) * R..R + (j : ℝ) * R, f t) = ∫ t in 0..R, f t := by
      have ht := intervalIntegral.integral_comp_add_right (a := 0) (b := R) f (j * R)
      rw [(hp.nat_mul j).funext, zero_add] at ht
      exact ht.symm
    rw [Nat.cast_succ, show ((j : ℝ) + 1) * R = R + (j : ℝ) * R by ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 ((j : ℝ) * R)) (hc.intervalIntegrable _ _),
      ih, hshift]
    ring

/-- The three labelled side integrals coincide by integrating the original equations.
Their average is the symmetric weight used in the coarea calculation. -/
theorem labelled_turn_eq {x y : ℝ → ℝ} {R : ℝ}
    (hp : Function.Periodic (fun t => (x t, y t)) R)
    (hx : ∀ t, HasDerivAt x (cos (x t + y t) - cos (y t)) t)
    (hy : ∀ t, HasDerivAt y (cos (x t) - cos (x t + y t)) t) :
    (∫ t in 0..R, -(cos (x t) + cos (y t) + cos (x t + y t)) / 3) =
      ∫ t in 0..R, -cos (x t + y t) := by
  have hxc : Continuous x := continuous_iff_continuousAt.mpr (fun t => (hx t).continuousAt)
  have hyc : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
  have hi : IntervalIntegrable (fun t => cos (x t)) volume 0 R :=
    (Real.continuous_cos.comp hxc).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => cos (y t)) volume 0 R :=
    (Real.continuous_cos.comp hyc).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun t => cos (x t + y t)) volume 0 R :=
    (Real.continuous_cos.comp (hxc.add hyc)).intervalIntegrable _ _
  have hxp : x R = x 0 := congrArg Prod.fst hp.eq
  have hyp : y R = y 0 := congrArg Prod.snd hp.eq
  have hu : (∫ t in 0..R, cos (x t + y t) - cos (y t)) = x R - x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hx t) (hk.sub hj)
  have hv : (∫ t in 0..R, cos (x t) - cos (x t + y t)) = y R - y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hy t) (hi.sub hk)
  rw [intervalIntegral.integral_sub hk hj, hxp] at hu
  rw [intervalIntegral.integral_sub hi hk, hyp] at hv
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hi.add hj) hk, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_neg]
  linarith

/-- A continuous lift gains exactly one real half-turn after an integral
number of full labelled shape cycles. -/
theorem ChordData.real_closure {P R : ℝ} {X Y τ θ : ℝ → ℝ}
    (c : ChordData P X Y τ θ)
    (hR : IsLeast {p : ℝ | 0 < p ∧
      Function.Periodic (fun t => (turnX P θ t, turnY P θ t)) p} R) :
    ∃ j : ℕ, (j : ℝ) * (∫ t in 0..R,
      -(cos (turnX P θ t) + cos (turnY P θ t) + cos (turnX P θ t + turnY P θ t)) / 3) = π := by
  have hp : Function.Periodic (fun t => (turnX P θ t, turnY P θ t)) R := hR.1.2
  obtain ⟨j, hj⟩ := labelled_period_multiple hR (half_pos c.pos) c.shape_half
  let b := fun t => -cos (turnX P θ t + turnY P θ t)
  have hb : Function.Periodic b R :=
    hp.comp (fun z => -cos (z.1 + z.2))
  have hxc : Continuous (turnX P θ) :=
    continuous_iff_continuousAt.mpr (fun t => (c.flow t).2.1.continuousAt)
  have hyc : Continuous (turnY P θ) :=
    continuous_iff_continuousAt.mpr (fun t => (c.flow t).2.2.continuousAt)
  have hbc : Continuous b := (Real.continuous_cos.comp (hxc.add hyc)).neg
  have htotal : (∫ t in 0..P / 2, b t) = θ (P / 2) - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (c.flow t).1)
      (hbc.intervalIntegrable _ _)
  have hhalf := c.direction_half 0
  rw [zero_add] at hhalf
  rw [hhalf, add_sub_cancel_left, hj, turn_integral_mul hbc hb] at htotal
  refine ⟨j, ?_⟩
  rw [labelled_turn_eq hp (fun t => (c.flow t).2.1) (fun t => (c.flow t).2.2)]
  exact htotal

/-- Exclude a nonconstant labelled geometric level. The orbit-to-density
identification and the phase formula are explicit analytic inputs. -/
theorem geometric_closure_impossible {T Δ : ℝ → ℝ} {h P : ℝ} {X Y τ θ : ℝ → ℝ}
    (shape : PeriodShape T (3 * √3 / 2) (4 * π / 3))
    (hc : ContinuousOn T (Ioc 0 (3 * √3 / 2)))
    (hM : T (3 * √3 / 2) = 4 * π / 3)
    (hphase : ∀ s ∈ Ioo 0 (3 * √3 / 2),
      2 * Δ s = T s - ∫ u in s..(3 * √3 / 2), T u / u)
    (hh : h ∈ Ioo (1 + √2) (3 * √3 / 2))
    (c : ChordData P X Y τ θ)
    (hperiod : IsLeast {p : ℝ | 0 < p ∧
      Function.Periodic (fun t => (turnX P θ t, turnY P θ t)) p} (T h))
    (hweight : Δ h = ∫ t in 0..T h,
      -(cos (turnX P θ t) + cos (turnY P θ t) + cos (turnX P θ t + turnY P θ t)) / 3) :
    False := by
  obtain ⟨j, hj⟩ := c.real_closure hperiod
  rw [← hweight] at hj
  exact half_turn_impossible (geometric_phase_bounds shape hc hM hphase hh) j hj

end FloatingHexagon
