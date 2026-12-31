import PeriodSigns

/-! Passage from the period to the signs of the edge rotation.
The first-derivative identity is an explicit input from the rotation calculation. -/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section
namespace FloatingHexagon.KernelLaw

variable {D : Set ℝ}

private theorem div_step {N V : ℝ → ℝ} {h r : ℝ} (hh : 0 < h)
    (he : V =ᶠ[𝓝 h] (fun x => N x / x)) (hd : HasDerivAt N r h) :
    HasDerivAt V ((r - V h) / h) h := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  rw [he.eq_of_nhds]
  convert! hd.fun_div (hasDerivAt_id' h) hh.ne' using 1
  field_simp

private theorem div_signs (hD : IsOpen D) (hpos : ∀ h ∈ D, 0 < h) {G V : ℝ → ℝ}
    (hG : ∀ (n : ℕ) (h : ℝ), h ∈ D → 0 < (-1 : ℝ) ^ n * iteratedDeriv n G h)
    (hV : ∀ h ∈ D, V h = (G h / 2) / h)
    (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n V h ∧
      HasDerivAt (iteratedDeriv n V)
        ((iteratedDeriv (n + 1) G h / 2 - ((n : ℝ) + 1) * iteratedDeriv n V h) / h) h := by
  have hd (j : ℕ) (x : ℝ) (hx : x ∈ D) :
      HasDerivAt (iteratedDeriv j G) (iteratedDeriv (j + 1) G x) x := by
    have hp := hG (j + 1) x hx
    rw [iteratedDeriv_succ] at hp ⊢
    exact (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hp.ne')).hasDerivAt
  induction n generalizing h with
  | zero =>
    constructor
    · have hp : 0 < G h := by simpa using hG 0 h hh
      simpa [hV h hh] using div_pos (div_pos hp two_pos) (hpos h hh)
    · have he : V =ᶠ[𝓝 h] (fun x => (G x / 2) / x) := by
        filter_upwards [hD.mem_nhds hh] with x hx
        exact hV x hx
      have hd0 : HasDerivAt G (deriv G h) h := by simpa using hd 0 h hh
      simpa using div_step (hpos h hh) he (hd0.div_const 2)
  | succ n ih =>
    have he : iteratedDeriv (n + 1) V =ᶠ[𝓝 h]
        (fun x => (iteratedDeriv (n + 1) G x / 2 - ((n : ℝ) + 1) * iteratedDeriv n V x) / x) := by
      filter_upwards [hD.mem_nhds hh] with x hx
      rw [iteratedDeriv_succ (n := n) (f := V)]
      exact (ih x hx).2.deriv
    constructor
    · have hg := hG (n + 1) h hh
      have hv := (ih h hh).1
      rw [he.eq_of_nhds, ← mul_div_assoc]
      refine div_pos ?_ (hpos h hh)
      have hp := mul_pos (show (0 : ℝ) < n + 1 by positivity) hv
      rw [pow_succ] at hg ⊢
      linarith only [hp, hg]
    · have hv : HasDerivAt (iteratedDeriv n V) (iteratedDeriv (n + 1) V h) h := by
        rw [he.eq_of_nhds]
        exact (ih h hh).2
      have hn := ((hd (n + 1) h hh).div_const 2).fun_sub (hv.const_mul ((n : ℝ) + 1))
      convert! div_step (hpos h hh) he hn using 1
      rw [Nat.cast_succ]
      ring_nf

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M A : ℝ} {T : ℝ → ℝ}

theorem angle_alternating (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A)
    (hD : IsOpen D) (hpos : ∀ h ∈ D, 0 < h) (hT : ∀ h ∈ D, T h = mix μ M A h)
    {Δ : ℝ → ℝ} (hΔ : ∀ h ∈ D, 2 * deriv Δ h = deriv T h + T h / h)
    (n : ℕ) (h : ℝ) (hh : h ∈ D) : 0 < (-1 : ℝ) ^ n * iteratedDeriv (n + 1) Δ h := by
  let W := fun x => x * T x
  have hp (j : ℕ) (x : ℝ) (hx : x ∈ D) :
      0 < (-1 : ℝ) ^ j * iteratedDeriv j (deriv W) x := by
    rw [← iteratedDeriv_succ']
    exact k.weighted_alternating hM hA hD hpos hT j x hx
  have he (x : ℝ) (hx : x ∈ D) : deriv Δ x = (deriv W x / 2) / x := by
    have hd : DifferentiableAt ℝ T x := by
      simpa using k.differentiable hM hA hD hpos hT 0 x hx
    have hxp := hpos x hx
    have eq := hΔ x hx
    unfold W
    rw [((hasDerivAt_id' x).fun_mul hd.hasDerivAt).deriv]
    field_simp at eq ⊢
    linarith only [eq]
  rw [iteratedDeriv_succ']
  exact (div_signs hD hpos hp he n h hh).1

section Comparison

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {B w : Ω → ℝ} {Δ : ℝ → ℝ}

private theorem iter_sum (hD : IsOpen D)
    (hT : ∀ (j : ℕ) (x : ℝ), x ∈ D → 0 < (-1 : ℝ) ^ j * iteratedDeriv j T x)
    (hΔ : ∀ (j : ℕ) (x : ℝ), x ∈ D → 0 < (-1 : ℝ) ^ j * iteratedDeriv (j + 1) Δ x)
    (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    iteratedDeriv n (fun x => -(deriv T x + deriv Δ x)) h =
      -(iteratedDeriv (n + 1) T h + iteratedDeriv (n + 1) Δ h) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun x => -(deriv T x + deriv Δ x)) =ᶠ[𝓝 h]
        (fun x => -(iteratedDeriv (n + 1) T x + iteratedDeriv (n + 1) Δ x)) := by
      filter_upwards [hD.mem_nhds hh] with x hx
      exact ih x hx
    have hT' := hT (n + 1 + 1) h hh
    have hΔ' := hΔ (n + 1) h hh
    rw [iteratedDeriv_succ] at hT' hΔ'
    have hdiff := ((differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hT'.ne')).hasDerivAt.fun_add
      (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hΔ'.ne')).hasDerivAt).fun_neg
    rw [iteratedDeriv_succ, he.deriv_eq, hdiff.deriv,
      iteratedDeriv_succ (n := n + 1) (f := T),
      iteratedDeriv_succ (n := n + 1) (f := Δ)]

variable (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A) (hD : IsOpen D)
    (hpos : ∀ h ∈ D, 0 < h) (hT : ∀ h ∈ D, T h = mix μ M A h)
    (hΔ : ∀ h ∈ D, 2 * deriv Δ h = deriv T h + T h / h)
    (hB : Measurable B) (hw : Measurable w)
    (sB : ∀ᵐ p ∂ν, 0 < B p ∧ B p < 1) (sw : ∀ᵐ p ∂ν, 0 < w p ∧ w p ≤ 1)
    (hibp : ∀ u : ℝ, 0 < u →
      (3 * (∫ b, b * ((1 - (1 - u) * b)⁻¹ ^ 2) ∂μ) -
        (∫ b, (1 - (1 - u) * b)⁻¹ ∂μ) / u) / 2 =
          3 * ∫ p, w p * ((1 - (1 - u) * B p)⁻¹ ^ 2) ∂ν)

include k hM hD hpos hT hΔ hibp

omit [IsProbabilityMeasure ν] in
theorem sum_slope (h : ℝ) (hh : h ∈ D) :
    -(deriv T h + deriv Δ h) =
      3 * A / M * ∫ p, w p * ((1 - (1 - h / M) * B p)⁻¹ ^ 2) ∂ν := by
  have hp := hpos h hh
  have he := hibp (h / M) (div_pos hp hM)
  rw [show -(deriv T h + deriv Δ h) = -(3 * deriv T h + T h / h) / 2 by
        linarith only [hΔ h hh], k.first_derivative hM hD hpos hT h hh, hT h hh]
  unfold mix
  rw [show 3 * A / M * (∫ p, w p * ((1 - (1 - h / M) * B p)⁻¹ ^ 2) ∂ν) =
      A / M * (3 * ∫ p, w p * ((1 - (1 - h / M) * B p)⁻¹ ^ 2) ∂ν) by ring_nf, ← he]
  field_simp
  ring_nf

include hA hB hw sB sw

/-- At every positive order the absolute edge-rotation derivative is strictly smaller
than the absolute period derivative. The integration-by-parts input is in normalized
energy, while both sides of the conclusion use the original energy. -/
theorem derivative_sandwich (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv (n + 1) Δ h ∧
      (-1 : ℝ) ^ n * iteratedDeriv (n + 1) Δ h <
        (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) T h := by
  have ht := k.alternating hM hA hD hpos hT
  have ha := k.angle_alternating hM hA hD hpos hT hΔ
  have he := k.sum_slope hM hD hpos hT hΔ hibp
  have hg := weighted_square_signs (T := fun x => -(deriv T x + deriv Δ x)) hB hw sB sw
    hM (show 0 < 3 * A / M by positivity) hD hpos he n h hh
  rw [iter_sum hD ht ha n h hh] at hg
  refine ⟨ha n h hh, ?_⟩
  rw [pow_succ]
  linarith only [hg]

theorem abs_derivative_lt (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    |iteratedDeriv (n + 1) Δ h| < |iteratedDeriv (n + 1) T h| := by
  obtain ⟨hp, hl⟩ := k.derivative_sandwich hM hA hD hpos hT hΔ hB hw sB sw hibp n h hh
  have ha : |(-1 : ℝ) ^ n * iteratedDeriv (n + 1) Δ h| <
      |(-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) T h| := by
    rw [abs_of_pos hp, abs_of_pos (hp.trans hl)]
    exact hl
  simpa [abs_mul] using ha

end Comparison

end FloatingHexagon.KernelLaw
