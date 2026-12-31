import Classification
import PhaseRanges

/-!
Sharpness at every fixed positive derivative order.
The sum stays bounded, so its signed derivatives grow at most like inverse
powers of the height. The differentiated phase identity gives the period
derivatives an additional factor of the period, which diverges.
-/

open Set Filter Real
open scoped Topology
noncomputable section
namespace FloatingHexagon

namespace Sharp

def alt (f : ℝ → ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (-1 : ℝ)^n * iteratedDeriv n f h

def G (n : ℕ) (h : ℝ) : ℝ := alt period n h + alt edgeTurn n h
def U (n : ℕ) (h : ℝ) : ℝ := alt period n h - 2 * alt edgeTurn n h

variable {h : ℝ}

theorem posF (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    0 < alt period n h := original_shape.alternating n h hh

theorem negD (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    alt edgeTurn (n+1) h < 0 := by
  have hs := (compare_all original_representation original_turn n h hh).1
  unfold alt
  rw [pow_succ]
  linarith only [hs]

private theorem rangeG (hh : h ∈ Ioo 0 topEnergy) :
    G 0 h ∈ Ioo (2*π) (4*π) := by
  rw [← PhaseSum.sum_image original_representation original_turn left_value right_value]
  exact ⟨h, hh, by simp [G, alt]⟩

theorem posG (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) : 0 < G n h := by
  cases n with
  | zero => exact lt_trans (by positivity) (rangeG hh).1
  | succ n =>
    have hs := (compare_all original_representation original_turn n h hh).2
    unfold G alt
    rw [pow_succ] at hs ⊢
    linarith only [hs]

private theorem alt_deriv {f : ℝ → ℝ} (n : ℕ) (hn : alt f (n+1) h ≠ 0) :
    HasDerivAt (alt f n) (-alt f (n+1) h) h := by
  unfold alt at hn ⊢
  rw [iteratedDeriv_succ] at hn ⊢
  have hd := (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hn)).hasDerivAt
  convert! hd.const_mul ((-1 : ℝ)^n) using 1
  rw [pow_succ]
  ring

private theorem dG (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    HasDerivAt (G n) (-G (n+1) h) h := by
  have hf := alt_deriv n (posF (n+1) hh).ne'
  have hd := alt_deriv n (negD n hh).ne
  unfold G
  convert! hf.fun_add hd using 1
  ring

private theorem dU (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    HasDerivAt (U n) (-U (n+1) h) h := by
  have hf := alt_deriv n (posF (n+1) hh).ne'
  have hd := alt_deriv n (negD n hh).ne
  unfold U
  convert! hf.fun_sub (hd.const_mul 2) using 1
  ring

/-- Differentiate h (2Δ' - T') = T, keeping the signs in the coefficients. -/
theorem recurrence (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    h * U (n+1) h = alt period n h + (n : ℝ) * U n h := by
  induction n generalizing h with
  | zero =>
    have he := original_representation.edge_derivative original_turn h hh
    have hp := congrArg (fun x => x * h) he
    simp only [add_mul, div_mul_cancel₀ _ hh.1.ne'] at hp
    simp [U, alt]
    linarith only [hp]
  | succ n ih =>
    have he : (fun x => x * U (n+1) x) =ᶠ[𝓝 h]
        (fun x => alt period n x + (n : ℝ) * U n x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx using ih hx
    have hL := (hasDerivAt_id' h).fun_mul (dU (n+1) hh)
    have hR := (alt_deriv n (posF (n+1) hh).ne').fun_add ((dU n hh).const_mul (n : ℝ))
    have heq := hL.unique (hR.congr_of_eventuallyEq he)
    rw [Nat.cast_succ]
    linarith only [heq]

private theorem lower_step (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    alt period n h ≤ 3*h * alt period (n+1) h := by
  have hn : 0 ≤ (n : ℝ) * U n h := by
    cases n with
    | zero => simp
    | succ n =>
      apply mul_nonneg (Nat.cast_nonneg _)
      unfold U
      linarith only [posF (n+1) hh, negD n hh]
  have hu : U (n+1) h ≤ 3 * alt period (n+1) h := by
    have hs := posG (n+1) hh
    unfold G at hs
    unfold U
    linarith only [hs]
  linarith only [recurrence n hh, hn, mul_le_mul_of_nonneg_left hu hh.1.le]

private theorem lower (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    period h ≤ (3*h)^n * alt period n h := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (lower_step n hh)
      (pow_nonneg (mul_nonneg (by norm_num) hh.1.le) n))

private theorem slope (n : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < topEnergy) :
    ∃ t ∈ Ioo u v, G n u - G n v = (v-u) * G (n+1) t := by
  have hd (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt (G n) (-G (n+1) t) t :=
    dG n ⟨hu.trans_le ht.1, ht.2.trans_lt hv⟩
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (G n) (fun x => -G (n+1) x) huv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  refine ⟨t, ht, ?_⟩
  linarith only [(eq_div_iff (sub_pos.mpr huv).ne').mp he]

private theorem upper_step (n : ℕ) (hh : h ∈ Ioo 0 topEnergy) :
    h/2 * G (n+1) h ≤ G n (h/2) := by
  obtain ⟨t, ht, he⟩ := slope n (half_pos hh.1) (half_lt_self hh.1) hh.2
  obtain ⟨u, hu, hd⟩ := slope (n+1) ((half_pos hh.1).trans ht.1) ht.2 hh.2
  have hu' : u ∈ Ioo 0 topEnergy :=
    ⟨(half_pos hh.1).trans (ht.1.trans hu.1), hu.2.trans hh.2⟩
  have hmono : G (n+1) h ≤ G (n+1) t := by
    exact sub_nonneg.mp (hd.symm ▸ mul_nonneg (sub_nonneg.mpr ht.2.le) (posG _ hu').le)
  linarith only [he, posG n hh, mul_le_mul_of_nonneg_left hmono (half_pos hh.1).le]

theorem upper (n : ℕ) :
    ∃ C : ℝ, ∀ h ∈ Ioo 0 topEnergy, h^n * G n h ≤ C := by
  induction n with
  | zero =>
    refine ⟨4 * π, fun h hh => ?_⟩
    rw [pow_zero, one_mul]
    exact (rangeG hh).2.le
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2^(n+1) * C, fun h hh => ?_⟩
    have hh' : h/2 ∈ Ioo 0 topEnergy := ⟨half_pos hh.1, (half_lt_self hh.1).trans hh.2⟩
    calc
      h^(n+1) * G (n+1) h =
          2^(n+1) * ((h/2)^n * ((h/2) * G (n+1) h)) := by
        rw [← mul_assoc ((h/2)^n), ← pow_succ, ← mul_assoc ((2 : ℝ)^(n+1)),
          ← mul_pow, show 2 * (h/2) = h by ring]
      _ ≤ 2^(n+1) * C := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (upper_step n hh) (pow_nonneg hh'.1.le n)).trans (hC _ hh'))
        (by positivity)

theorem relative_sum_zero (n : ℕ) :
    Tendsto (fun h => G n h / alt period n h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := upper n
  have hb : Tendsto (fun h => 3^n * C / period h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (period_zero original_representation)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT top_pos] with h hh
    exact div_nonneg (posG n hh).le (posF n hh).le
  · filter_upwards [Ioo_mem_nhdsGT top_pos] with h hh
    have ht : 0 < period h := (PhaseSum.critical_pos.trans (original_shape.bounds h hh).1)
    rw [div_le_div_iff₀ (posF n hh) ht]
    calc
      G n h * period h ≤ G n h * ((3*h)^n * alt period n h) :=
        mul_le_mul_of_nonneg_left (lower n hh) (posG n hh).le
      _ = 3^n * (h^n * G n h) * alt period n h := by rw [mul_pow]; ring
      _ ≤ 3^n * C * alt period n h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC h hh) (by positivity)) (posF n hh).le

end Sharp

open Sharp in
/-- No fixed derivative order permits a smaller uniform comparison constant. -/
theorem sharp_turn_comparison (n : ℕ) :
    Tendsto (fun h => |iteratedDeriv (n+1) edgeTurn h| / |iteratedDeriv (n+1) period h|)
      (𝓝[>] 0) (𝓝 1) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (relative_sum_zero (n+1))
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT top_pos] with h hh
  have hd : |iteratedDeriv (n+1) edgeTurn h| = -alt edgeTurn (n+1) h := by
    rw [← abs_of_neg (negD n hh)]
    simp [alt, abs_mul]
  have hp : |iteratedDeriv (n+1) period h| = alt period (n+1) h := by
    rw [← abs_of_pos (posF (n+1) hh)]
    simp [alt, abs_mul]
  change 1 - G (n+1) h / alt period (n+1) h = _
  rw [hd, hp]
  unfold G
  field_simp [(posF (n+1) hh).ne']
  ring

end FloatingHexagon
