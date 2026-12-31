import PeriodSigns
import Challenge
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Strict alternating signs for every positive-order frequency derivative.

At each energy the normalized period derivatives are a strictly log-convex
sequence. The finite convolution argument is the strict form of Kaluza's
reciprocal-series sign criterion. It uses only derivatives at that energy.
No convergence of a Taylor series is required. -/

open MeasureTheory Filter Set Real
open scoped Topology

noncomputable section
namespace FloatingHexagon

/-- Strict Kaluza inequality in a finite recurrence. -/
private theorem positive_reciprocal {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ i, 0 < a i) (hl : ∀ i, a (i + 1) ^ 2 < a i * a (i + 2))
    (he : ∀ n, (∑ i ∈ Finset.range (n + 1), b i * a (n - i)) = c * a (n + 1))
    (n : ℕ) : 0 < b n := by
  have hr : StrictMono (fun j => a (j + 1) / a j) := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    rw [div_lt_div_iff₀ (ha i) (ha (i + 1))]
    simpa only [sq, mul_comm] using hl i
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply pos_of_mul_pos_left _ (ha 0).le
    cases n with
    | zero =>
      have h0 : b 0 * a 0 = c * a 1 := by simpa using he 0
      rw [h0]
      exact mul_pos hc (ha _)
    | succ n =>
      have hs : (∑ i ∈ Finset.range (n + 1), b i * a (n + 1 - i)) <
          (∑ i ∈ Finset.range (n + 1), b i * a (n - i)) * (a (n + 2) / a (n + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
          (fun i hi => ?_)
        have hni := Finset.mem_range.mp hi
        have hratio : a (n - i + 1) / a (n - i) < a (n + 2) / a (n + 1) :=
          hr (show n - i < n + 1 by omega)
        rw [div_lt_iff₀ (ha (n - i))] at hratio
        rw [show n + 1 - i = n - i + 1 by omega, mul_assoc, mul_comm (a (n - i))]
        exact mul_lt_mul_of_pos_left hratio (ih i hni)
      rw [he n] at hs
      have heq : c * a (n + 1) * (a (n + 2) / a (n + 1)) = c * a (n + 2) := by
        have hp := ha (n + 1)
        field_simp
      rw [heq] at hs
      have hr' := he (n + 1)
      rw [Finset.sum_range_succ, Nat.sub_self] at hr'
      linarith only [hs, hr']

private theorem coeff_mul {T V : ℝ → ℝ} {n : ℕ} {h : ℝ}
    (hv : ContDiffAt ℝ n V h) (ht : ContDiffAt ℝ n T h) :
    downCoeff (V * T) h n =
      ∑ i ∈ Finset.range (n + 1), downCoeff V h i * downCoeff T h (n - i) := by
  unfold downCoeff
  rw [iteratedDeriv_mul hv ht, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hni : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hf (j : ℕ) : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hw : (n.choose i : ℝ) / n.factorial =
      1 / ((i.factorial : ℝ) * (n - i).factorial) := by
    rw [div_eq_div_iff (hf n).ne' (mul_pos (hf i) (hf (n - i))).ne', one_mul, ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hni
  have hs : (-1 : ℝ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hni]
  calc
    _ = ((n.choose i : ℝ) / n.factorial) * (-1 : ℝ) ^ n * iteratedDeriv i V h *
          iteratedDeriv (n - i) T h := by ring
    _ = _ := by rw [hw, hs]; ring

private theorem smooth_at {D : Set ℝ} (hD : IsOpen D) {T : ℝ → ℝ}
    (hd : ∀ (j : ℕ) (x : ℝ), x ∈ D → DifferentiableAt ℝ (iteratedDeriv j T) x)
    {h : ℝ} (hh : h ∈ D) (n : ℕ) : ContDiffAt ℝ n T h := by
  have hp (j : ℕ) : DifferentiableOn ℝ (iteratedDeriv j T) D :=
    fun x hx => (hd j x hx).differentiableWithinAt
  have hs (j m : ℕ) : ContDiffOn ℝ m (iteratedDeriv j T) D := by
    induction m generalizing j with
    | zero => simpa using (hp j).continuousOn
    | succ m ih =>
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_deriv_of_isOpen hD).2 ⟨hp j, ?_, ?_⟩
      · simp
      · rw [← iteratedDeriv_succ]
        exact ih (j + 1)
  have he : ContDiffOn ℝ n T D := by simpa using hs 0 n
  exact he.contDiffAt (hD.mem_nhds hh)

private theorem reciprocal_convolution {D : Set ℝ} (hD : IsOpen D) {T : ℝ → ℝ}
    (hd : ∀ (j : ℕ) (x : ℝ), x ∈ D → DifferentiableAt ℝ (iteratedDeriv j T) x)
    (ht : ∀ x ∈ D, 0 < T x) {h : ℝ} (hh : h ∈ D) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      (-downCoeff (fun x => 2 * π / T x) h (i + 1)) * downCoeff T h (n - i)) =
      2 * π / T h * downCoeff T h (n + 1) := by
  let V := fun x => 2 * π / T x
  have he : V * T =ᶠ[𝓝 h] (fun _ => 2 * π) := by
    filter_upwards [hD.mem_nhds hh] with x hx
    exact div_mul_cancel₀ (2 * π) (ht x hx).ne'
  have hv : ContDiffAt ℝ (n + 1 : ℕ) V h :=
    contDiffAt_const.fun_div (smooth_at hD hd hh (n + 1)) (ht h hh).ne'
  have hz : downCoeff (V * T) h (n + 1) = 0 := by
    unfold downCoeff
    rw [he.iteratedDeriv_eq (n + 1), iteratedDeriv_const]
    simp
  rw [coeff_mul hv (smooth_at hD hd hh (n + 1)), Finset.sum_range_succ'] at hz
  have hv0 : downCoeff V h 0 = 2 * π / T h := by simp [V, downCoeff]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hv0] at hz
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact neg_eq_of_add_eq_zero_right hz

/-- The original frequency has the strict Bernstein signs at all positive orders. -/
theorem KernelLaw.frequency_alternating {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M A : ℝ} {T : ℝ → ℝ} (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A)
    {D : Set ℝ} (hD : IsOpen D) (hpos : ∀ h ∈ D, 0 < h)
    (hT : ∀ h ∈ D, T h = mix μ M A h)
    (n : ℕ) (h : ℝ) (hh : h ∈ D) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv (n + 1) (fun x => 2 * π / T x) h := by
  have ht (x : ℝ) (hx : x ∈ D) : 0 < T x := by
    simpa using k.alternating hM hA hD hpos hT 0 x hx
  have hf (j : ℕ) : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have ha (j : ℕ) : 0 < downCoeff T h j :=
    div_pos (k.alternating hM hA hD hpos hT j h hh) (hf j)
  have hp := positive_reciprocal
    (b := fun i => -downCoeff (fun x => 2 * π / T x) h (i + 1))
    (div_pos (mul_pos two_pos pi_pos) (ht h hh)) ha
    (fun i => k.normalized_logconvex hM hA hD hpos hT i h hh)
    (reciprocal_convolution hD (k.differentiable hM hA hD hpos hT) ht hh) n
  unfold downCoeff at hp
  rw [pow_succ, ← neg_div] at hp
  have hnum := (lt_div_iff₀ (hf (n + 1))).mp hp
  linarith only [hnum]

theorem Representation.frequency_alternating (rep : Representation)
    (n : ℕ) (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv (n + 1) (fun x => 2 * π / period x) h := by
  let : IsProbabilityMeasure mixLaw := rep.1
  have hM : 0 < topEnergy := by unfold topEnergy; positivity
  have hA : 0 < criticalPeriod := by unfold criticalPeriod; positivity
  exact rep.2.1.frequency_alternating hM hA isOpen_Ioo (fun _ hx => hx.1) rep.2.2 n h hh

end FloatingHexagon
