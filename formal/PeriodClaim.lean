import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Compact form of the period kernel and the analytic properties to be checked.
The variable `h` is the energy in the original time convention.
The geometric definition of the period is separate. -/

open MeasureTheory Set Real

noncomputable section
namespace FloatingHexagon

def mix (μ : Measure ℝ) (M A h : ℝ) : ℝ :=
  A * ∫ b, (1 - (1 - h / M) * b)⁻¹ ∂μ

structure KernelLaw (μ : Measure ℝ) : Prop where
  support : ∀ᵐ b ∂μ, 0 < b ∧ b < 1
  mean : (∫ b, b ∂μ) = 5 / 9
  second : (∫ b, b ^ 2 ∂μ) = 31 / 81

structure PeriodShape (T : ℝ → ℝ) (M A : ℝ) : Prop where
  alternating : ∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 M → 0 < (-1 : ℝ) ^ n * iteratedDeriv n T h
  decreasing : StrictAntiOn T (Ioo 0 M)
  gap : ∀ h ∈ Ioo 0 M, 2 * (deriv T h) ^ 2 < T h * deriv (deriv T) h
  freq_increasing : StrictMonoOn (fun h => 2 * π / T h) (Ioo 0 M)
  freq_concave : StrictConcaveOn ℝ (Ioo 0 M) (fun h => 2 * π / T h)
  weighted_pos : ∀ h ∈ Ioo 0 M, 0 < deriv (fun x => x * T x) h
  bounds : ∀ h ∈ Ioo 0 M, A < T h ∧ T h ≤ A * M / h

end FloatingHexagon
