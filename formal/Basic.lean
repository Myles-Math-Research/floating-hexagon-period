import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-! Common definitions for the beta integrals. -/
noncomputable section
open MeasureTheory Set Real ProbabilityTheory
namespace FloatingHexagon

def unitI : Set ℝ := Ioo 0 1

def weight (z : ℝ) : ℝ := z ^ ((-1 : ℝ) / 3) * (1 - z) ^ ((-2 : ℝ) / 3)

def blend (z w : ℝ) : ℝ := z * w + (1 - z) * (1 - w)

def betaLaw : Measure ℝ := betaMeasure (2 / 3) (1 / 3)

def mixLaw : Measure ℝ :=
  (betaLaw.prod betaLaw).map (fun p : ℝ × ℝ => blend p.1 p.2)

def betaMoment (n : ℕ) : ℝ :=
  (∫ x in unitI, weight (1 - x) * x ^ n) * (∫ y in unitI, weight y * y ^ n)

def rawMix (u : ℝ) : ℝ :=
  ∫ z in unitI, weight z * ∫ w in unitI, weight w * (1 - (1 - u) * blend z w)⁻¹

end FloatingHexagon
