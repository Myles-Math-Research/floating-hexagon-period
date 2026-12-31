import Basic
import PeriodClaim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The reference question. Definitions here use the AKZ arclength parameter,
side length 2, and the energy H, with no time rescaling.
See arXiv:2604.10330v1 (2.4), (2.8), (2.11), (2.12), and Section 4. -/

open MeasureTheory Set Real
noncomputable section
namespace FloatingHexagon

def energy (x y : ℝ) : ℝ := sin x + sin y - sin (x + y)
def topEnergy : ℝ := 3 * √3 / 2
def criticalPeriod : ℝ := 4 * π / 3
def vx (x y : ℝ) : ℝ := cos (x + y) - cos y
def vy (x y : ℝ) : ℝ := cos x - cos (x + y)

def speedSq (h a : ℝ) : ℝ :=
  sin a ^ 2 - (h + sin (2 * a)) ^ 2 / 4

def arc (h : ℝ) : Set ℝ :=
  {a | 0 < a ∧ a < π ∧ 0 < speedSq h a}

/-- Two traversals in the coordinate a = (x + y) / 2.
The assigned value at the centre is a limit, not a return time. -/
def period (h : ℝ) : ℝ :=
  if h = topEnergy then criticalPeriod else
    2 * ∫ a in arc h, (√(speedSq h a))⁻¹

/-- Real lift of the turn of side one: its angular speed is -cos(x+y). -/
def edgeTurn (h : ℝ) : ℝ :=
  2 * ∫ a in arc h, -cos (2 * a) * (√(speedSq h a))⁻¹

def AKZQuestion : Prop :=
  StrictAntiOn period (Ioo (1 + √2) topEnergy)

def Representation : Prop :=
  IsProbabilityMeasure mixLaw ∧ KernelLaw mixLaw ∧
  ∀ h ∈ Ioo 0 topEnergy, period h = mix mixLaw topEnergy criticalPeriod h

def MomentClaim : Prop :=
  ∀ n : ℕ, (∫ h in Ioo 0 topEnergy, (h / topEnergy) ^ (2 * n) * period h) =
    2 * π ^ 2 * ((Nat.factorial (3 * n) : ℝ) / (27 ^ n * (Nat.factorial n : ℝ) ^ 3))

def TurnClaim : Prop :=
  ∀ h ∈ Ioo 0 topEnergy,
    2 * edgeTurn h = period h - ∫ s in h..topEnergy, period s / s

def ClosureClaim : Prop :=
  ∀ h ∈ Ioo (1 + √2) topEnergy,
    π / 2 < edgeTurn h ∧ edgeTurn h < 2 * π / 3 ∧
    ∀ j : ℕ, (j : ℝ) * edgeTurn h ≠ π

def Claim : Prop :=
  AKZQuestion ∧ Representation ∧ MomentClaim ∧
  PeriodShape period topEnergy criticalPeriod ∧ TurnClaim ∧ ClosureClaim

end FloatingHexagon
