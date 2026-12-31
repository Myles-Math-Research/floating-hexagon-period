import Challenge
import PeriodAngleSigns
import PeriodBounds
import Turning
import BlendIBP

/-! Comparison in the original AKZ coordinates, for the specific beta mixture.
The only geometric inputs are the representation and the integral identity
for the real edge turn. -/

open MeasureTheory Set Real
noncomputable section
namespace FloatingHexagon

theorem Representation.continuous_Ioc (rep : Representation) :
    ContinuousOn period (Ioc 0 topEnergy) := by
  have hM : 0 < topEnergy := by unfold topEnergy; positivity
  have hA : 0 < criticalPeriod := by unfold criticalPeriod; positivity
  have hc := (rep.2.1.mix_continuousOn hM hA).mono
    (show Ioc 0 topEnergy ⊆ Ioi 0 from fun _ hx => hx.1)
  apply hc.congr
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hl
  · simp [period, mix, div_self hM.ne']
  · exact rep.2.2 x ⟨hx.1, hl⟩

theorem Representation.edge_derivative (rep : Representation) (turn : TurnClaim) :
    ∀ h ∈ Ioo 0 topEnergy, 2 * deriv edgeTurn h = deriv period h + period h / h := by
  have hM : 0 < topEnergy := by unfold topEnergy; positivity
  have hA : 0 < criticalPeriod := by unfold criticalPeriod; positivity
  have shape := periodShape rep.2.1 hM hA rep.2.2
  exact phase_derivative shape rep.continuous_Ioc turn

theorem Representation.period_bound (rep : Representation) (h : ℝ)
    (hh : h ∈ Ioo (1 + √2) topEnergy) : criticalPeriod < period h ∧ period h < 4.36201 := by
  have hM : 0 < topEnergy := by unfold topEnergy; positivity
  have hA : 0 < criticalPeriod := by unfold criticalPeriod; positivity
  have hh' : h ∈ Ioo 0 topEnergy := ⟨lt_trans (by positivity) hh.1, hh.2⟩
  rw [rep.2.2 h hh']
  exact ⟨(rep.2.1.mix_bounds hM hA hh').1, rep.2.1.geometric_bound hh⟩

theorem compare_all (rep : Representation) (turn : TurnClaim)
    (n : ℕ) (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv (n + 1) edgeTurn h ∧
      (-1 : ℝ) ^ n * iteratedDeriv (n + 1) edgeTurn h <
        (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) period h := by
  have hM : 0 < topEnergy := by unfold topEnergy; positivity
  have hA : 0 < criticalPeriod := by unfold criticalPeriod; positivity
  have hpos : ∀ h ∈ Ioo 0 topEnergy, 0 < h := fun _ hx => hx.1
  let w := fun p : ℝ × ℝ => (1 - p.1) * (1 - p.2)
  have hw : Measurable w := (measurable_const.sub measurable_fst).mul
    (measurable_const.sub measurable_snd)
  have hs : ∀ᵐ p ∂betaLaw.prod betaLaw, (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
    filter_upwards [betaLaw_support] with z hz
    filter_upwards [betaLaw_support] with v hv
    exact ⟨hz, hv⟩
  have sB : ∀ᵐ p ∂betaLaw.prod betaLaw, 0 < blend p.1 p.2 ∧ blend p.1 p.2 < 1 :=
    hs.mono fun _ hp => blend_range hp.1 hp.2
  have sw : ∀ᵐ p ∂betaLaw.prod betaLaw, 0 < w p ∧ w p ≤ 1 := by
    filter_upwards [hs] with p hp
    have h1 := sub_pos.mpr hp.1.2
    have h2 := sub_pos.mpr hp.2.2
    refine ⟨mul_pos h1 h2, ?_⟩
    exact (mul_le_of_le_one_left h2.le (sub_le_self _ hp.1.1.le)).trans
      (sub_le_self _ hp.2.1.le)
  exact rep.2.1.derivative_sandwich hM hA isOpen_Ioo hpos rep.2.2 (rep.edge_derivative turn)
    blend_meas hw sB sw (fun _ hu => blend_ibp hu) n h hh

theorem compare_abs (rep : Representation) (turn : TurnClaim)
    (n : ℕ) (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    |iteratedDeriv (n + 1) edgeTurn h| < |iteratedDeriv (n + 1) period h| := by
  obtain ⟨hp, hl⟩ := compare_all rep turn n h hh
  have ha : |(-1 : ℝ) ^ n * iteratedDeriv (n + 1) edgeTurn h| <
      |(-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) period h| := by
    rw [abs_of_pos hp, abs_of_pos (hp.trans hl)]
    exact hl
  simpa [abs_mul] using ha

end FloatingHexagon
