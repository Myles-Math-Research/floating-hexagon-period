import PhaseKernel

/-! Recover the integration constant at the maximum using the continuous primitive.
No value of the geometric edge turn on the degenerate level is needed. -/

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section
namespace FloatingHexagon.PhaseSum

theorem critical_pos : 0 < criticalPeriod := by unfold criticalPeriod; positivity

private def gap (h : ℝ) := period h + phaseOf period topEnergy h - extension h

private theorem gap_continuous (rep : Representation) (hl : LeftValue) (hr : RightValue)
    {h : ℝ} (hh : h ∈ Ioo 0 topEnergy) :
    ContinuousOn gap (Icc h topEnergy) := by
  have ht : ContinuousOn period (Icc h topEnergy) :=
    rep.continuous_Ioc.mono (fun _ hs => ⟨hh.1.trans_le hs.1, hs.2⟩)
  have hp : ContinuousOn (fun x => ∫ s in x..topEnergy, period s / s) (Icc h topEnergy) := by
    have hf : ContinuousOn (fun s => period s / s) (uIcc h topEnergy) := by
      rw [uIcc_of_le hh.2.le]
      exact ht.div continuousOn_id (fun _ hs => (hh.1.trans_le hs.1).ne')
    have hprim := intervalIntegral.continuousOn_primitive_interval_left
      (μ := volume) hf.integrableOn_Icc
    rwa [uIcc_of_le hh.2.le] at hprim
  exact (ht.add ((ht.sub hp).div_const 2)).sub
    ((continuous hl hr).mono fun _ hs => hh.1.le.trans hs.1)

private theorem gap_derivative (rep : Representation) (hl : LeftValue) (hr : RightValue)
    {h : ℝ} (hh : h ∈ Ioo 0 topEnergy) :
    HasDerivAt gap 0 h := by
  have shape := periodShape rep.2.1 top_pos critical_pos rep.2.2
  have hp := shape.alternating 1 h hh
  rw [iteratedDeriv_one] at hp
  have ht := (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hp.ne')).hasDerivAt
  have hd := phaseOf_derivative shape rep.continuous_Ioc hh
  have he : ∀ x ∈ Ioo 0 topEnergy, 2 * deriv (phaseOf period topEnergy) x =
      deriv period x + period x / x := by
    intro x hx
    rw [(phaseOf_derivative shape rep.continuous_Ioc hx).deriv]
    ring
  have hs := rep.2.1.sum_slope (B := B) (w := L) (ν := law) top_pos isOpen_Ioo
    (fun _ hx => hx.1) rep.2.2 he (fun _ hu => blend_ibp hu) h hh
  rw [hd.deriv] at hs
  convert! (ht.fun_add hd).fun_sub (derivative hl hr hh.1) using 1
  unfold R
  linarith only [hs]

theorem sum_primitive (rep : Representation) (hl : LeftValue) (hr : RightValue)
    (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    period h + phaseOf period topEnergy h = extension h := by
  have htop : gap topEnergy = 0 := by
    simp [gap, phaseOf, extension_top hl, period, criticalPeriod]
    ring
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope gap (fun _ => 0) hh.2
    (gap_continuous rep hl hr hh)
    (fun _ hs => gap_derivative rep hl hr ⟨hh.1.trans hs.1, hs.2⟩)
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hx.symm).resolve_right (sub_ne_zero.mpr hh.2.ne'))
  exact sub_eq_zero.mp (he.symm.trans htop)

theorem formula (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue)
    (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    period h + edgeTurn h = extension h := by
  rw [← sum_primitive rep hl hr h hh]
  unfold phaseOf
  linarith only [turn h hh]

theorem low_limit (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue) :
    Tendsto (fun h => period h + edgeTurn h) (𝓝[>] 0) (𝓝 (4 * π)) := by
  have he := ((continuous hl hr) 0 (show (0 : ℝ) ≤ 0 from le_rfl)).mono Ioi_subset_Ici_self
  rw [ContinuousWithinAt, extension_zero hl hr] at he
  exact he.congr' (eventually_of_mem (Ioo_mem_nhdsGT top_pos)
    (fun x hx => (formula rep turn hl hr x hx).symm))

theorem high_limit (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue) :
    Tendsto (fun h => period h + edgeTurn h) (𝓝[<] topEnergy) (𝓝 (2 * π)) := by
  have he := (continuous hl hr).continuousAt (Ici_mem_nhds top_pos)
  rw [ContinuousAt, extension_top hl] at he
  exact (he.mono_left nhdsWithin_le_nhds).congr' (eventually_of_mem (Ioo_mem_nhdsLT top_pos)
    (fun x hx => (formula rep turn hl hr x hx).symm))

end FloatingHexagon.PhaseSum
