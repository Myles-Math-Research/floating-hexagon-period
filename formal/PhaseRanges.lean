import PhaseCombination

/-! Exact physical ranges. Omitting order zero removes the lower constraint
on the coefficient, while the sharp upper constraint persists. -/

open Set Filter Real
open scoped Topology

noncomputable section
namespace FloatingHexagon.PhaseSum

theorem edge_low (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue) :
    Tendsto edgeTurn (𝓝[>] 0) atBot := by
  apply tendsto_atBot.2
  intro c
  filter_upwards [(period_zero rep).eventually (eventually_ge_atTop (4 * π + 1 - c)),
    (low_limit rep turn hl hr).eventually_le_const (show 4 * π < 4 * π + 1 by linarith)]
    with h hp hs
  linarith only [hp, hs]

private theorem edge_upper (rep : Representation) (turn : TurnClaim)
    (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) : edgeTurn h < criticalPeriod / 2 := by
  have shape := periodShape rep.2.1 top_pos critical_pos rep.2.2
  have hu := phaseOf_strictMono shape rep.continuous_Ioc (Ioo_subset_Ioc_self hh)
    (show topEnergy ∈ Ioc 0 topEnergy from ⟨top_pos, le_rfl⟩) hh.2
  unfold phaseOf at hu
  rw [intervalIntegral.integral_same, show period topEnergy = criticalPeriod by simp [period]] at hu
  linarith only [hu, turn h hh]

private theorem edge_deriv_pos (rep : Representation) (turn : TurnClaim)
    (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) : 0 < deriv edgeTurn h := by
  simpa using (compare_all rep turn 0 h hh).1

private theorem edge_cont (rep : Representation) (turn : TurnClaim) :
    ContinuousOn edgeTurn (Ioo 0 topEnergy) := by
  intro h hh
  exact (differentiableAt_of_deriv_ne_zero
    (edge_deriv_pos rep turn h hh).ne').continuousAt.continuousWithinAt

theorem edge_image (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue) :
    edgeTurn '' Ioo 0 topEnergy = Iio (2 * π / 3) := by
  rw [show 2 * π / 3 = criticalPeriod / 2 by unfold criticalPeriod; ring]
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => edge_upper rep turn x hx) ?_
  exact isPreconnected_Ioo.intermediate_value_Iio (le_principal_iff.mpr (Ioo_mem_nhdsGT top_pos))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT top_pos)) (edge_cont rep turn)
    (edge_low rep turn hl hr) (edge_high rep turn hl hr)

theorem edge_zero_unique (rep : Representation) (turn : TurnClaim)
    (hl : LeftValue) (hr : RightValue) :
    ∃! h, h ∈ Ioo 0 topEnergy ∧ edgeTurn h = 0 := by
  have hs : StrictMonoOn edgeTurn (Ioo 0 topEnergy) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (edge_cont rep turn)
      (fun h hh => edge_deriv_pos rep turn h (interior_subset hh))
  have hz : 0 ∈ edgeTurn '' Ioo 0 topEnergy := by
    rw [edge_image rep turn hl hr, mem_Iio]
    positivity
  obtain ⟨h, hh, he⟩ := hz
  exact ⟨h, ⟨hh, he⟩, fun _ hx => hs.injOn hx.1 hh (hx.2.trans he.symm)⟩

theorem sum_image (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue) :
    (fun h => period h + edgeTurn h) '' Ioo 0 topEnergy = Ioo (2 * π) (4 * π) := by
  have hc : ContinuousOn extension (Icc 0 topEnergy) :=
    (continuous hl hr).mono (fun _ hx => hx.1)
  have hd : StrictAntiOn extension (Icc 0 topEnergy) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    intro h hh
    have he : extension =ᶠ[𝓝 h] (fun x => period x + 1 * edgeTurn x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
      rw [one_mul, formula rep turn hl hr x hx]
    rw [he.deriv_eq]
    simpa using positive_orders rep turn (show (1 : ℝ) ≤ 1 from le_rfl) 0 h hh
  rw [image_congr (show EqOn (fun x => period x + edgeTurn x) extension (Ioo 0 topEnergy)
    from fun x hx => formula rep turn hl hr x hx),
    hc.image_Ioo_of_strictAntiOn top_pos.le hd, extension_top hl, extension_zero hl hr]

theorem orders_iff (rep : Representation) (turn : TurnClaim)
    (hl : LeftValue) (hr : RightValue) (a : ℝ) :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 < (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) (fun x => period x + a * edgeTurn x) h)
      ↔ a ≤ 1 := by
  refine ⟨fun hs => ?_, fun ha => positive_orders rep turn ha⟩
  let f := fun x => period x + a * edgeTurn x
  have hd : ∀ x ∈ Ioo 0 topEnergy, deriv f x < 0 := by
    intro x hx
    simpa [f] using hs 0 x hx
  have hm : StrictAntiOn f (Ioo 0 topEnergy) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro x hx
      exact (differentiableAt_of_deriv_ne_zero (hd x hx).ne).continuousAt.continuousWithinAt
    · exact fun x hx => hd x (interior_subset hx)
  by_contra! ha
  have hy := half_pos top_pos
  have hl' := half_lt_self top_pos
  let c := a * (4 * π + 1) - f (topEnergy / 2)
  have hp := (period_zero rep).eventually (eventually_ge_atTop (c / (a - 1)))
  have hu := (low_limit rep turn hl hr).eventually_le_const (show 4 * π < 4 * π + 1 by linarith)
  obtain ⟨x, hx, ht, hb⟩ := ((show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 (topEnergy / 2) from
    Ioo_mem_nhdsGT hy).and (hp.and hu)).exists
  have ht' := (div_le_iff₀ (sub_pos.mpr ha)).mp ht
  have hb' := mul_le_mul_of_nonneg_left hb (zero_lt_one.trans ha).le
  have hm' := hm (show x ∈ Ioo 0 topEnergy from ⟨hx.1, hx.2.trans hl'⟩)
    (show topEnergy / 2 ∈ Ioo 0 topEnergy from ⟨hy, hl'⟩) hx.2
  unfold c at ht'
  unfold f at ht' hm'
  linarith only [ht', hb', hm']

end FloatingHexagon.PhaseSum
