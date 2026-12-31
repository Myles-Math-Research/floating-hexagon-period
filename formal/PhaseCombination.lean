import PhaseSum
import PeriodZero

/-! Sharp coefficient range for complete monotonicity on the physical interval.
Even pointwise nonnegativity forces the full range. Both boundary coefficients
give strict signs at every interior point, including order zero. -/

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section
namespace FloatingHexagon.PhaseSum

theorem period_high (rep : Representation) :
    Tendsto period (𝓝[<] topEnergy) (𝓝 criticalPeriod) := by
  have hc := (rep.continuous_Ioc topEnergy ⟨top_pos, le_rfl⟩).tendsto
  rw [show period topEnergy = criticalPeriod by simp [period]] at hc
  exact hc.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsLT top_pos) Ioo_subset_Ioc_self))

theorem edge_high (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue) :
    Tendsto edgeTurn (𝓝[<] topEnergy) (𝓝 (criticalPeriod / 2)) := by
  have he := (high_limit rep turn hl hr).sub (period_high rep)
  rw [show 2 * π - criticalPeriod = criticalPeriod / 2 by unfold criticalPeriod; ring] at he
  exact he.congr' (Eventually.of_forall fun _ => by ring)

theorem coeff_necessary (rep : Representation) (turn : TurnClaim)
    (hl : LeftValue) (hr : RightValue) {a : ℝ}
    (ha : ∀ h ∈ Ioo 0 topEnergy, 0 ≤ period h + a * edgeTurn h) :
    a ∈ Icc (-2 : ℝ) 1 := by
  constructor
  · have he := (period_high rep).add ((edge_high rep turn hl hr).const_mul a)
    have hn : 0 ≤ criticalPeriod + a * (criticalPeriod / 2) :=
      ge_of_tendsto he (eventually_of_mem (Ioo_mem_nhdsLT top_pos) ha)
    exact le_of_mul_le_mul_right (by linarith only [hn] :
      -2 * criticalPeriod ≤ a * criticalPeriod) critical_pos
  · by_contra! h
    have hp := (period_zero rep).eventually
      (eventually_gt_atTop (a * (4 * π + 1) / (a - 1)))
    have hs := (low_limit rep turn hl hr).eventually
      (gt_mem_nhds (show 4 * π < 4 * π + 1 by linarith))
    obtain ⟨x, hx, ht, hb⟩ := ((show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 topEnergy from
      Ioo_mem_nhdsGT top_pos).and (hp.and hs)).exists
    have ht' := (div_lt_iff₀ (sub_pos.mpr h)).mp ht
    have hb' := mul_lt_mul_of_pos_left hb (zero_lt_one.trans h)
    linarith only [ht', hb', ha x hx]

theorem sum_pos (rep : Representation) (turn : TurnClaim) (hl : LeftValue) (hr : RightValue)
    (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) : 0 < period h + edgeTurn h := by
  rw [formula rep turn hl hr h hh]
  have hn : 0 ≤ ∫ p, atom h p ∂law := by
    apply integral_nonneg_of_ae
    filter_upwards [support] with p hp
    exact (mul_pos (div_pos hp.2.1 hp.1.1) (inv_pos.mpr (R_pos hh.1.le hp.1))).le
  exact add_pos_of_pos_of_nonneg pi_pos
    (mul_nonneg (mul_pos (by norm_num) critical_pos).le hn)

private theorem value_pos (rep : Representation) (turn : TurnClaim)
    (hl : LeftValue) (hr : RightValue) {a : ℝ} (ha : a ∈ Icc (-2 : ℝ) 1)
    (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) : 0 < period h + a * edgeTurn h := by
  have shape := periodShape rep.2.1 top_pos critical_pos rep.2.2
  have ht := (shape.bounds h hh).1
  by_cases he : 0 ≤ edgeTurn h
  · have hu := phaseOf_strictMono shape rep.continuous_Ioc (Ioo_subset_Ioc_self hh)
      (show topEnergy ∈ Ioc 0 topEnergy from ⟨top_pos, le_rfl⟩) hh.2
    unfold phaseOf at hu
    rw [intervalIntegral.integral_same, show period topEnergy = criticalPeriod by simp [period]] at hu
    linarith only [hu, ht, turn h hh, mul_le_mul_of_nonneg_right ha.1 he]
  · linarith only [sum_pos rep turn hl hr h hh,
      mul_le_mul_of_nonpos_right ha.2 (le_of_not_ge he)]

private theorem iter_combination (rep : Representation) (turn : TurnClaim)
    (a : ℝ) (n : ℕ) (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    iteratedDeriv n (fun x => period x + a * edgeTurn x) h =
      iteratedDeriv n period h + a * iteratedDeriv n edgeTurn h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun x => period x + a * edgeTurn x) =ᶠ[𝓝 h]
        (fun x => iteratedDeriv n period x + a * iteratedDeriv n edgeTurn x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
      exact ih x hx
    obtain ⟨hd, ht⟩ := compare_all rep turn n h hh
    have hp := hd.trans ht
    rw [iteratedDeriv_succ] at hd hp
    have ht' := (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hp.ne')).hasDerivAt
    have hd' := (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hd.ne')).hasDerivAt
    rw [iteratedDeriv_succ, he.deriv_eq, (ht'.fun_add (hd'.const_mul a)).deriv,
      iteratedDeriv_succ (f := period), iteratedDeriv_succ (f := edgeTurn)]

theorem positive_orders (rep : Representation) (turn : TurnClaim) {a : ℝ} (ha : a ≤ 1)
    (n : ℕ) (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    0 < (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) (fun x => period x + a * edgeTurn x) h := by
  rw [iter_combination rep turn a _ h hh]
  obtain ⟨hd, ht⟩ := compare_all rep turn n h hh
  rw [pow_succ] at ht ⊢
  linarith only [ht, mul_le_mul_of_nonneg_right ha hd.le]

theorem complete_iff (rep : Representation) (turn : TurnClaim)
    (hl : LeftValue) (hr : RightValue) (a : ℝ) :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 < (-1 : ℝ) ^ n * iteratedDeriv n (fun x => period x + a * edgeTurn x) h) ↔
        a ∈ Icc (-2 : ℝ) 1 := by
  constructor
  · intro hc
    exact coeff_necessary rep turn hl hr (fun h hh => by simpa using (hc 0 h hh).le)
  · intro ha n h hh
    cases n with
    | zero => simpa using value_pos rep turn hl hr ha h hh
    | succ n => exact positive_orders rep turn ha.2 n h hh

theorem nonneg_iff (rep : Representation) (turn : TurnClaim)
    (hl : LeftValue) (hr : RightValue) (a : ℝ) :
    (∀ (n : ℕ) (h : ℝ), h ∈ Ioo 0 topEnergy →
      0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun x => period x + a * edgeTurn x) h) ↔
        a ∈ Icc (-2 : ℝ) 1 := by
  constructor
  · intro hc
    exact coeff_necessary rep turn hl hr (fun h hh => by simpa using hc 0 h hh)
  · exact fun ha n h hh => ((complete_iff rep turn hl hr a).mpr ha n h hh).le

end FloatingHexagon.PhaseSum
