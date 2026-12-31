import PeriodComparison

/-! The bounded Stieltjes kernel for the sum of the period and the lifted edge turn.
The two beta integrals enter only as their scalar values. The domination at zero
uses their sum and therefore controls both endpoints at once. -/

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section
namespace FloatingHexagon.PhaseSum

abbrev law := betaLaw.prod betaLaw
def B (p : ℝ × ℝ) := blend p.1 p.2
def L (p : ℝ × ℝ) := (1 - p.1) * (1 - p.2)
def left (p : ℝ × ℝ) := L p / B p
def right (p : ℝ × ℝ) := L p / (1 - B p)
abbrev LeftValue : Prop := (∫ p, left p ∂law) = 1 / 4
abbrev RightValue : Prop := (∫ p, right p ∂law) = 1 / 2
def R (h : ℝ) (p : ℝ × ℝ) := 1 - (1 - h / topEnergy) * B p
def atom (h : ℝ) (p : ℝ × ℝ) := left p * (R h p)⁻¹
def extension (h : ℝ) := π + 3 * criticalPeriod * ∫ p, atom h p ∂law

theorem top_pos : 0 < topEnergy := by unfold topEnergy; positivity

theorem support : ∀ᵐ p ∂law, (0 < B p ∧ B p < 1) ∧ (0 < L p ∧ L p ≤ 1) := by
  have hs : ∀ᵐ p ∂law, (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
    filter_upwards [betaLaw_support] with z hz
    filter_upwards [betaLaw_support] with v hv
    exact ⟨hz, hv⟩
  filter_upwards [hs] with p hp
  have h1 := sub_pos.mpr hp.1.2
  have h2 := sub_pos.mpr hp.2.2
  refine ⟨blend_range hp.1 hp.2, mul_pos h1 h2, ?_⟩
  exact (mul_le_of_le_one_left h2.le (sub_le_self _ hp.1.1.le)).trans
    (sub_le_self _ hp.2.1.le)

theorem R_pos {h : ℝ} (hh : 0 ≤ h) {p : ℝ × ℝ} (hp : 0 < B p ∧ B p < 1) :
    0 < R h p := by
  unfold R
  linarith only [hp.2, mul_nonneg (div_nonneg hh top_pos.le) hp.1.le]

private theorem zero_eq : atom 0 =ᵐ[law] fun p => left p + right p := by
  filter_upwards [support] with p hp
  have hb := hp.1.1
  have hn := sub_pos.mpr hp.1.2
  simp only [atom, left, right, R, zero_div, sub_zero, one_mul]
  field_simp
  ring

private theorem left_int (hl : LeftValue) : Integrable left law :=
  Integrable.of_integral_ne_zero (ne_of_eq_of_ne hl (by norm_num))

private theorem right_int (hr : RightValue) : Integrable right law :=
  Integrable.of_integral_ne_zero (ne_of_eq_of_ne hr (by norm_num))

private theorem int_zero (hl : LeftValue) (hr : RightValue) : Integrable (atom 0) law :=
  ((left_int hl).add (right_int hr)).congr zero_eq.symm

theorem extension_zero (hl : LeftValue) (hr : RightValue) : extension 0 = 4 * π := by
  unfold extension
  rw [integral_congr_ae zero_eq, integral_add (left_int hl) (right_int hr), hl, hr]
  unfold criticalPeriod
  ring

theorem extension_top (hl : LeftValue) : extension topEnergy = 2 * π := by
  have he : atom topEnergy = left := by
    ext p
    simp [atom, R, div_self top_pos.ne']
  unfold extension
  rw [he, hl]
  unfold criticalPeriod
  ring

private theorem dominated {h : ℝ} (hh : 0 ≤ h) : ∀ᵐ p ∂law, ‖atom h p‖ ≤ atom 0 p := by
  filter_upwards [support] with p hp
  have hm : R 0 p ≤ R h p := by
    simp only [R, zero_div, sub_zero, one_mul]
    linarith only [mul_nonneg (div_nonneg hh top_pos.le) hp.1.1.le]
  have hw : 0 < left p := div_pos hp.2.1 hp.1.1
  unfold atom
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hw (inv_pos.mpr (R_pos hh hp.1)))]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (R_pos le_rfl hp.1) hm) hw.le

private theorem atom_meas (h : ℝ) : Measurable (atom h) := by
  unfold atom R left B L blend
  fun_prop

theorem atom_int (hl : LeftValue) (hr : RightValue) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (atom h) law :=
  (int_zero hl hr).mono' (atom_meas h).aestronglyMeasurable (dominated hh)

theorem continuous (hl : LeftValue) (hr : RightValue) :
    ContinuousOn extension (Ici 0) := by
  have hc : ContinuousOn (fun h => ∫ p, atom h p ∂law) (Ici 0) := by
    refine continuousOn_of_dominated (F := atom) (fun x _ => (atom_meas x).aestronglyMeasurable)
      (fun _ hx => dominated hx) (int_zero hl hr) ?_
    filter_upwards [support] with p hp
    have hc : ContinuousOn (fun h => R h p) (Ici 0) := by unfold R; fun_prop
    exact continuousOn_const.mul (hc.inv₀ fun _ hx => (R_pos hx hp.1).ne')
  exact continuousOn_const.add (continuousOn_const.mul hc)

theorem infinity (hl : LeftValue) (hr : RightValue) : Tendsto extension atTop (𝓝 π) := by
  have he : Tendsto (fun h => ∫ p, atom h p ∂law) atTop (𝓝 0) := by
    have he' : Tendsto (fun h => ∫ p, atom h p ∂law) atTop (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂law)) := by
      refine tendsto_integral_filter_of_dominated_convergence (F := atom) (f := fun _ => 0)
        (atom 0) (Eventually.of_forall fun h => (atom_meas h).aestronglyMeasurable)
        ((eventually_ge_atTop 0).mono fun _ hx => dominated hx) (int_zero hl hr) ?_
      filter_upwards [support] with p hp
      have hR : Tendsto (fun h => R h p) atTop atTop := by
        apply tendsto_atTop.2
        intro t
        filter_upwards [eventually_ge_atTop (t / (B p / topEnergy))] with h hh
        change t ≤ R h p
        unfold R
        rw [show 1 - (1 - h / topEnergy) * B p = 1 - B p + h * (B p / topEnergy) by ring]
        exact ((div_le_iff₀ (div_pos hp.1.1 top_pos)).mp hh).trans
          (le_add_of_nonneg_left (sub_nonneg.mpr hp.1.2.le))
      simpa [atom, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hR).const_mul (left p)
    simpa using he'
  unfold extension
  simpa using (he.const_mul (3 * criticalPeriod)).const_add π

/-- The explicit Stieltjes shifts and positive weights, with a finite integral at one. -/
def shift (p : ℝ × ℝ) := topEnergy * (1 - B p) / B p
def weight (p : ℝ × ℝ) := topEnergy * L p / B p ^ 2

theorem shift_weight_pos : ∀ᵐ p ∂law, 0 < shift p ∧ 0 < weight p := by
  filter_upwards [support] with p hp
  exact ⟨div_pos (mul_pos top_pos (sub_pos.mpr hp.1.2)) hp.1.1,
    div_pos (mul_pos top_pos hp.2.1) (pow_pos hp.1.1 _)⟩

theorem stieltjes_atom (h : ℝ) :
    atom h =ᵐ[law] fun p => weight p / (h + shift p) := by
  filter_upwards [support] with p hp
  have hb := hp.1.1
  have hM := top_pos
  have he : h + shift p = topEnergy / B p * R h p := by
    unfold shift R
    field_simp
    ring
  rw [he]
  simp only [atom, left, weight, div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem stieltjes_int (hl : LeftValue) (hr : RightValue) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (fun p => weight p / (h + shift p)) law :=
  (atom_int hl hr hh).congr (stieltjes_atom h)

theorem stieltjes (h : ℝ) :
    extension h = π + 3 * criticalPeriod * ∫ p, weight p / (h + shift p) ∂law := by
  unfold extension
  rw [integral_congr_ae (stieltjes_atom h)]

private def slope (h : ℝ) (p : ℝ × ℝ) := (-1 / topEnergy) * (L p * ((R h p)⁻¹ ^ 2))

private theorem atom_derivative {h : ℝ} (hh : 0 < h) {p : ℝ × ℝ}
    (hp : 0 < B p ∧ B p < 1) :
    HasDerivAt (fun x => atom x p) (slope h p) h := by
  have hd : HasDerivAt (fun x => R x p) (B p / topEnergy) h := by
    rw [show B p / topEnergy = -(-(1 / topEnergy) * B p) by ring]
    exact ((((hasDerivAt_id' h).div_const topEnergy).const_sub 1).mul_const (B p)).const_sub 1
  have hR := R_pos hh.le hp
  have hb := hp.1
  have hM := top_pos
  convert! (hd.inv hR.ne').const_mul (left p) using 1
  unfold slope left
  field_simp

private theorem slope_bound {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) {p : ℝ × ℝ}
    (hp : (0 < B p ∧ B p < 1) ∧ (0 < L p ∧ L p ≤ 1)) :
    ‖slope x p‖ ≤ 1 / topEnergy * ((min 1 (y / topEnergy))⁻¹ ^ 2) := by
  have hM := top_pos
  have hmin : 0 < min 1 (y / topEnergy) := lt_min one_pos (div_pos hy hM)
  have hr : min 1 (y / topEnergy) ≤ x / topEnergy :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right hyx hM.le)
  have hd : min 1 (y / topEnergy) ≤ R x p := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (y / topEnergy))
      (sub_nonneg.mpr hp.1.2.le), mul_le_mul_of_nonneg_right hr hp.1.1.le]
  unfold slope
  rw [neg_div, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hM),
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.2.1.le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (sq_nonneg _) hp.2.2).trans
      (pow_le_pow_left₀ (inv_pos.mpr (hmin.trans_le hd)).le (inv_anti₀ hmin hd) _))
    (div_pos one_pos hM).le

theorem derivative (hl : LeftValue) (hr : RightValue) {h : ℝ} (hh : 0 < h) :
    HasDerivAt extension
      (-(3 * criticalPeriod / topEnergy * ∫ p, L p * ((R h p)⁻¹ ^ 2) ∂law)) h := by
  have hm : Measurable (slope h) := by unfold slope R B L blend; fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := law) (F := atom) (F' := slope)
    (bound := fun _ => 1 / topEnergy * ((min 1 ((h / 2) / topEnergy))⁻¹ ^ 2))
    (Ioi_mem_nhds (half_lt_self hh))
    (Eventually.of_forall fun x => (atom_meas x).aestronglyMeasurable)
    (atom_int hl hr hh.le) hm.aestronglyMeasurable
    (support.mono fun _ hp x hx => slope_bound (half_pos hh) (le_of_lt hx) hp)
    (integrable_const _)
    (support.mono fun _ hp x hx => atom_derivative ((half_pos hh).trans hx) hp.1)
  convert! (hd.2.const_mul (3 * criticalPeriod)).const_add π using 1
  unfold slope
  rw [integral_const_mul]
  ring

end FloatingHexagon.PhaseSum
