import Rectangle
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Slicing in the difference coordinate. For fixed a the Jacobian is twice
the speed in the sum coordinate. -/

noncomputable section
open MeasureTheory Set Real Filter
namespace FloatingHexagon

def enI := Ioo (0:ℝ) topEnergy
def enVol : Measure ℝ := volume.restrict enI
instance : IsFiniteMeasure enVol :=
  inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) topEnergy)))

def density (h a : ℝ) : ℝ := (√(speedSq h a))⁻¹
def orbitInt (g : ℝ → ℝ) (h : ℝ) : ℝ := 2 * ∫ a, g a * density h a ∂angleVol

theorem density_nn (h a : ℝ) : 0 ≤ density h a :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem orbit_eq (g : ℝ → ℝ) (h : ℝ) :
    orbitInt g h = 2 * ∫ a in arc h, g a * (√(speedSq h a))⁻¹ := by
  unfold orbitInt angleVol
  congr 1
  have he : arc h = Ioo (0:ℝ) π ∩ {a | 0 < speedSq h a} := by
    ext a; simp [arc, and_assoc]
  rw [he, ← setIntegral_indicator (measurableSet_lt measurable_const
    (show Measurable (speedSq h) by unfold speedSq; fun_prop))]
  refine setIntegral_congr_fun measurableSet_Ioo fun a _ => ?_
  by_cases hq : 0 < speedSq h a
  · rw [Set.indicator_of_mem (show a ∈ {x | 0 < speedSq h x} from hq)]
    rfl
  · rw [Set.indicator_of_notMem (show a ∉ {x | 0 < speedSq h x} from hq)]
    simp [density, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hq)]

theorem period_orbit {h : ℝ} (hh : h ∈ enI) : period h = orbitInt (fun _ => 1) h := by
  rw [period, if_neg hh.2.ne, orbit_eq]
  simp

theorem turn_orbit (h : ℝ) : edgeTurn h = orbitInt (fun a => -cos (2*a)) h :=
  (orbit_eq _ h).symm

theorem ham_anti {a : ℝ} (ha : a ∈ Ioo 0 π) : StrictAntiOn (ham a) (Icc 0 a) := by
  intro x hx y hy hlt
  have h1 := Real.strictAntiOn_cos ⟨hx.1,hx.2.trans ha.2.le⟩
    ⟨hy.1,hy.2.trans ha.2.le⟩ hlt
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right h1 _)
    (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi ha.1 ha.2))

theorem ham_image {a : ℝ} (ha : a ∈ Ioo 0 π) :
    ham a '' Ioo 0 a = Ioo 0 (roof a) := by
  have hc : Continuous (ham a) := by unfold ham; fun_prop
  have h0 : ham a 0 = roof a := by simp [ham, roof]
  have he : ham a a = 0 := by simp [ham]
  have dec := ham_anti ha
  ext h
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h1 := dec (Ioo_subset_Icc_self hx) ⟨ha.1.le, le_rfl⟩ hx.2
    have h2 := dec ⟨le_rfl, ha.1.le⟩ (Ioo_subset_Icc_self hx) hx.1
    rw [he] at h1
    rw [h0] at h2
    exact ⟨h1,h2⟩
  · intro hh
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' ha.1.le hc.continuousOn
      (show h ∈ Icc (ham a a) (ham a 0) by rw [he,h0]; exact Ioo_subset_Icc_self hh)
    refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,ex⟩
    · intro e; rw [← e,h0] at ex; exact hh.2.ne' ex
    · intro e; rw [e,he] at ex; exact hh.1.ne ex

theorem jacobian_factor {a b : ℝ} (ha : a ∈ Ioo 0 π) (hb' : b ∈ Ioo 0 a) :
    |hb a b| * density (ham a b) a = 2 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have ht := Real.sin_pos_of_pos_of_lt_pi hb'.1 (hb'.2.trans ha.2)
  unfold density hb
  rw [← (flow_chart a b).2.2.2, sqrt_sq_eq_abs,
      abs_of_neg (by nlinarith [mul_pos hs ht] : -2 * sin a * sin b < 0),
      abs_of_neg (by nlinarith [mul_pos hs ht] : -sin a * sin b < 0)]
  field_simp

theorem density_outside {a h : ℝ} (ha : a ∈ Ioo 0 π) (hh : 0 < h) (hn : roof a ≤ h) :
    density h a = 0 := by
  have hq := not_lt.mp (mt (speed_pos_iff hh (Ioo_subset_Icc_self ha)).mp hn.not_gt)
  simp [density, Real.sqrt_eq_zero_of_nonpos hq]

theorem slice_int {a : ℝ} (ha : a ∈ Ioo 0 π) :
    Integrable (fun h => density h a) enVol := by
  have hd : ∀ b ∈ Ioo 0 a, HasDerivWithinAt (ham a) (hb a b) (Ioo 0 a) b :=
    fun b _ => (ham_db a b).hasDerivWithinAt
  have hi := (ham_anti ha).injOn.mono Ioo_subset_Icc_self
  have hi' : IntegrableOn (fun h => density h a) (Ioo 0 (roof a)) := by
    rw [← ham_image ha, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi]
    refine (integrableOn_const (C := (2:ℝ)) (measure_Ioo_lt_top.ne)).congr_fun
      (fun b hbb => ?_) measurableSet_Ioo
    exact (jacobian_factor ha hbb).symm
  have he : enI ∩ Ioo 0 (roof a) = Ioo 0 (roof a) :=
    inter_eq_right.mpr (Ioo_subset_Ioo_right (roof_le_top (Ioo_subset_Icc_self ha)))
  rw [← he, inter_comm, ← integrableOn_indicator_iff measurableSet_Ioo] at hi'
  apply hi'.congr
  filter_upwards [ae_restrict_mem (show MeasurableSet enI from measurableSet_Ioo)] with h hh
  by_cases hl : h ∈ Ioo 0 (roof a)
  · exact Set.indicator_of_mem hl _
  · rw [Set.indicator_of_notMem hl]
    exact (density_outside ha hh.1 (not_lt.mp fun e => hl ⟨hh.1,e⟩)).symm

theorem slice_test {a : ℝ} (ha : a ∈ Ioo 0 π) (f : ℝ → ℝ) :
    (∫ h, f h * density h a ∂enVol) = 2 * ∫ b in (0:ℝ)..a, f (ham a b) := by
  have hd : ∀ b ∈ Ioo 0 a, HasDerivWithinAt (ham a) (hb a b) (Ioo 0 a) b :=
    fun b _ => (ham_db a b).hasDerivWithinAt
  have hi := (ham_anti ha).injOn.mono Ioo_subset_Icc_self
  have he : enI ∩ Ioo 0 (roof a) = Ioo 0 (roof a) :=
    inter_eq_right.mpr (Ioo_subset_Ioo_right (roof_le_top (Ioo_subset_Icc_self ha)))
  calc
    _ = ∫ h in enI, (Ioo 0 (roof a)).indicator (fun t => f t * density t a) h := by
      refine setIntegral_congr_fun measurableSet_Ioo fun h hh => ?_
      by_cases hl : h ∈ Ioo 0 (roof a)
      · exact (Set.indicator_of_mem hl (fun t => f t * density t a)).symm
      · rw [Set.indicator_of_notMem hl, density_outside ha hh.1
          (not_lt.mp fun e => hl ⟨hh.1,e⟩), mul_zero]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioo, he, ← ham_image ha,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi,
        intervalIntegral.integral_of_le ha.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun b hbb => ?_
      simp only [smul_eq_mul]
      rw [mul_left_comm, jacobian_factor ha hbb, mul_comm]

theorem slice_value {a : ℝ} (ha : a ∈ Ioo 0 π) (n : ℕ) :
    (∫ h, h ^ n * density h a ∂enVol) = 2 * ∫ b in (0:ℝ)..a, ham a b ^ n :=
  slice_test ha (fun h => h ^ n)

theorem joint_int : Integrable (fun p : ℝ × ℝ => density p.2 p.1) (angleVol.prod enVol) := by
  have hm : Measurable (fun p : ℝ × ℝ => density p.2 p.1) := by
    unfold density speedSq; fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have hs : ∀ᵐ a ∂angleVol, a ∈ Ioo (0:ℝ) π := ae_restrict_mem measurableSet_Ioo
  refine ⟨hs.mono fun _ h => slice_int h, ?_⟩
  have hc : Continuous (fun a : ℝ => 2 * a) := by fun_prop
  have hci : Integrable (fun a : ℝ => 2 * a) angleVol :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  apply hci.congr
  filter_upwards [hs] with a he
  have h := slice_value he 0
  simp only [pow_zero, one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (density_nn _ _)] using h.symm

theorem joint_weight {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun p : ℝ × ℝ => w p * density p.2 p.1) (angleVol.prod enVol) := by
  let s := Icc (0:ℝ) π ×ˢ Icc (0:ℝ) topEnergy
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hw.continuousOn
  refine (joint_int.const_mul C).mono' ?_ ?_
  · have h : Measurable (fun p : ℝ × ℝ => w p * density p.2 p.1) := by
      have := hw.measurable
      unfold density speedSq
      fun_prop
    exact h.aestronglyMeasurable
  · unfold angleVol enVol enI
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [norm_mul, Real.norm_of_nonneg (density_nn _ _)]
    exact mul_le_mul_of_nonneg_right
      (hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩) (density_nn _ _)

theorem orbit_int {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (orbitInt g) enVol :=
  (joint_weight (w := fun p => g p.1) (hg.comp continuous_fst)).integral_prod_right.const_mul 2

def lower (n : ℕ) (g : ℝ → ℝ) (a : ℝ) : ℝ :=
  g a * ∫ b in (0:ℝ)..a, ham a b ^ (2*n)

theorem lower_fubini {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    Integrable (lower n g) angleVol ∧
    (∫ h, h^(2*n) * orbitInt g h ∂enVol) = 4 * ∫ a, lower n g a ∂angleVol := by
  let f : ℝ × ℝ → ℝ := fun p => (p.2^(2*n) * g p.1) * density p.2 p.1
  have hi : Integrable f (angleVol.prod enVol) :=
    joint_weight (w := fun p => p.2^(2*n) * g p.1) (by fun_prop)
  have he : (fun a => ∫ h, f (a,h) ∂enVol) =ᵐ[angleVol] fun a => 2 * lower n g a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (Ioo (0:ℝ) π) from measurableSet_Ioo)] with a ha'
    have eq (h : ℝ) : f (a,h) = g a * (h^(2*n) * density h a) := by unfold f; ring
    simp_rw [eq]
    rw [integral_const_mul, slice_value ha']
    unfold lower
    ring
  constructor
  · apply ((hi.integral_prod_left.congr he).const_mul (1/2:ℝ)).congr
    filter_upwards with a
    ring
  · calc
      _ = 2 * ∫ h, ∫ a, f (a,h) ∂angleVol ∂enVol := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun h => ?_)
        simp only [orbitInt]
        rw [mul_left_comm, ← integral_const_mul]
        simp only [f, mul_assoc]
      _ = _ := by
        rw [← integral_prod_symm _ hi, integral_prod _ hi, integral_congr_ae he,
          integral_const_mul]
        ring

theorem reflect_strip (f : ℝ → ℝ) :
    (∫ a, f (π-a) ∂angleVol) = ∫ a, f a ∂angleVol := by
  rw [strip_eq, strip_eq, intervalIntegral.integral_comp_sub_left]
  simp

theorem full_slice {g : ℝ → ℝ} (hg : Continuous g) (hs : ∀ a, g (π-a) = g a) (n : ℕ) :
    (∫ h, h ^ (2*n) * orbitInt g h ∂enVol) =
    2 * ∫ p : ℝ × ℝ, ham p.1 p.2 ^ (2*n) * g p.1 ∂boxVol := by
  have hb := box_int (f := fun p => ham p.1 p.2 ^ (2*n) * g p.1) (by unfold ham; fun_prop)
  obtain ⟨hl,hf⟩ := lower_fubini hg n
  have hl' : Integrable (fun a => lower n g (π-a)) angleVol := by
    rw [show angleVol = volume.restrict (Ioo (0:ℝ) π) from rfl] at hl ⊢
    change IntegrableOn (lower n g) _ at hl
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le] at hl
    have h := hl.comp_sub_left π
    rw [sub_zero, sub_self] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).mp h.symm
  unfold boxVol at hb ⊢
  rw [hf, integral_prod _ hb]
  have hparts (a : ℝ) :
      (∫ b, ham a b ^ (2*n) * g a ∂angleVol) = lower n g a + lower n g (π-a) := by
    rw [strip_eq, intervalIntegral.integral_mul_const]
    have hc : Continuous (fun b => ham a b ^ (2*n)) := by unfold ham; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a π)]
    unfold lower
    rw [hs]
    have he (b : ℝ) : ham (π-a) b ^ (2*n) = ham a (π-b) ^ (2*n) := by
      have : ham (π-a) b = -ham a (π-b) := by
        unfold ham; rw [sin_pi_sub, cos_pi_sub, cos_pi_sub]; ring
      rw [this, Even.neg_pow (even_two_mul n)]
    simp_rw [he]
    rw [intervalIntegral.integral_comp_sub_left (fun b => ham a b ^ (2*n)) π,
        sub_sub_cancel, sub_zero]
    ring
  simp_rw [hparts]
  rw [integral_add hl hl', reflect_strip]
  ring

end FloatingHexagon
