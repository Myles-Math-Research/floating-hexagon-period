import Challenge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The half-sum coordinate and the two branches of a regular level. -/

noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon

def ham (a b : ℝ) : ℝ := 2 * sin a * (cos b - cos a)
def wave (a b : ℝ) : ℝ := 2 * cos a * cos b + (2 * cos a ^ 2 - 1)
def roof (a : ℝ) : ℝ := 2 * sin a * (1 - cos a)
def floorMag (a : ℝ) : ℝ := 2 * sin a * (1 + cos a)
def apex : ℝ := 2 * π / 3

theorem top_pos : 0 < topEnergy := by unfold topEnergy; positivity

theorem roof_apex : roof apex = topEnergy := by
  unfold roof apex topEnergy
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, cos_pi_sub, sin_pi_div_three,
    cos_pi_div_three]
  ring

theorem apex_pos : 0 < apex := by unfold apex; positivity
theorem apex_lt : apex < π := by unfold apex; linarith [pi_pos]

theorem roof_deriv (a : ℝ) :
    HasDerivAt roof (2 * (1 - cos a) * (1 + 2 * cos a)) a := by
  unfold roof
  convert! ((Real.hasDerivAt_sin a).const_mul 2).mul
    ((Real.hasDerivAt_cos a).const_sub 1) using 1
  linear_combination -2 * Real.sin_sq_add_cos_sq a

theorem roof_cont : Continuous roof := continuous_iff_continuousAt.mpr
  (fun a => (roof_deriv a).continuousAt)

theorem apex_cos : cos apex = -1/2 := by
  unfold apex
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

theorem roof_rising : StrictMonoOn roof (Icc 0 apex) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) roof_cont.continuousOn
  intro a ha
  rw [interior_Icc] at ha
  rw [(roof_deriv a).deriv]
  have hca := Real.strictAntiOn_cos
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show a ∈ Icc 0 π from ⟨ha.1.le, (ha.2.trans apex_lt).le⟩) ha.1
  have hcb := Real.strictAntiOn_cos
    (show a ∈ Icc 0 π from ⟨ha.1.le, (ha.2.trans apex_lt).le⟩)
    (show apex ∈ Icc 0 π from ⟨apex_pos.le, apex_lt.le⟩) ha.2
  rw [cos_zero] at hca
  rw [apex_cos] at hcb
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

theorem roof_falling : StrictAntiOn roof (Icc apex π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) roof_cont.continuousOn
  intro a ha
  rw [interior_Icc] at ha
  rw [(roof_deriv a).deriv]
  have hca := Real.strictAntiOn_cos
    (show apex ∈ Icc 0 π from ⟨apex_pos.le, apex_lt.le⟩)
    (show a ∈ Icc 0 π from ⟨(apex_pos.trans ha.1).le, ha.2.le⟩) ha.1
  rw [apex_cos] at hca
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith)) (by linarith)

theorem roof_le_top {a : ℝ} (ha : a ∈ Icc 0 π) : roof a ≤ topEnergy := by
  rw [← roof_apex]
  rcases le_total a apex with h | h
  · exact roof_rising.monotoneOn ⟨ha.1, h⟩ ⟨apex_pos.le, le_rfl⟩ h
  · exact roof_falling.antitoneOn ⟨le_rfl, apex_lt.le⟩ ⟨h, ha.2⟩ h

theorem floor_nonneg {a : ℝ} (ha : a ∈ Icc 0 π) : 0 ≤ floorMag a := by
  exact mul_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_mem_Icc ha))
    (by linarith [neg_one_le_cos a])

theorem speed_factor (h a : ℝ) :
    speedSq h a = (roof a - h) * (floorMag a + h) / 4 := by
  unfold speedSq roof floorMag
  rw [sin_two_mul]
  ring

theorem speed_pos_iff {h a : ℝ} (hh : 0 < h) (ha : a ∈ Icc 0 π) :
    0 < speedSq h a ↔ h < roof a := by
  rw [speed_factor, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4),
    mul_pos_iff_of_pos_right (add_pos_of_nonneg_of_pos (floor_nonneg ha) hh), sub_pos]

theorem turning_points {h : ℝ} (hh : h ∈ Ioo 0 topEnergy) :
    ∃ l r : ℝ, 0 < l ∧ l < apex ∧ apex < r ∧ r < π ∧ roof l = h ∧ roof r = h ∧
      arc h = Ioo l r := by
  have hz : roof 0 = 0 := by simp [roof]
  have hp : roof π = 0 := by simp [roof]
  obtain ⟨l, hl, el⟩ := intermediate_value_Icc apex_pos.le roof_cont.continuousOn
    (show h ∈ Icc (roof 0) (roof apex) by rw [hz, roof_apex]; exact ⟨hh.1.le, hh.2.le⟩)
  obtain ⟨r, hr, er⟩ := intermediate_value_Icc' apex_lt.le roof_cont.continuousOn
    (show h ∈ Icc (roof π) (roof apex) by rw [hp, roof_apex]; exact ⟨hh.1.le, hh.2.le⟩)
  have h0 : 0 < l := hl.1.lt_of_ne (by intro e; rw [← e, hz] at el; exact hh.1.ne el)
  have h1 : l < apex := hl.2.lt_of_ne (by intro e; rw [e, roof_apex] at el; exact hh.2.ne' el)
  have h2 : apex < r := hr.1.lt_of_ne (by intro e; rw [← e, roof_apex] at er; exact hh.2.ne' er)
  have h3 : r < π := hr.2.lt_of_ne (by intro e; rw [e, hp] at er; exact hh.1.ne er)
  refine ⟨l, r, h0, h1, h2, h3, el, er, ?_⟩
  ext a
  constructor
  · rintro ⟨ha, hb, hq⟩
    have hn := (speed_pos_iff hh.1 ⟨ha.le,hb.le⟩).mp hq
    constructor
    · by_contra! ha'
      have := roof_rising.monotoneOn ⟨ha.le,ha'.trans h1.le⟩ hl ha'
      exact hn.not_ge (el ▸ this)
    · by_contra! ha'
      have := roof_falling.antitoneOn hr ⟨h2.le.trans ha',hb.le⟩ ha'
      exact hn.not_ge (er ▸ this)
  · rintro ⟨hla,har⟩
    have ha := h0.trans hla
    have hb := har.trans h3
    refine ⟨ha,hb,(speed_pos_iff hh.1 ⟨ha.le,hb.le⟩).mpr ?_⟩
    rcases le_total a apex with he | he
    · rw [← el]
      exact roof_rising hl ⟨ha.le,he⟩ hla
    · rw [← er]
      exact roof_falling ⟨he,hb.le⟩ hr har

/-- The first two identities are the two time derivatives in the new chart. -/
theorem flow_chart (a b : ℝ) :
    (vx (a+b) (a-b) + vy (a+b) (a-b)) / 2 = -sin a * sin b ∧
    (vx (a+b) (a-b) - vy (a+b) (a-b)) / 2 = cos (2*a) - cos a * cos b ∧
    energy (a+b) (a-b) = ham a b ∧
    (-sin a * sin b) ^ 2 = speedSq (ham a b) a := by
  unfold vx vy energy ham speedSq
  rw [show a+b+(a-b) = 2*a by ring, Real.cos_add, Real.cos_sub, Real.sin_add,
    Real.sin_sub, Real.sin_two_mul]
  refine ⟨by ring, by ring, by ring, ?_⟩
  linear_combination sin a ^ 2 * Real.sin_sq_add_cos_sq b

theorem level_pair {h a : ℝ} (hh : 0 < h) (ha : a ∈ arc h) :
    ∃ b ∈ Ioo 0 a, ∀ v ∈ Ioo (-a) a, ham a v = h ↔ v = b ∨ v = -b := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2.1
  have hf := (speed_pos_iff hh ⟨ha.1.le,ha.2.1.le⟩).mp ha.2.2
  unfold roof at hf
  let t := cos a + h / (2 * sin a)
  have hct : cos a < t := lt_add_of_pos_right _ (by positivity)
  have htm : -1 < t := (Real.neg_one_le_cos a).trans_lt hct
  have htp : t < 1 := by
    unfold t
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    linarith
  let b := Real.arccos t
  have hb := Real.arccos_nonneg t
  have hbp := Real.arccos_le_pi t
  have hcos : cos b = t := Real.cos_arccos htm.le htp.le
  have hb0 : 0 < b := lt_of_le_of_ne hb (by
    intro e; rw [← e, Real.cos_zero] at hcos; exact htp.ne' hcos)
  have hba : b < a := by
    by_contra! hn
    have := Real.strictAntiOn_cos.antitoneOn ⟨ha.1.le,ha.2.1.le⟩ ⟨hb,hbp⟩ hn
    exact hct.not_ge (hcos ▸ this)
  refine ⟨b, ⟨hb0,hba⟩, ?_⟩
  intro v hv
  have iff1 : ham a v = h ↔ cos v = cos b := by
    rw [hcos]
    unfold ham t
    rw [mul_comm, ← eq_div_iff (by positivity : 2 * sin a ≠ 0), sub_eq_iff_eq_add', add_comm]
  rw [iff1]
  constructor
  · intro e
    rcases le_total 0 v with hv0 | hv0
    · exact Or.inl (Real.strictAntiOn_cos.injOn ⟨hv0, (hv.2.trans ha.2.1).le⟩ ⟨hb,hbp⟩ e)
    · right
      have hneg : -v = b := Real.strictAntiOn_cos.injOn
        ⟨neg_nonneg.mpr hv0, by linarith [hv.1,ha.2.1]⟩ ⟨hb,hbp⟩ (by rwa [Real.cos_neg])
      simpa using congrArg Neg.neg hneg
  · rintro (rfl | rfl) <;> simp

end FloatingHexagon
