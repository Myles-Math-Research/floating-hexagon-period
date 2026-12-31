import GeometricRange
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The period quadrature is the first real return time

The orbit is an arbitrary global solution inside the positive triangle.
We obtain returns from the finite time integral on one branch.
No return, winding number or monotonicity of the projected trajectory
is assumed. Time and rotation both use the same change of variable.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology NNReal
namespace FloatingHexagon

/-- A global orbit in the original half-sum and half-difference coordinates. -/
structure OrbitChart (h : ℝ) (a b : ℝ → ℝ) : Prop where
  level : h ∈ Ioo 0 topEnergy
  rangeA : ∀ t, a t ∈ Ioo 0 π
  rangeB : ∀ t, b t ∈ Ioo (-(a t)) (a t)
  value : ∀ t, ham (a t) (b t) = h
  da : ∀ t, HasDerivAt a (-sin (a t) * sin (b t)) t
  db : ∀ t, HasDerivAt b (cos (2 * a t) - cos (a t) * cos (b t)) t

theorem orbit_chart_of_flow {h : ℝ} {x y : ℝ → ℝ}
    (hh : h ∈ Ioo 0 topEnergy)
    (hr : ∀ t, 0 < x t ∧ 0 < y t ∧ x t + y t < 2 * π)
    (hx : ∀ t, HasDerivAt x (vx (x t) (y t)) t)
    (hy : ∀ t, HasDerivAt y (vy (x t) (y t)) t)
    (he : ∀ t, energy (x t) (y t) = h) :
    OrbitChart h (fun t => (x t + y t) / 2) (fun t => (x t - y t) / 2) := by
  have hm (t : ℝ) := flow_chart ((x t + y t) / 2) ((x t - y t) / 2)
  have hplus (t : ℝ) : (x t + y t) / 2 + (x t - y t) / 2 = x t := by ring
  have hminus (t : ℝ) : (x t + y t) / 2 - (x t - y t) / 2 = y t := by ring
  refine ⟨hh, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨hx', hy', hu⟩ := hr t
    exact ⟨by linarith, by linarith⟩
  · intro t
    obtain ⟨hx', hy', _⟩ := hr t
    exact ⟨by linarith, by linarith⟩
  · intro t
    rw [← (hm t).2.2.1, hplus, hminus, he]
  · intro t
    rw [← (hm t).1, hplus, hminus]
    exact ((hx t).fun_add (hy t)).div_const 2
  · intro t
    rw [← (hm t).2.1, hplus, hminus]
    exact ((hx t).fun_sub (hy t)).div_const 2

namespace OrbitChart
variable {h : ℝ} {a b : ℝ → ℝ} (γ : OrbitChart h a b)
include γ

theorem contA : Continuous a :=
  continuous_iff_continuousAt.mpr (fun t => (γ.da t).continuousAt)

theorem contB : Continuous b :=
  continuous_iff_continuousAt.mpr (fun t => (γ.db t).continuousAt)

theorem speed (t : ℝ) : deriv a t ^ 2 = speedSq h (a t) := by
  rw [(γ.da t).deriv, ← γ.value t]
  exact (flow_chart (a t) (b t)).2.2.2

theorem regular {t : ℝ} (ht : b t ≠ 0) : deriv a t ≠ 0 ∧ a t ∈ arc h := by
  obtain ⟨ha, hb⟩ := γ.rangeA t
  obtain ⟨hc, hd⟩ := γ.rangeB t
  have hsin : sin (b t) ≠ 0 := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (hd.trans hb)).ne'
  have hn : deriv a t ≠ 0 := by
    rw [(γ.da t).deriv]
    exact mul_ne_zero (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ha hb).ne') hsin
  exact ⟨hn, ha, hb, by rw [← γ.speed t]; exact sq_pos_of_ne_zero hn⟩

theorem at_zero {t : ℝ} (ht : b t = 0) : roof (a t) = h := by
  have he := γ.value t
  simpa only [ham, ht, Real.cos_zero, roof] using he

theorem transverse {t : ℝ} (ht : b t = 0) : deriv b t ≠ 0 := by
  rw [(γ.db t).deriv, ht, Real.cos_zero, Real.cos_two_mul]
  obtain ⟨ha, hb⟩ := γ.rangeA t
  have hlt := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    ⟨ha.le, hb.le⟩ ha
  rw [Real.cos_zero] at hlt
  intro hzero
  have he : (cos (a t) - 1) * (2 * cos (a t) + 1) = 0 := by linarith
  have hc := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hlt.ne)
  have htop : a t = apex :=
    Real.strictAntiOn_cos.injOn ⟨ha.le, hb.le⟩ ⟨apex_pos.le, apex_lt.le⟩
      (by rw [apex_cos]; linarith)
  have hh := γ.at_zero ht
  rw [htop, roof_apex] at hh
  exact γ.level.2.ne' hh

/-- Rolle's theorem gives injectivity on a time interval without internal zeros. -/
theorem injective_branch {s t : ℝ} (hn : ∀ z ∈ Ioo s t, b z ≠ 0) :
    InjOn a (Icc s t) := by
  have aux (u v : ℝ) (hu : s ≤ u) (hv : v ≤ t) (huv : u < v) (he : a u = a v) :
      False := by
    obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero huv γ.contA.continuousOn he
    exact (γ.regular (hn z ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩)).1 hd
  intro u hu v hv he
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact (aux u v hu.1 hv.2 hlt he).elim
  · exact heq
  · exact (aux v u hv.1 hu.2 hgt he.symm).elim

/-- A single change of variables handles time and weighted angle.
No endpoint derivative or inverse speed at a zero is required. -/
theorem branch_integral {s t : ℝ} (hst : s < t) (hn : ∀ z ∈ Ioo s t, b z ≠ 0)
    (g : ℝ → ℝ) :
    (∫ u in a '' Ioo s t, g u * (√(speedSq h u))⁻¹) =
      ∫ z in s..t, g (a z) := by
  have hd (z : ℝ) (_ : z ∈ Ioo s t) : HasDerivWithinAt a (deriv a z) (Ioo s t) z :=
    (γ.da z).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hinj := (γ.injective_branch hn).mono Ioo_subset_Icc_self
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro z hz
  have hne := abs_ne_zero.mpr (γ.regular (hn z hz)).1
  simp only [smul_eq_mul, ← γ.speed z, Real.sqrt_sq_eq_abs]
  field_simp

theorem partial_time {s t : ℝ} (hst : s < t) (hn : ∀ z ∈ Ioo s t, b z ≠ 0) :
    (∫ u in a '' Ioo s t, (√(speedSq h u))⁻¹) = t - s := by
  simpa only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] using
    γ.branch_integral hst hn (fun _ => (1 : ℝ))

theorem period_eq : period h = 2 * ∫ u in arc h, (√(speedSq h u))⁻¹ := by
  rw [period, if_neg γ.level.2.ne]

/-- Finiteness of the time integral forces a zero in bounded forward time. -/
theorem future_zero (hpos : 0 < period h) (s : ℝ) : ∃ t > s, b t = 0 := by
  by_contra he
  have hn (z : ℝ) (hz : z ∈ Ioo s (s + period h)) : b z ≠ 0 :=
    fun hzero => he ⟨z, hz.1, hzero⟩
  have ht := γ.partial_time (lt_add_of_pos_right s hpos) hn
  have hsub : a '' Ioo s (s + period h) ⊆ arc h := by
    rintro _ ⟨z, hz, rfl⟩
    exact (γ.regular (hn z hz)).2
  have hi : IntegrableOn (fun u => (√(speedSq h u))⁻¹) (arc h) volume := by
    apply Integrable.of_integral_ne_zero
    intro heq
    rw [γ.period_eq, heq, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hbound := setIntegral_mono_set hi
    (Filter.Eventually.of_forall (fun z => inv_nonneg.mpr (Real.sqrt_nonneg _)))
    hsub.eventuallyLE
  linarith [γ.period_eq]

/-- Zeros are isolated, so the next zero is well defined. -/
theorem next_zero (hpos : 0 < period h) {s : ℝ} (hs : b s = 0) :
    ∃ t, s < t ∧ b t = 0 ∧ ∀ z ∈ Ioo s t, b z ≠ 0 := by
  have he : ∀ᶠ z in 𝓝[≠] s, b z ≠ 0 :=
    (γ.db s).differentiableAt.hasDerivAt.eventually_ne (γ.transverse hs)
  have he' : {z | b z ≠ 0} ∈ 𝓝[>] s :=
    he.filter_mono (nhdsWithin_mono _ (show Ioi s ⊆ {s}ᶜ from fun _ hx => ne_of_gt hx))
  obtain ⟨k, hk, hfree⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he'
  obtain ⟨u, hu, hzu⟩ := γ.future_zero hpos k
  have H : IsCompact (Icc k u ∩ {t : ℝ | b t = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq γ.contB continuous_const)
  obtain ⟨t, ht, hm⟩ := (show IsCompact (Icc k u ∩ {t : ℝ | b t = 0}) from H).exists_isMinOn
    ⟨u, ⟨hu.le, le_rfl⟩, hzu⟩ continuous_id.continuousOn
  refine ⟨t, lt_of_lt_of_le hk ht.1.1, ht.2, ?_⟩
  intro z hz hzero
  rcases lt_or_ge z k with hlt | hge
  · exact hfree ⟨hz.1, hlt⟩ hzero
  · exact hz.2.not_ge (hm (show z ∈ Icc k u ∩ {t : ℝ | b t = 0} from
      ⟨⟨hge, hz.2.le.trans ht.1.2⟩, hzero⟩))

theorem root_choice {l r : ℝ}
    (hl : l ∈ Icc 0 apex) (hr : r ∈ Icc apex π)
    (hel : roof l = h) (her : roof r = h) {t : ℝ} (ht : b t = 0) :
    a t = l ∨ a t = r := by
  obtain ⟨hpos, hpi⟩ := γ.rangeA t
  rcases le_total (a t) apex with hh | hh
  · exact Or.inl (roof_rising.injOn ⟨hpos.le, hh⟩ hl ((γ.at_zero ht).trans hel.symm))
  · exact Or.inr (roof_falling.injOn ⟨hh, hpi.le⟩ hr ((γ.at_zero ht).trans her.symm))

theorem traverse {l r : ℝ}
    (hl : l ∈ Icc 0 apex) (hr : r ∈ Icc apex π)
    (hel : roof l = h) (her : roof r = h) (harc : arc h = Ioo l r)
    {s t : ℝ} (hst : s < t) (hs : b s = 0) (ht : b t = 0)
    (hn : ∀ z ∈ Ioo s t, b z ≠ 0) :
    a s + a t = l + r ∧ a s ≠ a t ∧ a '' Ioo s t = arc h := by
  have hne : a s ≠ a t :=
    fun he => hst.ne (γ.injective_branch hn ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ he)
  have hsub : a '' Ioo s t ⊆ arc h := by
    rintro _ ⟨z, hz, rfl⟩
    exact (γ.regular (hn z hz)).2
  have either : (a s = l ∧ a t = r) ∨ (a s = r ∧ a t = l) := by
    rcases γ.root_choice hl hr hel her hs with hsl | hsr <;>
      rcases γ.root_choice hl hr hel her ht with htl | htr
    · exact (hne (hsl.trans htl.symm)).elim
    · exact Or.inl ⟨hsl, htr⟩
    · exact Or.inr ⟨hsr, htl⟩
    · exact (hne (hsr.trans htr.symm)).elim
  refine ⟨?_, hne, Subset.antisymm hsub ?_⟩
  · rcases either with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  · rw [harc]
    rcases either with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂]
      exact intermediate_value_Ioo hst.le γ.contA.continuousOn
    · rw [← h₁, ← h₂]
      exact intermediate_value_Ioo' hst.le γ.contA.continuousOn

/-- Consecutive crossings are separated by exactly one half-period and
carry exactly half the edge turn, including its sign. -/
theorem cost_of_traverse {s t : ℝ} (hst : s < t) (hn : ∀ z ∈ Ioo s t, b z ≠ 0)
    (hsweep : a '' Ioo s t = arc h) :
    period h = 2 * (t - s) ∧ edgeTurn h = 2 * ∫ z in s..t, -cos (2 * a z) := by
  have ht := γ.partial_time hst hn
  have hq := γ.branch_integral hst hn (fun u => -cos (2 * u))
  rw [hsweep] at ht hq
  constructor
  · rw [γ.period_eq, ht]
  · unfold edgeTurn
    rw [hq]

/-- A complete traversal and its first-return property, with a suitable
choice of origin at a crossing. -/
theorem first_return (hpos : 0 < period h) :
    ∃ s : ℝ, a (s + period h) = a s ∧ b (s + period h) = b s ∧
      (∀ p : ℝ, 0 < p → a (s + p) = a s → b (s + p) = b s → period h ≤ p) ∧
      edgeTurn h = ∫ z in s..s + period h, -cos (2 * a z) := by
  obtain ⟨l, r, h₁, h₂, h₃, h₄, hel, her, harc⟩ := turning_points γ.level
  obtain ⟨s, _, hs⟩ := γ.future_zero hpos 0
  obtain ⟨t, hst, ht, ha⟩ := γ.next_zero hpos hs
  obtain ⟨u, htu, hu, hb⟩ := γ.next_zero hpos ht
  obtain ⟨sum₁, hne, img₁⟩ := γ.traverse ⟨h₁.le, h₂.le⟩ ⟨h₃.le, h₄.le⟩
    hel her harc hst hs ht ha
  obtain ⟨sum₂, _, img₂⟩ := γ.traverse ⟨h₁.le, h₂.le⟩ ⟨h₃.le, h₄.le⟩
    hel her harc htu ht hu hb
  obtain ⟨ht₁, hq₁⟩ := γ.cost_of_traverse hst ha img₁
  obtain ⟨ht₂, hq₂⟩ := γ.cost_of_traverse htu hb img₂
  have hend : s + period h = u := by linarith
  refine ⟨s, ?_⟩
  rw [hend]
  refine ⟨by linarith, hu.trans hs.symm, ?_, ?_⟩
  · intro p hp hp₁ hp₂
    by_contra he
    have hbefore : s + p < u := by linarith
    have hzero : b (s + p) = 0 := hp₂.trans hs
    rcases lt_trichotomy (s + p) t with hlt | heq | hgt
    · exact ha _ ⟨by linarith, hlt⟩ hzero
    · rw [heq] at hp₁
      exact hne hp₁.symm
    · exact hb _ ⟨hgt, hbefore⟩ hzero
  · have hc : Continuous (fun z => -cos (2 * a z)) :=
      (Real.continuous_cos.comp (continuous_const.mul γ.contA)).neg
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s t)
      (hc.intervalIntegrable t u)]
    linarith

end OrbitChart

theorem flow_lipschitz :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun z : ℝ × ℝ => (vx z.1 z.2, vy z.1 z.2)) := by
  have hfst : LipschitzWith 1 (fun z : ℝ × ℝ => z.1) := LipschitzWith.prod_fst
  have hsnd : LipschitzWith 1 (fun z : ℝ × ℝ => z.2) := LipschitzWith.prod_snd
  have hc := Real.lipschitzWith_cos.comp (hfst.add hsnd)
  exact ⟨_, (hc.sub (Real.lipschitzWith_cos.comp hsnd)).prodMk
    ((Real.lipschitzWith_cos.comp hfst).sub hc)⟩

/-- For the autonomous AKZ system, one labelled return gives a period. -/
theorem flow_periodic_of_return {x y : ℝ → ℝ} {s R : ℝ}
    (hx : ∀ t, HasDerivAt x (vx (x t) (y t)) t)
    (hy : ∀ t, HasDerivAt y (vy (x t) (y t)) t)
    (hsx : x (s + R) = x s) (hsy : y (s + R) = y s) :
    Function.Periodic (fun t => (x t, y t)) R := by
  obtain ⟨K, hK⟩ := flow_lipschitz
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ z => (vx z.1 z.2, vy z.1 z.2)
  have hd (t : ℝ) : HasDerivAt (fun u => (x (u + R), y (u + R)))
      (v t (x (t + R), y (t + R))) t := by
    simpa only [Function.comp_def, one_smul] using
      ((hx (t + R)).prodMk (hy (t + R))).scomp t ((hasDerivAt_id' t).add_const R)
  have he : (fun u => (x (u + R), y (u + R))) = (fun u => (x u, y u)) :=
    ODE_solution_unique_univ (s := fun _ => univ) (t₀ := s) (v := v) (K := K)
      (fun _ => hK.lipschitzOnWith)
      (fun t => ⟨hd t, mem_univ _⟩)
      (fun t => ⟨(hx t).prodMk (hy t), mem_univ _⟩)
      (Prod.ext hsx hsy)
  exact fun t => congrFun he t

/-- Full positive-energy-cell quadrature. The period positivity premise follows
from the kernel theorem without any appeal to ODE recurrence. -/
theorem orbit_quadrature {h : ℝ} {x y : ℝ → ℝ}
    (hh : h ∈ Ioo 0 topEnergy) (hpos : 0 < period h)
    (hr : ∀ t, 0 < x t ∧ 0 < y t ∧ x t + y t < 2 * π)
    (hx : ∀ t, HasDerivAt x (vx (x t) (y t)) t)
    (hy : ∀ t, HasDerivAt y (vy (x t) (y t)) t)
    (he : ∀ t, energy (x t) (y t) = h) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t => (x t, y t)) p} (period h) ∧
      edgeTurn h = ∫ t in 0..period h, -cos (x t + y t) := by
  have γ := orbit_chart_of_flow hh hr hx hy he
  obtain ⟨s, hs₁, hs₂, hmin, hedge⟩ := γ.first_return hpos
  have hper := flow_periodic_of_return (s := s) (R := period h) hx hy
    (by linarith) (by linarith)
  refine ⟨⟨⟨hpos, hper⟩, ?_⟩, ?_⟩
  · intro p hp
    have hxx : x (s + p) = x s := congrArg Prod.fst (hp.2 s)
    have hyy : y (s + p) = y s := congrArg Prod.snd (hp.2 s)
    exact hmin p hp.1 (by rw [hxx, hyy]) (by rw [hxx, hyy])
  · have hw : Function.Periodic (fun t => -cos (x t + y t)) (period h) :=
      hper.comp (fun z => -cos (z.1 + z.2))
    have hshift := hw.intervalIntegral_add_eq s 0
    rw [zero_add] at hshift
    rw [← hshift, hedge]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [show 2 * ((x t + y t) / 2) = x t + y t by ring]

theorem geometric_quadrature (shape : PeriodShape period topEnergy criticalPeriod) :
    GeometricQuadrature := by
  intro x y h hh hr hx hy he
  have hh' : h ∈ Ioo 0 topEnergy := ⟨by linarith [hh.1, Real.sqrt_nonneg 2], hh.2⟩
  have hp : 0 < period h := by
    have hb := (shape.bounds h hh').1
    unfold criticalPeriod at hb
    linarith [Real.pi_pos]
  refine orbit_quadrature hh' hp ?_ hx hy he
  intro t
  obtain ⟨h₁, h₂, h₃⟩ := hr t
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Final circle conclusion from the analytic inputs and the geometric data. -/
theorem circle_of_period_and_phase {P : ℝ} {X Y τ θ : ℝ → ℝ}
    (c : ChordData P X Y τ θ)
    (shape : PeriodShape period topEnergy criticalPeriod)
    (hc : ContinuousOn period (Ioc 0 topEnergy)) (hphase : TurnClaim) :
    ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
      Y t = b - 2 * cos (t / 2 + δ) :=
  c.circle_of_closure (closure_of_phase shape hc hphase) (geometric_quadrature shape)

end FloatingHexagon
