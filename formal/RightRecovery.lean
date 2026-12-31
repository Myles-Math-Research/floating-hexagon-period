import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Recover the value of a parameter integral at one positive height.
Fatou's lemma first gives integrability of the target slice. The bound on
the right averages then permits dominated convergence at that height.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace FloatingHexagon

noncomputable def rightMean (K : ℝ → ℝ → ℝ) (h t a : ℝ) :=
  (∫ s in h..h+t, K s a) / t

private theorem rightMean_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {M h t : ℝ} {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hh : h ∈ Ioo 0 M) (ht : t ∈ Ioo 0 (M-h))
    (hi : Integrable (fun p : ℝ × ℝ => K p.2 p.1) (μ.prod (volume.restrict (Ioo 0 M))))
    (he : ∀ᵐ s ∂volume.restrict (Ioo 0 M), (∫ a, K s a ∂μ) = f s) :
    Integrable (rightMean K h t) μ ∧
      (∫ a, rightMean K h t a ∂μ) = (∫ s in h..h+t, f s) / t := by
  have hle : h ≤ h+t := le_add_of_nonneg_right ht.1.le
  have hsub : Ioc h (h+t) ⊆ Ioo 0 M := by
    intro s hs
    exact ⟨hh.1.trans hs.1, hs.2.trans_lt (by rw [add_comm]; exact lt_sub_iff_add_lt.mp ht.2)⟩
  have hmeas := Measure.restrict_mono_set (volume : Measure ℝ) hsub
  have hi' : Integrable (Function.uncurry (fun a s => K s a))
      (μ.prod (volume.restrict (Ioc h (h+t)))) :=
    hi.mono_measure (Measure.prod_mono le_rfl hmeas)
  constructor
  · unfold rightMean
    simp_rw [intervalIntegral.integral_of_le hle]
    exact hi'.integral_prod_left.div_const t
  · simp only [rightMean, intervalIntegral.integral_of_le hle]
    rw [integral_div, integral_integral_swap hi', integral_congr_ae (he.filter_mono (ae_mono hmeas))]

private theorem rightMean_limit {M h : ℝ} {f : ℝ → ℝ}
    (hh : h ∈ Ioo 0 M) (hc : ContinuousOn f (Ioo 0 M)) :
    Tendsto (fun t => (∫ s in h..h+t, f s) / t) (𝓝[>] 0) (𝓝 (f h)) := by
  have hm : StronglyMeasurableAtFilter f (𝓝 h) volume :=
    ⟨Ioo 0 M, isOpen_Ioo.mem_nhds hh, hc.aestronglyMeasurable measurableSet_Ioo⟩
  have hd := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable f volume h h from IntervalIntegrable.refl) hm
    (hc.continuousAt (isOpen_Ioo.mem_nhds hh))
  simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    hd.tendsto_slope_zero_right

/-- Fatou at the right filter, with no assumed integrability of the limiting slice. -/
private theorem rightMean_fatou {μ : Measure ℝ} {g : ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    {L : ℝ} (hm : Measurable g)
    (hA : ∀ᶠ t in 𝓝[>] 0, Integrable (A t) μ ∧ ∀ᵐ a ∂μ, 0 ≤ A t a)
    (hI : Tendsto (fun t => ∫ a, A t a ∂μ) (𝓝[>] 0) (𝓝 L))
    (hl : ∀ᵐ a ∂μ, Tendsto (fun t => A t a) (𝓝[>] 0) (𝓝 (g a))) :
    Integrable g μ := by
  classical
  let B (t : ℝ) := if Integrable (A t) μ then A t else 0
  have hi (t : ℝ) : Integrable (B t) μ := by
    unfold B
    split
    · assumption
    · exact integrable_zero _ _ _
  have hlim : Tendsto (fun t => ∫⁻ a, ‖B t a‖ₑ ∂μ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal L)) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hI).congr' ?_
    filter_upwards [hA] with t ht
    change ENNReal.ofReal (∫ a, A t a ∂μ) = _
    have hb : B t = A t := if_pos ht.1
    have hn : (fun a => ‖A t a‖) =ᵐ[μ] A t :=
      ht.2.mono fun a ha => Real.norm_of_nonneg ha
    rw [hb, ← ofReal_integral_norm_eq_lintegral_enorm ht.1, integral_congr_ae hn]
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  calc
    (∫⁻ a, ‖g a‖ₑ ∂μ) =
        ∫⁻ a, liminf (fun t => ‖B t a‖ₑ) (𝓝[>] 0) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hl] with a ha
      have hb : Tendsto (fun t => B t a) (𝓝[>] 0) (𝓝 (g a)) := by
        refine ha.congr' ?_
        filter_upwards [hA] with t ht
        simp only [B, if_pos ht.1]
      exact hb.enorm.liminf_eq.symm
    _ ≤ liminf (fun t => ∫⁻ a, ‖B t a‖ₑ ∂μ) (𝓝[>] 0) :=
      lintegral_liminf_le' (fun t => (hi t).aemeasurable.enorm)
    _ = ENNReal.ofReal L := hlim.liminf_eq
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Right averages recover an integrable slice and its mass from an almost everywhere
identity for the masses of the nearby slices. -/
theorem right_recovery {μ : Measure ℝ} [IsFiniteMeasure μ] {M h : ℝ}
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hh : h ∈ Ioo 0 M)
    (hi : Integrable (fun p : ℝ × ℝ => K p.2 p.1) (μ.prod (volume.restrict (Ioo 0 M))))
    (hc : ContinuousOn f (Ioo 0 M))
    (he : ∀ᵐ s ∂volume.restrict (Ioo 0 M), (∫ a, K s a ∂μ) = f s)
    (hp : ∀ᵐ a ∂μ, 0 ≤ K h a) (hm : Measurable (K h))
    (hb : ∀ t ∈ Ioo 0 (M-h), ∀ᵐ a ∂μ,
      0 ≤ rightMean K h t a ∧ rightMean K h t a ≤ 2 * K h a)
    (hl : ∀ᵐ a ∂μ, Tendsto (fun t => rightMean K h t a) (𝓝[>] 0) (𝓝 (K h a))) :
    Integrable (K h) μ ∧ (∫ a, K h a ∂μ) = f h := by
  have hsmall : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 (M-h) := Ioo_mem_nhdsGT (sub_pos.mpr hh.2)
  have hI : Tendsto (fun t => ∫ a, rightMean K h t a ∂μ) (𝓝[>] 0) (𝓝 (f h)) := by
    refine (rightMean_limit hh hc).congr' ?_
    filter_upwards [hsmall] with t ht using (rightMean_integral hh ht hi he).2.symm
  have hA : ∀ᶠ t in 𝓝[>] 0, Integrable (rightMean K h t) μ ∧
      ∀ᵐ a ∂μ, 0 ≤ rightMean K h t a := by
    filter_upwards [hsmall] with t ht
    exact ⟨(rightMean_integral hh ht hi he).1, (hb t ht).mono fun _ ha => ha.1⟩
  have hk := rightMean_fatou hm hA hI hl
  refine ⟨hk, tendsto_nhds_unique ?_ hI⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (F := rightMean K h) (f := K h) (fun a => 2 * ‖K h a‖)
    (hA.mono fun _ ht => ht.1.aestronglyMeasurable) ?_ (hk.norm.const_mul 2) hl
  filter_upwards [hsmall] with t ht
  filter_upwards [hb t ht, hp] with a ha ha'
  rw [Real.norm_of_nonneg ha.1, Real.norm_of_nonneg ha']
  exact ha.2

end FloatingHexagon
