import KernelUnique

/-! Positive combinations of compact Stieltjes kernels. Uniqueness is
needed only to exclude negative coefficients on the upper half-line. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace FloatingHexagon

def RayKernel (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ b ∂μ, b ∈ Icc (0:ℝ) 1) ∧
    ∀ h : ℝ, 0 < h → f h = ∫ b, (1 - (1 - h/M)*b)⁻¹ ∂μ

namespace RayKernel

variable {M : ℝ} {f g : ℝ → ℝ}

private theorem denominator {h b : ℝ} (_hM : 0 < M) (_hh : 0 < h) (hb : b ∈ Icc (0:ℝ) 1) :
    min 1 (h/M) ≤ 1 - (1-h/M)*b := by
  rcases le_total 1 (h/M) with e|e
  · rw [min_eq_left e]
    nlinarith [hb.1]
  · rw [min_eq_right e]
    nlinarith [hb.2]

theorem nonnegative (hf : RayKernel M f) (hM : 0 < M) {h : ℝ} (hh : 0 < h) : 0 ≤ f h := by
  obtain ⟨μ, _, hs, he⟩ := hf
  rw [he h hh]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with b hb
  exact inv_nonneg.mpr ((lt_min one_pos (div_pos hh hM)).le.trans (denominator hM hh hb))

theorem plus (hf : RayKernel M f) (hg : RayKernel M g) (hM : 0 < M) :
    RayKernel M (fun h => f h + g h) := by
  obtain ⟨μ, hμ, sμ, eμ⟩ := hf
  obtain ⟨ν, hν, sν, eν⟩ := hg
  refine ⟨μ+ν, inferInstance, ?_, ?_⟩
  · rw [ae_add_measure_iff]
    exact ⟨sμ,sν⟩
  · intro h hh
    change f h + g h = _
    rw [eμ h hh, eν h hh, integral_add_measure (kernel_integrable hM sμ hh)
      (kernel_integrable hM sν hh)]

theorem scale (hf : RayKernel M f) {a : ℝ} (ha : 0 ≤ a) :
    RayKernel M (fun h => a * f h) := by
  obtain ⟨μ, hμ, sμ, eμ⟩ := hf
  let r : ℝ≥0 := ⟨a,ha⟩
  refine ⟨r • μ, inferInstance, Measure.ae_smul_measure sμ r, ?_⟩
  intro h hh
  change a * f h = _
  rw [integral_smul_nnreal_measure, eμ h hh]
  rfl

theorem extend_eq (hf : RayKernel M f) (hg : RayKernel M g) (hM : 0 < M)
    (eq : ∀ h ∈ Ioo 0 M, f h = g h) (h : ℝ) (hh : 0 < h) : f h = g h := by
  obtain ⟨μ, hμ, sμ, eμ⟩ := hf
  obtain ⟨ν, hν, sν, eν⟩ := hg
  rw [eμ h hh, eν h hh]
  exact kernel_unique hM sμ sν (fun u hu =>
    (eμ u hu.1).symm.trans ((eq u hu).trans (eν u hu.1))) h hh

theorem restrict_eq (hf : RayKernel M f) (eq : ∀ h ∈ Ioo 0 M, g h = f h) : HasKernel M g := by
  obtain ⟨μ,hμ,sμ,eμ⟩ := hf
  exact ⟨μ,hμ,sμ,fun h hh => (eq h hh).trans (eμ h hh.1)⟩

theorem of_local {T : ℝ → ℝ} (ht : HasKernel M T) :
    ∃ F, RayKernel M F ∧ ∀ h ∈ Ioo 0 M, T h = F h := by
  obtain ⟨μ,hμ,sμ,eμ⟩ := ht
  exact ⟨_, ⟨μ,hμ,sμ,fun _ _ => rfl⟩,eμ⟩

/-- The limits of the two kernels have different behaviour at infinity. -/
theorem lower_coefficient {T : ℝ → ℝ} {a c : ℝ} (hM : 0 < M)
    (hf : RayKernel M f) (hg : RayKernel M g) (ht : HasKernel M T)
    (h0 : Tendsto f atTop (𝓝 0)) (h1 : Tendsto g atTop (𝓝 c)) (hc : 0 < c)
    (he : ∀ h ∈ Ioo 0 M, T h = (1-a)*f h + a*g h) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨F, hF, hTF⟩ := of_local ht
  have heq := (hF.plus (hg.scale (neg_nonneg.mpr ha.le)) hM).extend_eq
    (hf.scale (sub_nonneg.mpr (ha.le.trans zero_le_one))) hM
    (by
      intro h hh
      rw [← hTF h hh, he h hh]
      ring)
  have hm : ∀ᶠ h in atTop, (-a)*g h ≤ (1-a)*f h := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    exact (le_add_of_nonneg_left (hF.nonnegative hM hh)).trans_eq (heq h hh)
  have hn := le_of_tendsto_of_tendsto (h1.const_mul (-a)) (h0.const_mul (1-a)) hm
  rw [mul_zero] at hn
  exact (mul_pos (neg_pos.mpr ha) hc).not_ge hn

end RayKernel
end FloatingHexagon
