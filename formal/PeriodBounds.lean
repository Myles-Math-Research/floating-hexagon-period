import PeriodSigns
import Mathlib.Analysis.Real.Pi.Bounds

/-! Strict tangent and chord bounds from the first moment, in energy coordinates. -/

open MeasureTheory Filter Set
noncomputable section
namespace FloatingHexagon.KernelLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M A h : ℝ}

private theorem id_integrable (k : KernelLaw μ) :
    Integrable (fun b => b) μ := by
  refine (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [k.support] with b hb
  change ‖b‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos hb.1]
  exact hb.2.le

theorem sharp_bounds (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A) (hh : h ∈ Ioo 0 M) :
    A / (1 - (1 - h / M) * (5 / 9)) < mix μ M A h ∧
      mix μ M A h < A * (1 + 5 * (M - h) / (9 * h)) := by
  let t := 1 - h / M
  let m := (5 / 9 : ℝ)
  let f := fun b : ℝ => (1 - t * b)⁻¹
  let l := fun b : ℝ => (1 - t * m)⁻¹ + t / (1 - t * m) ^ 2 * (b - m)
  let u := fun b : ℝ => 1 + t / (1 - t) * b
  have ht : 0 < t := sub_pos.mpr ((div_lt_one hM).mpr hh.2)
  have h1 : t < 1 := sub_lt_self _ (div_pos hh.1 hM)
  have hd (b : ℝ) (hb : b < 1) : 0 < 1 - t * b := by
    have he := mul_lt_mul_of_pos_left hb ht
    linarith only [h1, he]
  have hu := sub_pos.mpr h1
  have hm := hd m (by norm_num [m])
  have hf : Integrable f μ := k.integrable hM hh.1
  have hl : Integrable l μ := (integrable_const _).add
    ((k.id_integrable.sub (integrable_const m)).const_mul (t / (1 - t * m) ^ 2))
  have hi : Integrable u μ := (integrable_const _).add (k.id_integrable.const_mul (t / (1 - t)))
  have ell : (∫ b, l b ∂μ) = (1 - t * m)⁻¹ := by
    unfold l
    have hu' : Integrable (fun b => b - m) μ := k.id_integrable.sub (integrable_const m)
    rw [integral_add (integrable_const _) (hu'.const_mul _), integral_const_mul,
      integral_sub k.id_integrable (integrable_const m), k.mean]
    simp [m]
  have eu : (∫ b, u b ∂μ) = 1 + 5 * (M - h) / (9 * h) := by
    unfold u
    rw [integral_add (integrable_const _) (k.id_integrable.const_mul _), integral_const_mul,
      k.mean, integral_const]
    simp only [probReal_univ, one_smul]
    have hp := hh.1
    dsimp [t]
    rw [sub_sub_cancel]
    field_simp
  have diff (b : ℝ) (hb : b < 1) :
      f b - l b = (t * (b - m)) ^ 2 / ((1 - t * b) * (1 - t * m) ^ 2) := by
    have hdb := hd b hb
    unfold f l
    field_simp
    ring
  have hlle : l ≤ᵐ[μ] f := by
    filter_upwards [k.support] with b hb
    have hdb := hd b hb.2
    rw [← sub_nonneg, diff b hb.2]
    positivity
  have hult : ∀ᵐ b ∂μ, f b < u b := by
    filter_upwards [k.support] with b hb
    have hdb := hd b hb.2
    have he : u b - f b = t ^ 2 * b * (1 - b) / ((1 - t) * (1 - t * b)) := by
      unfold u f
      field_simp
      ring
    rw [← sub_pos, he]
    exact div_pos (mul_pos (mul_pos (pow_pos ht 2) hb.1) (sub_pos.mpr hb.2)) (mul_pos hu hdb)
  have hule : f ≤ᵐ[μ] u := hult.mono fun _ hx => hx.le
  have hlo : (∫ b, l b ∂μ) < ∫ b, f b ∂μ := by
    refine lt_of_le_of_ne (integral_mono_ae hl hf hlle) ?_
    intro he
    have heq := (integral_eq_iff_of_ae_le hl hf hlle).mp he
    apply k.not_point m
    filter_upwards [k.support, heq] with b hb eb
    have hdb := hd b hb.2
    have hz := diff b hb.2
    rw [eb, sub_self] at hz
    have hden : 0 < (1 - t * b) * (1 - t * m) ^ 2 := by positivity
    have hz' := (div_eq_zero_iff.mp hz.symm).resolve_right hden.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hz')).resolve_left ht.ne')
  have hhi : (∫ b, f b ∂μ) < ∫ b, u b ∂μ := by
    refine lt_of_le_of_ne (integral_mono_ae hf hi hule) ?_
    intro he
    obtain ⟨b, hb, eb⟩ := (hult.and ((integral_eq_iff_of_ae_le hf hi hule).mp he)).exists
    exact hb.ne eb
  rw [ell] at hlo
  rw [eu] at hhi
  rw [div_eq_mul_inv A]
  exact ⟨mul_lt_mul_of_pos_left hlo hA, mul_lt_mul_of_pos_left hhi hA⟩

private theorem weighted_tangent (k : KernelLaw μ) {t r : ℝ} (ht : 0 < t) (h1 : t < 1)
    (hr : r < 1) {g w v : ℝ → ℝ}
    (hg : Integrable g μ) (hw : Integrable w μ) (hv : Integrable v μ)
    (hp : ∀ᵐ b ∂μ, 0 < w b) (he : ∀ b, v b = b * w b)
    (hm : (∫ b, v b ∂μ) = r * ∫ b, w b ∂μ)
    (hge : ∀ b : ℝ, b < 1 → g b = t * w b / (1 - t * b)) :
    t / (1 - t * r) * (∫ b, w b ∂μ) < ∫ b, g b ∂μ := by
  let l := fun b => t / (1 - t * r) * w b + t ^ 2 / (1 - t * r) ^ 2 * (v b - r * w b)
  have hi : Integrable l μ :=
    (hw.const_mul _).add ((hv.sub (hw.const_mul _)).const_mul _)
  have hl : (∫ b, l b ∂μ) = t / (1 - t * r) * ∫ b, w b ∂μ := by
    unfold l
    have hv' : Integrable (fun b => v b - r * w b) μ := hv.sub (hw.const_mul r)
    rw [integral_add (hw.const_mul _) (hv'.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hv (hw.const_mul _),
      integral_const_mul, hm]
    ring
  have hd (b : ℝ) (hb : b < 1) : 0 < 1 - t * b := by
    linarith only [h1, mul_lt_mul_of_pos_left hb ht]
  have hdr := hd r hr
  have heq (b : ℝ) (hb : b < 1) : g b - l b =
      t ^ 3 * w b * (b - r) ^ 2 / ((1 - t * b) * (1 - t * r) ^ 2) := by
    have hdb := hd b hb
    unfold l
    rw [hge b hb, he b]
    field_simp
    ring
  have hle : l ≤ᵐ[μ] g := by
    filter_upwards [k.support, hp] with b hb hpb
    have hdb := hd b hb.2
    rw [← sub_nonneg, heq b hb.2]
    positivity
  rw [← hl]
  refine lt_of_le_of_ne (integral_mono_ae hi hg hle) ?_
  intro h
  have hae := (integral_eq_iff_of_ae_le hi hg hle).mp h
  apply k.not_point r
  filter_upwards [k.support, hp, hae] with b hb hpb eb
  have hdb := hd b hb.2
  have hz := heq b hb.2
  rw [eb, sub_self] at hz
  have hden : 0 < (1 - t * b) * (1 - t * r) ^ 2 := by positivity
  have hnum : 0 < t ^ 3 * w b := by positivity
  have hz' := (div_eq_zero_iff.mp hz.symm).resolve_right hden.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz').resolve_left hnum.ne'))

/-- Sharper bounds using both moments. The two tangent points are the means
under the weights `b` and `1 - b`, respectively. -/
theorem two_moment_bounds (k : KernelLaw μ) (hM : 0 < M) (hA : 0 < A)
    (hh : h ∈ Ioo 0 M) :
    let t := 1 - h / M
    A * (1 + 5 / 9 * t / (1 - t * (31 / 45))) < mix μ M A h ∧
      mix μ M A h < A * ((1 - 4 / 9 * t / (1 - t * (7 / 18))) / (1 - t)) := by
  let t := 1 - h / M
  let f := fun b : ℝ => (1 - t * b)⁻¹
  have ht : 0 < t := sub_pos.mpr ((div_lt_one hM).mpr hh.2)
  have h1 : t < 1 := sub_lt_self _ (div_pos hh.1 hM)
  have hd (b : ℝ) (hb : b < 1) : 0 < 1 - t * b := by
    linarith only [h1, mul_lt_mul_of_pos_left hb ht]
  have hf : Integrable f μ := k.integrable hM hh.1
  have hs : Integrable (fun b => b ^ 2) μ := by
    refine k.id_integrable.mono' (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable ?_
    filter_upwards [k.support] with b hb
    change ‖b ^ 2‖ ≤ b
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hb.1, hb.2]
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  constructor
  · have lo := k.weighted_tangent (r := 31 / 45) (g := fun b => f b - 1)
      ht h1 (by norm_num) (hf.sub hc) k.id_integrable hs
      (k.support.mono fun _ hb => hb.1) (fun b => by ring)
      (by rw [k.second, k.mean]; norm_num) (by
        intro b hb
        have hdb := hd b hb
        unfold f
        field_simp
        ring)
    rw [integral_sub hf hc, k.mean, integral_const, probReal_univ, one_smul] at lo
    change A * (1 + 5 / 9 * t / (1 - t * (31 / 45))) < A * ∫ b, f b ∂μ
    apply mul_lt_mul_of_pos_left _ hA
    rw [show t / (1 - t * (31 / 45)) * (5 / 9) =
      5 / 9 * t / (1 - t * (31 / 45)) by ring] at lo
    linarith only [lo]
  · have hi := k.weighted_tangent (r := 7 / 18)
      (g := fun b => 1 - (1 - t) * f b) (w := fun b => 1 - b) (v := fun b => b - b ^ 2)
      ht h1 (by norm_num) (hc.sub (hf.const_mul _)) (hc.sub k.id_integrable)
      (k.id_integrable.sub hs) (k.support.mono fun _ hb => sub_pos.mpr hb.2) (fun b => by ring)
      (by
        rw [integral_sub k.id_integrable hs, integral_sub hc k.id_integrable, k.second,
          k.mean, integral_const, probReal_univ, one_smul]
        norm_num) (by
        intro b hb
        have hdb := hd b hb
        unfold f
        field_simp
        ring)
    rw [integral_sub hc (hf.const_mul _), integral_const_mul, integral_sub hc k.id_integrable,
      k.mean, integral_const, probReal_univ, one_smul] at hi
    change A * (∫ b, f b ∂μ) < A * ((1 - 4 / 9 * t / (1 - t * (7 / 18))) / (1 - t))
    apply mul_lt_mul_of_pos_left _ hA
    rw [lt_div_iff₀ (sub_pos.mpr h1)]
    rw [show t / (1 - t * (7 / 18)) * (1 - 5 / 9) =
      4 / 9 * t / (1 - t * (7 / 18)) by ring] at hi
    linarith only [hi]

/-- Uniform numerical corollary on the geometric interval. -/
theorem geometric_bound (k : KernelLaw μ)
    (hh : h ∈ Ioo (1 + Real.sqrt 2) (3 * Real.sqrt 3 / 2)) :
    mix μ (3 * Real.sqrt 3 / 2) (4 * Real.pi / 3) h < 4.36201 := by
  let M := 3 * Real.sqrt 3 / 2
  let t := 1 - h / M
  have hM : 0 < M := by unfold M; positivity
  have h2 : 1.414213 < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h3 : Real.sqrt 3 < 1.732051 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hhi : t < 0.0707695 := by
    unfold t
    rw [sub_lt_comm, lt_div_iff₀ hM]
    unfold M
    linarith only [h2, h3, hh.1]
  have ha : 0 < 4 * Real.pi / 3 := by positivity
  have hb := (k.two_moment_bounds hM ha
    (show h ∈ Ioo 0 M from ⟨by linarith only [h2, hh.1], hh.2⟩)).2
  apply hb.trans
  have e : 0 < 1 - t := by linarith only [hhi]
  have d : 0 < 1 - t * (7 / 18) := by linarith only [hhi]
  have hr : (1 - 4 / 9 * t / (1 - t * (7 / 18))) / (1 - t) =
      3 / 11 / (1 - t) + 8 / 11 / (1 - t * (7 / 18)) := by
    have hd' : 0 < 18 - t * 7 := by linarith only [d]
    field_simp
    ring
  have he : 3 / 11 / (1 - t) < 3 / 11 / (1 - (0.0707695 : ℝ)) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hhi])
  have hd : 8 / 11 / (1 - t * (7 / 18)) < 8 / 11 / (1 - (0.0707695 : ℝ) * (7 / 18)) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hhi])
  rw [hr]
  refine (mul_lt_mul_of_pos_left (add_lt_add he hd) ha).trans ?_
  linarith only [Real.pi_lt_d6]

end FloatingHexagon.KernelLaw
