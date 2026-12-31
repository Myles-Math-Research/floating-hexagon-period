import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Integrating the energy tail. The singular factor 1/s cancels against
the length of the interval 0 < h < s before Fubini is applied. -/

open MeasureTheory Set Real
noncomputable section
namespace FloatingHexagon

def tailInt (T : ℝ → ℝ) (M h : ℝ) := ∫ s in h..M, T s / s

namespace Tail

private def cut (T : ℝ → ℝ) (n : ℕ) (h s : ℝ) :=
  if h < s then h^n * (T s / s) else 0

private lemma row {M h : ℝ} (T : ℝ → ℝ) (n : ℕ) (hh : h ∈ Ioo 0 M) :
    (∫ s in Ioo 0 M, cut T n h s) = h^n * tailInt T M h := by
  have he : Ioo 0 M ∩ Ioi h = Ioo h M := by
    ext s
    exact ⟨fun hs => ⟨hs.2,hs.1.2⟩, fun hs => ⟨⟨hh.1.trans hs.1, hs.2⟩, hs.1⟩⟩
  have hf : cut T n h = (Ioi h).indicator (fun s => h^n * (T s / s)) := by
    funext s
    simp only [cut, indicator, mem_Ioi]
  rw [hf, setIntegral_indicator measurableSet_Ioi, he, integral_const_mul, tailInt,
    intervalIntegral.integral_of_le hh.2.le, integral_Ioc_eq_integral_Ioo]

private lemma col {M s : ℝ} (T : ℝ → ℝ) (n : ℕ) (hs : s ∈ Ioo 0 M) :
    (∫ h in Ioo 0 M, cut T n h s) = s^n * T s / ((n : ℝ)+1) := by
  have hf : (fun h => cut T n h s) = (Iio s).indicator (fun h => h^n * (T s / s)) := by
    funext h
    simp only [cut, indicator, mem_Iio]
  rw [hf, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hs.2.le,
    integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.1.le, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, pow_succ]
  field_simp [hs.1.ne']

private lemma cut_integrable {M : ℝ} {T : ℝ → ℝ}
    (ht : IntegrableOn T (Ioo 0 M)) (hp : ∀ s ∈ Ioo 0 M, 0 ≤ T s) (n : ℕ) :
    Integrable (Function.uncurry (cut T n))
      ((volume.restrict (Ioo 0 M)).prod (volume.restrict (Ioo 0 M))) := by
  have hm : AEStronglyMeasurable (Function.uncurry (cut T n))
      ((volume.restrict (Ioo 0 M)).prod (volume.restrict (Ioo 0 M))) := by
    have he : Function.uncurry (cut T n) =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => p.1^n * (T p.2 / p.2)) := by
      funext p
      simp only [Function.uncurry, cut, indicator, mem_ofPred_eq]
    rw [he]
    apply AEStronglyMeasurable.indicator _ (measurableSet_lt measurable_fst measurable_snd)
    simp only [div_eq_mul_inv]
    exact (measurable_fst.pow_const n).aestronglyMeasurable.mul
      (ht.1.comp_snd.mul measurable_snd.inv.aestronglyMeasurable)
  apply (integrable_prod_iff' hm).mpr
  constructor
  · apply ae_of_all
    intro s
    have he : (fun h => Function.uncurry (cut T n) (h,s)) =
        (Iio s).indicator (fun h => h^n * (T s / s)) := by
      funext h
      simp only [Function.uncurry, cut, indicator, mem_Iio]
    rw [he]
    have hi : IntegrableOn (fun h : ℝ => h^n * (T s / s)) (Icc 0 M) :=
      ContinuousOn.integrableOn_Icc (by fun_prop)
    exact (hi.mono_set Ioo_subset_Icc_self).indicator measurableSet_Iio
  · have hi : IntegrableOn (fun s : ℝ => s^n * T s) (Ioo 0 M) := by
      refine Integrable.bdd_mul (c := M^n) ht (by fun_prop) ?_
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s hs
      rw [Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
      exact pow_le_pow_left₀ hs.1.le hs.2.le n
    apply (Integrable.div_const hi ((n : ℝ)+1)).congr
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    dsimp only [Function.uncurry]
    rw [← col T n hs]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro h hh
    symm
    apply Real.norm_of_nonneg
    unfold cut
    split
    · exact mul_nonneg (pow_nonneg hh.1.le _) (div_nonneg (hp s hs) hs.1.le)
    · exact le_rfl

end Tail

theorem tail_int {M : ℝ} {T : ℝ → ℝ} (_hM : 0 < M)
    (ht : IntegrableOn T (Ioo 0 M)) (hp : ∀ s ∈ Ioo 0 M, 0 ≤ T s)
    (_hc : ContinuousOn T (Ioc 0 M)) : IntegrableOn (tailInt T M) (Ioo 0 M) := by
  apply (Tail.cut_integrable ht hp 0).integral_prod_left.congr
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro h hh
  simpa only [pow_zero, one_mul, Function.uncurry] using Tail.row T 0 hh

theorem tail_moment {M : ℝ} {T : ℝ → ℝ} (_hM : 0 < M)
    (ht : IntegrableOn T (Ioo 0 M)) (hp : ∀ s ∈ Ioo 0 M, 0 ≤ T s)
    (_hc : ContinuousOn T (Ioc 0 M)) (n : ℕ) :
    ((n:ℝ)+1) * (∫ h in Ioo 0 M, h^n * tailInt T M h) =
      ∫ h in Ioo 0 M, h^n * T h := by
  have h : (∫ h in Ioo 0 M, h^n * tailInt T M h) =
      (∫ s in Ioo 0 M, s^n * T s) / ((n:ℝ)+1) := by
    calc
      _ = ∫ h in Ioo 0 M, ∫ s in Ioo 0 M, Tail.cut T n h s := by
        apply setIntegral_congr_fun measurableSet_Ioo
        exact fun _ hh => (Tail.row T n hh).symm
      _ = ∫ s in Ioo 0 M, ∫ h in Ioo 0 M, Tail.cut T n h s :=
        integral_integral_swap (Tail.cut_integrable ht hp n)
      _ = _ := by
        rw [← integral_div]
        apply setIntegral_congr_fun measurableSet_Ioo
        exact fun _ hs => Tail.col T n hs
  rw [h]
  field_simp

theorem tail_continuous {M : ℝ} {T : ℝ → ℝ} (_hM : 0 < M)
    (_ht : IntegrableOn T (Ioo 0 M)) (_hp : ∀ s ∈ Ioo 0 M, 0 ≤ T s)
    (hc : ContinuousOn T (Ioc 0 M)) : ContinuousOn (tailInt T M) (Ioo 0 M) := by
  intro h hh
  have ha : 0 < h/2 := half_pos hh.1
  have hb : h/2 < h := half_lt_self hh.1
  have he : uIcc (h/2) M = Icc (h/2) M := uIcc_of_le (hb.trans hh.2).le
  have hi : IntegrableOn (fun s => T s / s) (uIcc (h/2) M) := by
    rw [he]
    apply ContinuousOn.integrableOn_Icc
    exact (hc.mono (fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩)).div continuousOn_id
      (fun _ hs => (ha.trans_le hs.1).ne')
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [he] at hcont
  exact (hcont.continuousAt (Icc_mem_nhds hb hh.2)).continuousWithinAt

end FloatingHexagon
