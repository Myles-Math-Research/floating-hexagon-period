import Flux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration on a fixed rectangle. The cosine-weighted identity computes
the turn of a particular labelled edge, without averaging over edge labels. -/
noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon

def angleVol : Measure ℝ := volume.restrict (Ioo 0 π)
def boxVol : Measure (ℝ × ℝ) := angleVol.prod angleVol

instance : IsFiniteMeasure angleVol :=
  inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) π)))

instance : IsFiniteMeasure boxVol :=
  inferInstanceAs (IsFiniteMeasure (angleVol.prod angleVol))

theorem box_int {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f boxVol := by
  unfold boxVol angleVol
  rw [Measure.prod_restrict]
  apply IntegrableOn.mono_set (hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0:ℝ)) (b := π)).prod (isCompact_Icc (a := (0:ℝ)) (b := π))))
  exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem strip_eq (f : ℝ → ℝ) :
    (∫ a, f a ∂angleVol) = ∫ a in (0:ℝ)..π, f a := by
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  rfl

theorem boundary_cancel {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) (hb : f π = f 0) :
    (∫ x, g x ∂angleVol) = 0 := by
  rw [strip_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hf x) (hc.intervalIntegrable 0 π), hb, sub_self]

theorem flux_cancel (X Y P Q : ℝ → ℝ → ℝ)
    (hX : Continuous (fun p : ℝ × ℝ => X p.1 p.2))
    (hY : Continuous (fun p : ℝ × ℝ => Y p.1 p.2))
    (dX : ∀ a b, HasDerivAt (fun z => P z b) (X a b) a)
    (dY : ∀ a b, HasDerivAt (Q a) (Y a b) b)
    (bP : ∀ b, P π b = P 0 b) (bQ : ∀ a, Q a π = Q a 0) :
    (∫ p : ℝ × ℝ, X p.1 p.2 + Y p.1 p.2 ∂boxVol) = 0 := by
  have hi := box_int hX
  have hj := box_int hY
  rw [integral_add hi hj]
  unfold boxVol at *
  rw [integral_prod_symm _ hi, integral_prod _ hj]
  have hzX (b : ℝ) : (∫ a, X a b ∂angleVol) = 0 :=
    boundary_cancel (f := fun a => P a b) (g := fun a => X a b) (fun a => dX a b)
      (hX.comp (continuous_id.prodMk (continuous_const (y := b)))) (bP b)
  have hzY (a : ℝ) : (∫ b, Y a b ∂angleVol) = 0 :=
    boundary_cancel (f := Q a) (g := Y a) (dY a)
      (hY.comp ((continuous_const (y := a)).prodMk continuous_id)) (bQ a)
  simp only [hzX, hzY, integral_zero, add_zero]

theorem zero_flux (n : ℕ) (r s t k : ℝ) :
    (∫ p : ℝ × ℝ, dxFlux n r s t k p.1 p.2 + dyFlux n r s t p.1 p.2 ∂boxVol) = 0 := by
  have hX : Continuous (fun p : ℝ × ℝ => dxFlux n r s t k p.1 p.2) := by
    unfold dxFlux componentD ham wave ha ca haa caa
    fun_prop
  have hY : Continuous (fun p : ℝ × ℝ => dyFlux n r s t p.1 p.2) := by
    unfold dyFlux componentD ham wave hb cb hbb cbb
    fun_prop
  refine flux_cancel (dxFlux n r s t k) (dyFlux n r s t)
    (fluxX n r s t k) (fluxY n r s t) hX hY (fluxX_deriv n r s t k)
    (fluxY_deriv n r s t) ?_ ?_
  · intro b; simp [fluxX, component, ham, ca]
  · intro a; simp [fluxY, component, hb, cb]

def hmom (k : ℕ) : ℝ := ∫ p : ℝ × ℝ, ham p.1 p.2 ^ k ∂boxVol
def amom (k : ℕ) : ℝ :=
  ∫ p : ℝ × ℝ, ham p.1 p.2 ^ k * -cos (2*p.1) ∂boxVol

theorem hmom_zero : hmom 0 = π ^ 2 := by
  unfold hmom boxVol
  simp only [pow_zero]
  rw [integral_prod _ (integrable_const _)]
  simp only [strip_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

theorem ham_power_int (n : ℕ) : Integrable (fun p : ℝ × ℝ => ham p.1 p.2 ^ n) boxVol :=
  box_int (by unfold ham; fun_prop)

theorem turn_power_int (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => ham p.1 p.2 ^ n * -cos (2*p.1)) boxVol :=
  box_int (by unfold ham; fun_prop)

theorem hmom_rec (n : ℕ) :
    12 * ((n:ℝ)+2)^2 * hmom (n+2) = 9 * (3*(n:ℝ)+2) * (3*n+4) * hmom n := by
  have hz := zero_flux n (4*n+7) (n+1) (-3*(5*n+6)/2) 0
  simp_rw [moment_flux] at hz
  rw [integral_sub ((ham_power_int n).const_mul _) ((ham_power_int (n+2)).const_mul _),
    integral_const_mul, integral_const_mul] at hz
  exact (sub_eq_zero.mp hz).symm

theorem amom_eq (n : ℕ) :
    2 * ((n:ℝ)+1) * amom n = (n:ℝ) * hmom n := by
  have hz := zero_flux n 0 0 1 4
  simp_rw [turn_flux] at hz
  rw [integral_sub ((turn_power_int n).const_mul _) ((ham_power_int n).const_mul _),
    integral_const_mul, integral_const_mul] at hz
  unfold hmom amom
  linear_combination hz / 6

end FloatingHexagon
