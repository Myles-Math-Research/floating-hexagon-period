import Flow

/-! A flux certificate for the unweighted and angular moments.  The auxiliary
rectangle is (0,π)² in (a,b), so all four boundary fluxes vanish. -/
noncomputable section
open MeasureTheory Set Real
namespace FloatingHexagon

def ha (a b : ℝ) := 2 * cos a * cos b - 2 * (2 * cos a ^ 2 - 1)
def hb (a b : ℝ) := -2 * sin a * sin b
def ca (a b : ℝ) := -2 * sin a * cos b - 4 * sin a * cos a
def cb (a b : ℝ) := -2 * cos a * sin b
def haa (a b : ℝ) := -2 * sin a * cos b + 8 * sin a * cos a
def hbb (a b : ℝ) := -2 * sin a * cos b
def caa (a b : ℝ) := -2 * cos a * cos b - 4 * (2 * cos a ^ 2 - 1)
def cbb (a b : ℝ) := -2 * cos a * cos b

theorem ham_da (a b : ℝ) : HasDerivAt (fun t => ham t b) (ha a b) a := by
  unfold ham ha
  convert! ((Real.hasDerivAt_sin a).const_mul 2).mul
    ((Real.hasDerivAt_cos a).const_sub (cos b)) using 1
  linear_combination -2 * Real.sin_sq_add_cos_sq a

theorem ham_db (a b : ℝ) : HasDerivAt (ham a) (hb a b) b := by
  unfold ham hb
  convert! ((Real.hasDerivAt_cos b).sub_const (cos a)).const_mul (2 * sin a) using 1
  ring

theorem wave_da (a b : ℝ) : HasDerivAt (fun t => wave t b) (ca a b) a := by
  unfold wave ca
  convert! (((Real.hasDerivAt_cos a).const_mul 2).mul_const (cos b)).add
    ((((Real.hasDerivAt_cos a).pow 2).const_mul 2).sub_const 1) using 1
  norm_num
  ring

theorem wave_db (a b : ℝ) : HasDerivAt (wave a) (cb a b) b := by
  unfold wave cb
  convert! ((Real.hasDerivAt_cos b).const_mul (2 * cos a)).add_const
    (2 * cos a ^ 2 - 1) using 1
  ring

theorem ha_da (a b : ℝ) : HasDerivAt (fun t => ha t b) (haa a b) a := by
  unfold ha haa
  convert! (((Real.hasDerivAt_cos a).const_mul 2).mul_const (cos b)).sub
    (((((Real.hasDerivAt_cos a).pow 2).const_mul 2).sub_const 1).const_mul 2) using 1
  norm_num
  ring

theorem hb_db (a b : ℝ) : HasDerivAt (hb a) (hbb a b) b := by
  exact (Real.hasDerivAt_sin b).const_mul (-2 * sin a)

theorem ca_da (a b : ℝ) : HasDerivAt (fun t => ca t b) (caa a b) a := by
  unfold ca caa
  convert! (((Real.hasDerivAt_sin a).const_mul (-2)).mul_const (cos b)).sub
    (((Real.hasDerivAt_sin a).const_mul 4).mul (Real.hasDerivAt_cos a)) using 1
  linear_combination -4 * Real.sin_sq_add_cos_sq a

theorem cb_db (a b : ℝ) : HasDerivAt (cb a) (cbb a b) b :=
  (Real.hasDerivAt_sin b).const_mul (-2 * cos a)

theorem gram_hh (a b : ℝ) :
    ha a b ^ 2 + 3 * hb a b ^ 2 = (wave a b - 3)^2 - 3 * ham a b ^ 2 := by
  unfold ha hb ham wave
  linear_combination 12 * (cos a ^ 2 - 2 * cos a * cos b + sin b ^ 2 + cos b ^ 2) *
    Real.sin_sq_add_cos_sq a - 12 * (cos a - 1) * (cos a + 1) * Real.sin_sq_add_cos_sq b

theorem gram_cc (a b : ℝ) :
    ca a b ^ 2 + 3 * cb a b ^ 2 = 9 + 6 * wave a b - 3 * wave a b ^ 2 + ham a b ^ 2 := by
  unfold ca cb ham wave
  linear_combination 12 * cos a * (cos a + 2 * cos b) * Real.sin_sq_add_cos_sq a +
    12 * cos a ^ 2 * Real.sin_sq_add_cos_sq b

theorem gram_hc (a b : ℝ) :
    ha a b * ca a b + 3 * hb a b * cb a b = -ham a b * (4 * wave a b + 6) := by
  unfold ha hb ca cb ham wave
  linear_combination 12 * cos a * sin a * Real.sin_sq_add_cos_sq b

def component (n : ℕ) (r s t k H C P Q : ℝ) :=
  r * H ^ (n+1) * P + H ^ n * (s * C + t) * Q + k * H ^ (n+1)

def componentD (n : ℕ) (r s t k H C P Q U V : ℝ) :=
  r * (((n:ℝ)+1) * H ^ n * P * P + H ^ (n+1) * U) +
  ((n:ℝ) * H ^ (n-1) * P * (s*C+t) + H ^ n * (s*Q)) * Q +
  H ^ n * (s*C+t) * V + k * (((n:ℝ)+1) * H ^ n * P)

theorem d_component (n : ℕ) (r s t k : ℝ) {x : ℝ} {H C P Q : ℝ → ℝ} {U V : ℝ}
    (h : HasDerivAt H (P x) x) (c : HasDerivAt C (Q x) x)
    (p : HasDerivAt P U x) (q : HasDerivAt Q V x) :
    HasDerivAt (fun y => component n r s t k (H y) (C y) (P y) (Q y))
      (componentD n r s t k (H x) (C x) (P x) (Q x) U V) x := by
  unfold component componentD
  convert! ((((h.pow (n+1)).const_mul r).mul p).add
    (((h.pow n).mul ((c.const_mul s).add_const t)).mul q)).add
    ((h.pow (n+1)).const_mul k) using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, Pi.mul_apply]
  ring

def fluxX (n : ℕ) (r s t k a b : ℝ) :=
  component n r s t k (ham a b) (wave a b) (ha a b) (ca a b)
def fluxY (n : ℕ) (r s t a b : ℝ) :=
  3 * component n r s t 0 (ham a b) (wave a b) (hb a b) (cb a b)
def dxFlux (n : ℕ) (r s t k a b : ℝ) :=
  componentD n r s t k (ham a b) (wave a b) (ha a b) (ca a b) (haa a b) (caa a b)
def dyFlux (n : ℕ) (r s t a b : ℝ) :=
  3 * componentD n r s t 0 (ham a b) (wave a b) (hb a b) (cb a b) (hbb a b) (cbb a b)

theorem fluxX_deriv (n : ℕ) (r s t k a b : ℝ) :
    HasDerivAt (fun z => fluxX n r s t k z b) (dxFlux n r s t k a b) a :=
  d_component n r s t k (P := fun z => ha z b) (Q := fun z => ca z b)
    (ham_da a b) (wave_da a b) (ha_da a b) (ca_da a b)

theorem fluxY_deriv (n : ℕ) (r s t a b : ℝ) :
    HasDerivAt (fluxY n r s t a) (dyFlux n r s t a b) b :=
  (d_component n r s t 0 (P := hb a) (Q := cb a)
    (ham_db a b) (wave_db a b) (hb_db a b) (cb_db a b)).const_mul 3

theorem flux_formula (n : ℕ) (r s t k a b : ℝ) :
    dxFlux n r s t k a b + dyFlux n r s t a b =
    ham a b ^ n * (r * (((n:ℝ)+1) * ((wave a b - 3)^2 - 3 * ham a b^2) -
      4 * ham a b^2) + s * (9 + 6 * wave a b - 3 * wave a b ^ 2 + ham a b ^ 2) -
      (s * wave a b + t) * (4 * wave a b + (n:ℝ) * (4 * wave a b + 6)) +
      k * ((n:ℝ)+1) * ha a b) := by
  have hn : (n:ℝ) * ham a b ^ (n-1) * ham a b = (n:ℝ) * ham a b ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ, mul_assoc]
  have h1 : haa a b + 3 * hbb a b = -4 * ham a b := by unfold haa hbb ham; ring
  have h2 : caa a b + 3 * cbb a b = -4 * wave a b := by unfold caa cbb wave; ring
  unfold dxFlux dyFlux componentD
  linear_combination
    r * ((n:ℝ)+1) * ham a b ^ n * gram_hh a b +
    s * ham a b ^ n * gram_cc a b +
    (n:ℝ) * ham a b ^ (n-1) * (s * wave a b + t) * gram_hc a b +
    r * ham a b ^ (n+1) * h1 + ham a b ^ n * (s * wave a b + t) * h2 -
    (s * wave a b + t) * (4 * wave a b + 6) * hn

theorem moment_flux (n : ℕ) (a b : ℝ) :
    dxFlux n (4*n+7) (n+1) (-3*(5*n+6)/2) 0 a b +
    dyFlux n (4*n+7) (n+1) (-3*(5*n+6)/2) a b =
    9 * (3*(n:ℝ)+2) * (3*n+4) * ham a b ^ n -
    12 * ((n:ℝ)+2)^2 * ham a b ^ (n+2) := by
  rw [flux_formula]
  ring

theorem turn_flux (n : ℕ) (a b : ℝ) :
    dxFlux n 0 0 1 4 a b + dyFlux n 0 0 1 a b =
    12 * ((n:ℝ)+1) * (ham a b ^ n * -cos (2*a)) - 6 * n * ham a b ^ n := by
  rw [flux_formula]
  unfold wave ha
  rw [cos_two_mul]
  ring

end FloatingHexagon
