import GlobalOrbit

/-!
# The AKZ half-sum has the labelled least period

On each regular positive level, a period of the projected coordinate also
preserves its derivative. Energy recovers the absolute half-difference and
the derivative recovers its sign, including at the two turning points.
-/

noncomputable section
open Set Real
namespace FloatingHexagon

theorem OrbitChart.projected_return {h R : ℝ} {a b : ℝ → ℝ} (γ : OrbitChart h a b)
    (hp : Function.Periodic a R) : Function.Periodic b R := by
  intro t
  have he := (γ.value (t + R)).trans (γ.value t).symm
  rw [hp t, ham, ham] at he
  have ha := γ.rangeA t
  have hs := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hc : cos (b (t + R)) = cos (b t) :=
    sub_left_inj.mp (mul_left_cancel₀ (mul_pos (show (0 : ℝ) < 2 by norm_num) hs).ne' he)
  have hmem (s : ℝ) : |b s| ∈ Icc 0 π :=
    ⟨abs_nonneg _, (abs_lt.mpr (γ.rangeB s)).le.trans (γ.rangeA s).2.le⟩
  have hab : |b (t + R)| = |b t| := Real.strictAntiOn_cos.injOn
    (hmem (t + R)) (hmem t) (by rwa [Real.cos_abs, Real.cos_abs])
  rcases abs_eq_abs.mp hab with heq | heq
  · exact heq
  · have hd : HasDerivAt (fun s => a (s + R)) (-sin (a (t + R)) * sin (b (t + R))) t := by
      simpa only [Function.comp_def, mul_one] using
        (γ.da (t + R)).comp t ((hasDerivAt_id' t).add_const R)
    rw [hp.funext, hp t, heq, Real.sin_neg] at hd
    have hzero : b t = 0 := by
      by_contra hn
      apply (γ.regular hn).1
      rw [(γ.da t).deriv]
      linarith [hd.unique (γ.da t)]
    linarith

/-- Equality of the entire period sets, in both time directions. -/
theorem PositiveOrbit.projected_period_iff {h R : ℝ} {x y : ℝ → ℝ}
    (γ : PositiveOrbit h x y) :
    Function.Periodic (fun t => (x t + y t) / 2) R ↔
      Function.Periodic (fun t => (x t, y t)) R := by
  constructor
  · intro hp t
    have c := orbit_chart_of_flow γ.level γ.inside γ.dx γ.dy γ.value
    have ha := hp t
    have hb := c.projected_return hp t
    exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
  · intro hp
    exact hp.comp (fun z => (z.1 + z.2) / 2)

/-- The least positive period in the scalar coordinate of AKZ (2.12). -/
theorem least_projected_period {h : ℝ} {x y : ℝ → ℝ}
    (γ : PositiveOrbit h x y) (shape : PeriodShape period topEnergy criticalPeriod) :
    IsLeast {R : ℝ | 0 < R ∧ Function.Periodic (fun t => (x t + y t) / 2) R}
      (period h) := by
  have hp : 0 < period h := by
    have hb := (shape.bounds h γ.level).1
    unfold criticalPeriod at hb
    linarith [Real.pi_pos]
  have hleast := (orbit_quadrature γ.level hp γ.inside γ.dx γ.dy γ.value).1
  refine ⟨⟨hp, γ.projected_period_iff.mpr hleast.1.2⟩, ?_⟩
  intro R hR
  exact hleast.2 ⟨hR.1, γ.projected_period_iff.mp hR.2⟩

end FloatingHexagon
