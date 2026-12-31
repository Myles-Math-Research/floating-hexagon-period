import Orbit

/-!
# Global existence and a single labelled orbit at every regular positive level

We solve the original system on arbitrarily large compact time intervals,
glue by uniqueness, and keep the trajectory inside the positive triangle
by conservation. All solutions at the same level visit the left turning point.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology NNReal
namespace FloatingHexagon

def akzField (_ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (vx z.1 z.2, vy z.1 z.2)

theorem akzField_bound (t : ℝ) (z : ℝ × ℝ) : ‖akzField t z‖ ≤ 2 := by
  rw [akzField, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  have hb (u v : ℝ) : |cos u - cos v| ≤ 2 := by
    exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos u, Real.cos_le_one v],
      by linarith [Real.neg_one_le_cos v, Real.cos_le_one u]⟩
  exact max_le (hb _ _) (hb _ _)

theorem akz_box (z : ℝ × ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ f : ℝ → ℝ × ℝ, f 0 = z ∧
      ∀ t ∈ Ioo (-R) R, HasDerivAt f (akzField t (f t)) t := by
  let t₀ : Icc (-R) R := ⟨0, ⟨by linarith, hR.le⟩⟩
  let B : ℝ≥0 := ⟨2 * R, by linarith⟩
  obtain ⟨K, hK⟩ := flow_lipschitz
  have hpl : IsPicardLindelof akzField t₀ z B 0 2 K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro t _ x _
      simpa using akzField_bound t x
    · change (↑(2 : ℝ≥0) : ℝ) * max (R - 0) (0 - -R) ≤ 2 * R - ↑(0 : ℝ≥0)
      simp
  obtain ⟨f, hf, hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f, hf, fun t ht =>
    (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

theorem akz_global (z : ℝ × ℝ) :
    ∃ f : ℝ → ℝ × ℝ, f 0 = z ∧ ∀ t, HasDerivAt f (akzField t (f t)) t := by
  let R (r : ℝ) := |r| + 1
  have hR (r : ℝ) : 0 < R r := by unfold R; linarith [abs_nonneg r]
  have hex (r : ℝ) := akz_box z (R r) (hR r)
  choose f hf hd using hex
  let g (t : ℝ) := f t t
  obtain ⟨K, hK⟩ := flow_lipschitz
  have glue (r t : ℝ) (ht : t ∈ Ioo (-(R r)) (R r)) : g t = f r t := by
    let m := min (R t) (R r)
    have hm : 0 < m := lt_min (hR t) (hR r)
    have htmem : t ∈ Ioo (-m) m := abs_lt.mp
      (lt_min (by unfold R; linarith) (abs_lt.mpr ht))
    have sub₁ : Ioo (-m) m ⊆ Ioo (-(R t)) (R t) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have sub₂ : Ioo (-m) m ⊆ Ioo (-(R r)) (R r) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact ODE_solution_unique_of_mem_Ioo (K := K) (v := akzField) (s := fun _ => univ)
      (f := f t) (g := f r) (fun _ _ => hK.lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-m) m from ⟨by linarith, hm⟩)
      (fun u hu => ⟨hd t u (sub₁ hu), mem_univ _⟩)
      (fun u hu => ⟨hd r u (sub₂ hu), mem_univ _⟩)
      ((hf t).trans (hf r).symm) htmem
  refine ⟨g, hf 0, ?_⟩
  intro t
  have ht : t ∈ Ioo (-(R t)) (R t) := abs_lt.mp (by unfold R; linarith)
  have he : g =ᶠ[𝓝 t] f t :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun u hu => glue t u hu)
  exact (hd t t ht).congr_of_eventuallyEq he

/-- A global solution at energy h on the open triangle. -/
structure PositiveOrbit (h : ℝ) (x y : ℝ → ℝ) : Prop where
  level : h ∈ Ioo 0 topEnergy
  inside : ∀ t, 0 < x t ∧ 0 < y t ∧ x t + y t < 2 * π
  dx : ∀ t, HasDerivAt x (vx (x t) (y t)) t
  dy : ∀ t, HasDerivAt y (vy (x t) (y t)) t
  value : ∀ t, energy (x t) (y t) = h

theorem positive_orbit_exists {h u v : ℝ} (hh : h ∈ Ioo 0 topEnergy)
    (hr : 0 < u ∧ 0 < v ∧ u + v < 2 * π) (he : energy u v = h) :
    ∃ x y : ℝ → ℝ, PositiveOrbit h x y ∧ x 0 = u ∧ y 0 = v := by
  obtain ⟨f, hf, hd⟩ := akz_global (u, v)
  let x (t : ℝ) := (f t).1
  let y (t : ℝ) := (f t).2
  have h₁ : x 0 = u := congrArg Prod.fst hf
  have h₂ : y 0 = v := congrArg Prod.snd hf
  have dx (t : ℝ) : HasDerivAt x (vx (x t) (y t)) t := by
    have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t (hd t)
    exact ht
  have dy (t : ℝ) : HasDerivAt y (vy (x t) (y t)) t := by
    have ht := (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t (hd t)
    exact ht
  have hv (t : ℝ) : energy (x t) (y t) = h := by
    rw [flow_energy_at dx dy t, h₁, h₂, he]
  have hcx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have hcy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (dy t).continuousAt)
  refine ⟨x, y, ⟨hh, ?_, dx, dy, hv⟩, h₁, h₂⟩
  intro t
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hbad
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hcx
      (show (0 : ℝ) ∈ Icc (x t) (x 0) from ⟨hbad, by rw [h₁]; exact hr.1.le⟩)
    exact hh.1.ne (by simpa [energy, hs] using hv s)
  · by_contra! hbad
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hcy
      (show (0 : ℝ) ∈ Icc (y t) (y 0) from ⟨hbad, by rw [h₂]; exact hr.2.1.le⟩)
    exact hh.1.ne (by simpa [energy, hs] using hv s)
  · by_contra! hbad
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t (hcx.add hcy)
      (show 2 * π ∈ Icc (x 0 + y 0) (x t + y t) from
        ⟨by rw [h₁, h₂]; exact hr.2.2.le, hbad⟩)
    change x s + y s = 2 * π at hs
    have hval := hv s
    rw [energy, hs, Real.sin_two_pi, show y s = 2 * π - x s by linarith,
      Real.sin_two_pi_sub] at hval
    exact hh.1.ne (by linarith)

namespace PositiveOrbit
variable {h : ℝ} {x y : ℝ → ℝ} (γ : PositiveOrbit h x y)
include γ

theorem visit_left (hpos : 0 < period h) {l r : ℝ}
    (hl : l ∈ Icc 0 apex) (hr : r ∈ Icc apex π)
    (hel : roof l = h) (her : roof r = h) :
    ∃ s, x s = l ∧ y s = l := by
  have c := orbit_chart_of_flow γ.level γ.inside γ.dx γ.dy γ.value
  obtain ⟨s, _, hs⟩ := c.future_zero hpos 0
  rcases c.root_choice hl hr hel her hs with hsl | hsr
  · exact ⟨s, by linarith, by linarith⟩
  obtain ⟨t, hst, ht, hn⟩ := c.next_zero hpos hs
  rcases c.root_choice hl hr hel her ht with htl | htr
  · exact ⟨t, by linarith, by linarith⟩
  exact (hst.ne (c.injective_branch hn ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩
    (hsr.trans htr.symm))).elim

/-- Uniqueness of the trajectory up to a time translation. -/
theorem same_trace {x' y' : ℝ → ℝ} (γ' : PositiveOrbit h x' y') (hpos : 0 < period h) :
    ∃ d : ℝ, ∀ t, x (t + d) = x' t ∧ y (t + d) = y' t := by
  obtain ⟨l, r, h₁, h₂, h₃, h₄, hel, her, _⟩ := turning_points γ.level
  obtain ⟨s, hs₁, hs₂⟩ := γ.visit_left hpos ⟨h₁.le, h₂.le⟩ ⟨h₃.le, h₄.le⟩ hel her
  obtain ⟨u, hu₁, hu₂⟩ := γ'.visit_left hpos ⟨h₁.le, h₂.le⟩ ⟨h₃.le, h₄.le⟩ hel her
  let d := s - u
  have ha : u + d = s := by unfold d; ring
  obtain ⟨K, hK⟩ := flow_lipschitz
  have hd (t : ℝ) : HasDerivAt (fun z => (x (z + d), y (z + d)))
      (akzField t (x (t + d), y (t + d))) t := by
    simpa only [Function.comp_def, one_smul, akzField] using
      ((γ.dx (t + d)).prodMk (γ.dy (t + d))).scomp t ((hasDerivAt_id' t).add_const d)
  have he : (fun z => (x (z + d), y (z + d))) = (fun z => (x' z, y' z)) :=
    ODE_solution_unique_univ (s := fun _ => univ) (t₀ := u) (v := akzField) (K := K)
      (fun _ => hK.lipschitzOnWith)
      (fun t => ⟨hd t, mem_univ _⟩)
      (fun t => ⟨(γ'.dx t).prodMk (γ'.dy t), mem_univ _⟩)
      (by simp [ha, hs₁, hs₂, hu₁, hu₂])
  exact ⟨d, fun t => Prod.mk.inj (congrFun he t)⟩

end PositiveOrbit

/-- The entire positive level is a single orbit, with the stated least period
and with the stated signed turn of the first labelled side. -/
theorem one_orbit_per_level (shape : PeriodShape period topEnergy criticalPeriod)
    (h : ℝ) (hh : h ∈ Ioo 0 topEnergy) :
    ∃ x y : ℝ → ℝ, PositiveOrbit h x y ∧
      (∀ u v, (0 < u ∧ 0 < v ∧ u + v < 2 * π ∧ energy u v = h) ↔
        ∃ t, x t = u ∧ y t = v) ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t => (x t, y t)) p} (period h) ∧
      edgeTurn h = ∫ t in 0..period h, -cos (x t + y t) := by
  obtain ⟨l, _, hl, hl', _, _, hel, _, _⟩ := turning_points hh
  have hr : 0 < l ∧ 0 < l ∧ l + l < 2 * π := ⟨hl, hl, by linarith [apex_lt]⟩
  have hv : energy l l = h := by
    rw [← hel, energy, Real.sin_add, roof]
    ring
  obtain ⟨x, y, γ, _, _⟩ := positive_orbit_exists hh hr hv
  have hp : 0 < period h := by
    have hb := (shape.bounds h hh).1
    unfold criticalPeriod at hb
    linarith [Real.pi_pos]
  refine ⟨x, y, γ, ?_, orbit_quadrature hh hp γ.inside γ.dx γ.dy γ.value⟩
  intro u v
  constructor
  · rintro ⟨hu, hv', hsum, he⟩
    obtain ⟨x', y', γ', hx', hy'⟩ := positive_orbit_exists hh ⟨hu, hv', hsum⟩ he
    obtain ⟨d, hd⟩ := γ.same_trace γ' hp
    exact ⟨0 + d, (hd 0).1.trans hx', (hd 0).2.trans hy'⟩
  · rintro ⟨t, rfl, rfl⟩
    obtain ⟨hx, hy, hs⟩ := γ.inside t
    exact ⟨hx, hy, hs, γ.value t⟩

end FloatingHexagon
