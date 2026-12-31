import Boundary

/-!
# Removing corners

The data use the usual left and right tangent lifts of a convex boundary.
The argument differentiates the squared chord length on each side. A jump
in the tangent angle would force opposite changes in the projections of
the endpoint velocities onto the same chord.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace FloatingHexagon

/-- One-sided arclength data with every intervening tangent supporting the curve. -/
structure ConvexSixthChord (P : ℝ) (X Y L R : ℝ → ℝ) : Prop where
  pos : 0 < P
  closedX : Function.Periodic X P
  closedY : Function.Periodic Y P
  left : ∀ t, ContinuousWithinAt L (Iic t) t
  right : ∀ t, ContinuousWithinAt R (Ici t) t
  mono : Monotone L
  ordered : ∀ t, L t ≤ R t
  winding : ∀ t, L (t + P) = L t + 2 * π
  leftX : ∀ t, HasDerivWithinAt X (cos (L t)) (Iic t) t
  leftY : ∀ t, HasDerivWithinAt Y (sin (L t)) (Iic t) t
  rightX : ∀ t, HasDerivWithinAt X (cos (R t)) (Ici t) t
  rightY : ∀ t, HasDerivWithinAt Y (sin (R t)) (Ici t) t
  support : ∀ t, ∀ a ∈ Icc (L t) (R t), ∀ s,
    0 ≤ cos a * (Y s - Y t) - sin a * (X s - X t)
  length : ∀ t, (X (t + P / 6) - X t)^2 + (Y (t + P / 6) - Y t)^2 = 4

private def proj (A B u : ℝ) := A * cos u + B * sin u

private theorem proj_deriv (A B u : ℝ) :
    HasDerivAt (proj A B) (B * cos u - A * sin u) u := by
  convert! ((Real.hasDerivAt_cos u).const_mul A).fun_add
    ((Real.hasDerivAt_sin u).const_mul B) using 1
  ring

private theorem proj_mono {A B l r : ℝ}
    (hs : ∀ u ∈ Icc l r, 0 ≤ B * cos u - A * sin u) :
    MonotoneOn (proj A B) (Icc l r) := by
  have hd : Differentiable ℝ (proj A B) := fun t => (proj_deriv A B t).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
  intro t ht
  rw [(proj_deriv _ _ _).deriv]
  exact hs t (interior_subset ht)

/-- A constant projection on a nonempty open angular interval would have
both its first and second derivatives zero. This forces the chord to vanish. -/
private theorem proj_rigid {A B l r : ℝ} (hlen : A^2 + B^2 = 4)
    (hm : MonotoneOn (proj A B) (Icc l r)) (hl : l ≤ r)
    (he : proj A B r ≤ proj A B l) : l = r := by
  refine hl.eq_or_lt.resolve_right ?_
  intro hlt
  have hc (u : ℝ) (hu : u ∈ Ioo l r) : proj A B u = proj A B l := by
    have hu' := Ioo_subset_Icc_self hu
    exact le_antisymm ((hm hu' ⟨hl, le_rfl⟩ hu.2.le).trans he)
      (hm ⟨le_rfl, hl⟩ hu' hu.1.le)
  have hz (u : ℝ) (hu : u ∈ Ioo l r) : B * cos u - A * sin u = 0 :=
    (proj_deriv A B u).unique ((hasDerivAt_const u (proj A B l)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hc))
  obtain ⟨u, hu⟩ := exists_between hlt
  have h₁ := hz u hu
  have hd : HasDerivAt (fun t => B * cos t - A * sin t) 0 u :=
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hz)
  have h₂ := (((Real.hasDerivAt_cos u).const_mul B).fun_sub
    ((Real.hasDerivAt_sin u).const_mul A)).unique hd
  have hsq : (B * cos u - A * sin u)^2 + (B * -sin u - A * cos u)^2 = 4 := by
    linear_combination hlen + (A^2 + B^2) * Real.sin_sq_add_cos_sq u
  rw [h₁, h₂] at hsq
  norm_num at hsq

private theorem one_side {X Y τ : ℝ → ℝ} {d : ℝ} (S : ℝ → Set ℝ)
    (hs : ∀ t, UniqueDiffWithinAt ℝ (S t) t)
    (hm : ∀ t, MapsTo (fun s => s + d) (S t) (S (t + d)))
    (hx : ∀ t, HasDerivWithinAt X (cos (τ t)) (S t) t)
    (hy : ∀ t, HasDerivWithinAt Y (sin (τ t)) (S t) t)
    (hlen : ∀ t, (X (t + d) - X t)^2 + (Y (t + d) - Y t)^2 = 4)
    (t : ℝ) : proj (X (t + d) - X t) (Y (t + d) - Y t) (τ t) =
      proj (X (t + d) - X t) (Y (t + d) - Y t) (τ (t + d)) := by
  have sh (f : ℝ → ℝ) (q : ℝ) (hf : HasDerivWithinAt f q (S (t + d)) (t + d)) :
      HasDerivWithinAt (fun s => f (s + d)) q (S t) t := by
    have h := hf.comp t ((hasDerivAt_id' t).add_const d).hasDerivWithinAt (hm t)
    rw [mul_one] at h
    exact h
  have dx := (sh X _ (hx (t + d))).fun_sub (hx t)
  have dy := (sh Y _ (hy (t + d))).fun_sub (hy t)
  have hv := (dx.fun_mul dx).fun_add (dy.fun_mul dy)
  have he : (fun s => (X (s + d) - X s) * (X (s + d) - X s) +
      (Y (s + d) - Y s) * (Y (s + d) - Y s)) = fun _ => (4 : ℝ) := by
    funext s
    simpa only [pow_two] using hlen s
  rw [he] at hv
  have hd := (hv.derivWithin (hs t)).symm.trans
    ((hasDerivAt_const t (4 : ℝ)).hasDerivWithinAt.derivWithin (hs t))
  unfold proj
  linarith

namespace ConvexSixthChord
variable {P : ℝ} {X Y L R : ℝ → ℝ} (c : ConvexSixthChord P X Y L R)
include c

/-- A jump of either tangent is incompatible with the moving chord. -/
theorem no_corner (t : ℝ) : L t = R t := by
  let d := P / 6
  let A := X (t + d) - X t
  let B := Y (t + d) - Y t
  have h₁ : proj A B (L t) = proj A B (L (t + d)) :=
    one_side (d := d) Iic uniqueDiffWithinAt_Iic
      (fun s u hu => add_le_add_left (show u ≤ s from hu) d) c.leftX c.leftY c.length t
  have h₂ : proj A B (R t) = proj A B (R (t + d)) :=
    one_side (d := d) Ici uniqueDiffWithinAt_Ici
      (fun s u hu => add_le_add_left (show s ≤ u from hu) d) c.rightX c.rightY c.length t
  have hm : MonotoneOn (proj A B) (Icc (L t) (R t)) := by
    apply proj_mono
    intro u hu
    unfold A B
    linarith [c.support t u hu (t + d)]
  have hm' : MonotoneOn (proj (-A) (-B)) (Icc (L (t + d)) (R (t + d))) := by
    apply proj_mono
    intro u hu
    unfold A B
    linarith [c.support (t + d) u hu t]
  apply proj_rigid (A := A) (B := B) (c.length t) hm (c.ordered t)
  rw [h₁, h₂]
  have ho := c.ordered (t + d)
  have h := hm' ⟨le_rfl, ho⟩ ⟨ho, le_rfl⟩ ho
  unfold proj at h ⊢
  linarith

theorem smooth_data : SixthChord P X Y L := by
  have e : R = L := funext (fun t => (c.no_corner t).symm)
  refine ⟨c.pos, c.closedX, c.closedY, ?_, c.mono, c.winding, ?_, ?_, c.length⟩
  · refine continuous_iff_continuousAt.mpr ?_
    intro t
    have h := c.right t
    rw [e] at h
    have hh := (c.left t).union h
    rw [Iic_union_Ici, continuousWithinAt_univ] at hh
    exact hh
  · intro t
    have h := c.rightX t
    rw [e] at h
    have hh := (c.leftX t).union h
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
    exact hh
  · intro t
    have h := c.rightY t
    rw [e] at h
    have hh := (c.leftY t).union h
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
    exact hh

end ConvexSixthChord

theorem circle_of_convex_chord {P : ℝ} {X Y L R : ℝ → ℝ}
    (c : ConvexSixthChord P X Y L R) (shape : PeriodShape period topEnergy criticalPeriod)
    (hc : ContinuousOn period (Ioc 0 topEnergy)) (hphase : TurnClaim) :
    ∃ a b δ : ℝ, ∀ t : ℝ, X t = a + 2 * sin (t / 2 + δ) ∧
      Y t = b - 2 * cos (t / 2 + δ) :=
  circle_of_constant_chord c.smooth_data shape hc hphase

end FloatingHexagon
