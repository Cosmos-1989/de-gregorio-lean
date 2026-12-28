module
public import DeGregorio.NormalizedVelocity

/-! # Automatic time regularity in the mean-zero gauge -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Operators
open Line Fourier

open scoped ContDiff

def flowVelocity (w : Field) : Field := fun t => velocity (w t)

variable {w : Field} (h : Smooth w) (p : Periodic w)
include h p

theorem smooth_raw : Smooth (fun t => raw (w t)) := by
  let g := fun a : (ℝ × ℝ) × ℝ => (a.1.1,a.1.2*a.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hc := ContDiff.comp (g:=Function.uncurry (strain w)) (smooth_strain h p) hg
  have he : Function.uncurry (fun t => raw (w t)) =
      fun a : ℝ × ℝ => a.2 * ∫ r in (0:ℝ)..1, strain w a.1 (a.2*r) := by
    funext a
    change (∫ r in (0:ℝ)..a.2, strain w a.1 r) = a.2 • ∫ r in (0:ℝ)..1, strain w a.1 (a.2*r)
    rw [intervalIntegral.smul_integral_comp_mul_left (strain w a.1) a.2,mul_zero,mul_one]
  unfold Smooth
  rw [he]
  exact contDiff_snd.mul (hc.parametric_intervalIntegral (μ:=volume) (a:=0) (b:=1))

theorem smooth_velocity : Smooth (flowVelocity w) := by
  have hr : ContDiff ℝ ∞ (Function.uncurry (fun t => raw (w t))) := smooth_raw h p
  have hi : ContDiff ℝ ∞ (fun t => ∫ y in (0:ℝ)..2*π, raw (w t) y) :=
    hr.parametric_intervalIntegral
  exact hr.sub (contDiff_const.mul (hi.comp contDiff_fst))

theorem recover {u : Field} (hu : ∀ t, Differentiable ℝ (u t))
    (hc : ∀ t, Continuous (deriv (u t))) (hp : Periodic u)
    (hm : ∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) (hq : ∀ t, Hilbert (w t) (dx u t)) :
    u = flowVelocity w :=
  funext fun t => identify_velocity ⟨h.space t,p t⟩ (hu t) (hc t) (hp t) (hm t) (hq t)

theorem strain_eq : dx (flowVelocity w) = strain w :=
  funext fun t => derivative (f:=w t) ⟨h.space t,p t⟩

end DeGregorio.Operators
namespace DeGregorio
open Operators

variable {f : ℝ → ℝ} {w u : Field}

/-- Recover the velocity of a classical solution from its vorticity. -/
theorem Solution.recover (h : Solution f w u) : u = flowVelocity w :=
  Operators.recover h.vorticity h.w_periodic
    (fun t => (contDiff_infty_iff_deriv.mp (h.velocity.space t)).1)
    (fun t => (h.velocity.space_smooth.space t).continuous)
    h.u_periodic h.normalized h.strain

/-- Competitors only need spatially continuously differentiable velocities.
All time derivatives follow from the Fourier constraint and normalization. -/
theorem solution_of_slices (hw : Smooth w) (pw : Periodic w) (hi : w 0 = f)
    (hu : ∀ t, Differentiable ℝ (u t)) (hc : ∀ t, Continuous (deriv (u t))) (pu : Periodic u)
    (hm : ∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) (hq : ∀ t, Hilbert (w t) (dx u t))
    (he : ∀ t x, material u w t x = dx u t x * w t x) : Solution f w u :=
  ⟨hw,by rw [recover hw pw hu hc pu hm hq]; exact smooth_velocity hw pw,
    pw,pu,hi,hm,hq,he⟩

/-- The scalar equation needs no velocity-regularity clause. -/
theorem solution_iff_scalar : Solution f w (flowVelocity w) ↔
    Smooth w ∧ Periodic w ∧ w 0 = f ∧
    ∀ t x, material (flowVelocity w) w t x = strain w t x * w t x := by
  constructor
  · intro h
    exact ⟨h.vorticity,h.w_periodic,h.initial,by
      rw [← strain_eq h.vorticity h.w_periodic]; exact h.equation⟩
  rintro ⟨hw,pw,hi,he⟩
  have hs (t : ℝ) : SmoothDatum (w t) := ⟨hw.space t,pw t⟩
  refine ⟨hw,smooth_velocity hw pw,pw,fun t => velocity_periodic (hs t),hi,
    fun t => normalized (hs t),?_,?_⟩
  · rw [strain_eq hw pw]
    exact fun t => (slice hw pw t).2.2
  rw [strain_eq hw pw]
  exact he

end DeGregorio
