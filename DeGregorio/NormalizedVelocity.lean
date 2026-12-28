module
public import DeGregorio.HilbertSmooth

/-! # Recovering the normalized velocity from the vorticity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Operators
open Line Fourier

open scoped ContDiff

/-- Primitive based at zero. Subtracting its mean gives the velocity. -/
def raw (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, periodicH f y

def velocity (f : ℝ → ℝ) (x : ℝ) :=
  raw f x - (2*π)⁻¹ * ∫ y in (0:ℝ)..2*π, raw f y

variable {f : ℝ → ℝ} (h : SmoothDatum f)
include h

theorem raw_deriv (x : ℝ) : HasDerivAt (raw f) (periodicH f x) x := by
  have c := (realizes h).1
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem velocity_deriv (x : ℝ) : HasDerivAt (velocity f) (periodicH f x) x :=
  (raw_deriv h x).sub_const _

theorem derivative : deriv (velocity f) = periodicH f :=
  funext fun x => (velocity_deriv h x).deriv

theorem strain_zero : (∫ y in (0:ℝ)..2*π, periodicH f y) = 0 := by
  have e := (realizes h).2.2 0
  rw [Fourier.zero,show hilbertSymbol 0 = 0 by simp [hilbertSymbol],zero_mul,
    Complex.ofReal_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem velocity_periodic : Function.Periodic (velocity f) (2*π) := by
  obtain ⟨hc,hp,_⟩ := realizes h
  intro x
  unfold velocity raw
  rw [hp.intervalIntegral_add_eq_add 0 x (fun a b => hc.intervalIntegrable a b),
    zero_add,strain_zero h,add_zero]

theorem normalized : (∫ y in (0:ℝ)..2*π, velocity f y) = 0 := by
  have c : Continuous (raw f) := continuous_iff_continuousAt.mpr fun x =>
    (raw_deriv h x).continuousAt
  unfold velocity
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_inv_cancel_left₀ two_pi_pos.ne',
    sub_self]

/-- No time hypothesis on a competing velocity is needed. -/
theorem identify_velocity {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hc : Continuous (deriv u)) (hp : Function.Periodic u (2*π))
    (hm : (∫ x in (0:ℝ)..2*π, u x) = 0) (hq : Hilbert f (deriv u)) : u = velocity f := by
  obtain ⟨_,ht⟩ := Flux.test_of_smooth h
  have e := ht.identify hc (periodic_deriv hp) hq
  have d (x : ℝ) : HasDerivAt (fun y => u y - velocity f y) 0 x := by
    have hd := (hu x).hasDerivAt.fun_sub (velocity_deriv h x)
    rwa [e,sub_self] at hd
  have he (x : ℝ) := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) x 0
  have c : Continuous (velocity f) := continuous_iff_continuousAt.mpr fun x =>
    (velocity_deriv h x).continuousAt
  have ez : (∫ x in (0:ℝ)..2*π, u x - velocity f x) = 0 := by
    rw [intervalIntegral.integral_sub (hu.continuous.intervalIntegrable _ _)
      (c.intervalIntegrable _ _),hm,normalized h,sub_self]
  rw [funext he,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at ez
  exact funext fun x => sub_eq_zero.mp ((he x).trans
    ((mul_eq_zero.mp ez).resolve_left two_pi_pos.ne'))

end DeGregorio.Operators
