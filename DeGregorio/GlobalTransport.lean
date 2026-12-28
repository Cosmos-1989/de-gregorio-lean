module
public import DeGregorio.GlobalMotion
public import DeGregorio.Main

/-! # Mean and transport identities for the global solution in both time directions -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Characteristics


namespace Solution

variable {f : ℝ → ℝ} {w u X : Field} (h : Solution f w u) (m : Motion u X)
include h

theorem mean_all (t : ℝ) : Fourier.mean (w t) = Fourier.mean f := by
  have hd (s : ℝ) := (h.evolvesAt s).mean_deriv
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rwa [h.initial] at he

include m

theorem jacobian_all (t a : ℝ) :
    dx X t a = exp (∫ s in (0:ℝ)..t, dx u s (X s a)) := by
  have hx := m.smooth h.velocity
  have hc : Continuous (fun s => dx u s (X s a)) :=
    (ContDiff.continuous h.velocity.space_smooth).comp (continuous_id.prodMk (hx.time a).continuous)
  have hd := integrating (f:=fun s => dx X s a) hc
    (fun s => Flow.jacobian_deriv hx h.velocity s a (fun b => (m.equation s b).deriv)) t
  have hz : dx X 0 a = 1 := by
    rw [dx,show X 0 = fun x => x from funext m.initial]
    exact (hasDerivAt_id' a).deriv
  rwa [hz,one_mul] at hd

theorem value_all (t a : ℝ) : w t (X t a) = f a * dx X t a := by
  have hx := m.smooth h.velocity
  have hc : Continuous (fun s => dx u s (X s a)) :=
    (ContDiff.continuous h.velocity.space_smooth).comp (continuous_id.prodMk (hx.time a).continuous)
  have hd := integrating (f:=fun s => w s (X s a)) hc (fun s => by
    have hr := h.vorticity.particle (m.equation s a)
    rw [h.equation] at hr
    exact hr) t
  rwa [m.initial,h.initial,← h.jacobian_all m] at hd

theorem zero_all (t a : ℝ) : w t (X t a) = 0 ↔ f a = 0 := by
  rw [h.value_all m,h.jacobian_all m,mul_eq_zero,or_iff_left (exp_pos _).ne']

theorem slope_all (t a : ℝ) (ha : f a = 0) : dx w t (X t a) = deriv f a := by
  have hd (s : ℝ) : HasDerivAt (fun r => dx w r (X r a)) 0 s := by
    have hh := h.vorticity.space_smooth.particle (m.equation s a)
    rw [h.transport_slope,(h.zero_all m s a).mpr ha,zero_mul] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [m.initial,dx,h.initial] using he

end Solution
end DeGregorio
