module
public import DeGregorio.Lagrangian

/-!
# Spatial differentiation of the strain law

The commutator cancels the quadratic strain at the first derivative.
The second derivative gives a local expression for Λ along a trajectory.
In particular its time continuity follows from the smooth fields alone.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio

theorem Smooth.material {f u : Field} (hf : Smooth f) (hu : Smooth u) :
    Smooth (DeGregorio.material u f) :=
  ContDiff.add hf.time_smooth (ContDiff.mul hu hf.space_smooth)

theorem Smooth.along {f X : Field} (hf : Smooth f) (hX : Smooth X) (α : ℝ) :
    Continuous (Flow.along X f α) :=
  (ContDiff.continuous hf).comp (continuous_id.prodMk (hX.time α).continuous)

namespace EvolvesAt
variable {w u : Field} {t : ℝ} (h : EvolvesAt w u t)
include h

theorem dp (x : ℝ) : HasDerivAt (Pressure.P (u t)) (deriv (Pressure.P (u t)) x) x := by
  unfold Pressure.P
  have hr := Pressure.phases h.u_data
  rw [hr.tails]
  exact (hr.first x).differentiableAt.hasDerivAt

theorem ddp (x : ℝ) :
    HasDerivAt (deriv (Pressure.P (u t))) (deriv (deriv (Pressure.P (u t))) x) x := by
  unfold Pressure.P
  have hr := Pressure.phases h.u_data
  rw [hr.tails]
  exact (hr.second x).differentiableAt.hasDerivAt

theorem strain_gradient (x : ℝ) :
    material u (dx (dx u)) t x = -deriv (Pressure.P (u t)) x - w t x * dx w t x := by
  have he : (fun z => (dx u t z ^ 2 - w t z ^ 2 + Fourier.mean (w t) ^ 2) / 2 -
      Pressure.P (u t) z) = material u (dx u) t := (funext h.strain_law).symm
  have hd := ((((((h.hu.space_smooth.space_deriv t x).fun_pow 2).fun_sub
    ((h.hw.space_deriv t x).fun_pow 2)).add_const (Fourier.mean (w t) ^ 2)).div_const 2).fun_sub
    (h.dp x)).deriv
  rw [he] at hd
  change dx (material u (dx u)) t x = _ at hd
  rw [h.hu.space_smooth.commute h.hu] at hd
  norm_num at hd
  linarith only [hd]

theorem strain_second (x : ℝ) :
    material u (dx (dx (dx u))) t x + dx u t x * dx (dx (dx u)) t x =
      -deriv (deriv (Pressure.P (u t))) x - dx w t x ^ 2 - w t x * dx (dx w) t x := by
  have hd := ((h.ddp x).fun_neg.fun_sub ((h.hw.space_deriv t x).fun_mul
    (h.hw.space_smooth.space_deriv t x))).deriv
  rw [← show material u (dx (dx u)) t = fun y =>
    -deriv (Pressure.P (u t)) y - w t y * dx w t y from funext h.strain_gradient] at hd
  change dx (material u (dx (dx u))) t x = _ at hd
  rw [h.hu.space_smooth.space_smooth.commute h.hu] at hd
  rw [hd]
  ring

theorem curvature_eq (x : ℝ) :
    Pressure.Λ (u t) (w t) x =
      -material u (dx (dx (dx u))) t x - dx u t x * dx (dx (dx u)) t x -
      dx w t x ^ 2 - w t x * dx (dx w) t x + (dx (dx u) t x ^ 2 + dx w t x ^ 2) / 2 := by
  change deriv (deriv (Pressure.P (u t))) x + (dx (dx u) t x ^ 2 + dx w t x ^ 2) / 2 = _
  linarith only [h.strain_second x]

end EvolvesAt

namespace Flow
theorem curvature_continuous {w u X : Field} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc 0 T, FlowAt w u X s) (α : ℝ) :
    ContinuousOn (fun s => Pressure.Λ (u s) (w s) (X s α)) (Icc 0 T) := by
  have h₀ := h 0 (left_mem_Icc.mpr hT)
  have cu := h₀.hu.space_smooth
  have ca := cu.space_smooth
  have cq := ca.space_smooth
  have cb := h₀.hw.space_smooth
  have cx := h₀.smooth
  have c₁ := ((cq.material h₀.hu).along cx α).neg.sub ((cu.along cx α).mul (cq.along cx α))
  have c₂ := (c₁.sub ((cb.along cx α).pow 2)).sub
    ((h₀.hw.along cx α).mul (cb.space_smooth.along cx α))
  have c₃ := (((ca.along cx α).pow 2).add ((cb.along cx α).pow 2)).div_const 2
  exact (c₂.add c₃).continuousOn.congr fun s hs => (h s hs).curvature_eq _
end Flow
end DeGregorio
