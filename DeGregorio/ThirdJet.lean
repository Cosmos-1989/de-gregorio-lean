module
public import DeGregorio.Evolution

/-! # The third spatial jet of the De Gregorio equation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Fourier

/-- An operation on a single time slice. -/
abbrev third (f : ℝ → ℝ) := deriv (deriv (deriv f))

theorem third_rhs {u w : ℝ → ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w) (x : ℝ) :
    third (rhs u w) x + u x * deriv (third w) x =
    w x * third (deriv u) x + 2 * deriv w x * third u x - 2 * deriv u x * third w x := by
  have d {g : ℝ → ℝ} (hg : SmoothDatum g) (y : ℝ) :=
    ((contDiff_infty_iff_deriv.mp hg.1).1 y).hasDerivAt
  have d₁ : deriv (rhs u w) = fun y => deriv (deriv u) y*w y - u y*deriv (deriv w) y := by
    funext y
    unfold rhs
    rw [(((d hu.derivative y).fun_mul (d hw y)).fun_sub
      ((d hu y).fun_mul (d hw.derivative y))).deriv]
    ring
  have d₂ : deriv (deriv (rhs u w)) = fun y =>
      (third u y*w y + deriv (deriv u) y*deriv w y) -
      (deriv u y*deriv (deriv w) y + u y*third w y) := by
    rw [d₁]
    funext y
    exact (((d hu.derivative.derivative y).fun_mul (d hw y)).fun_sub
      ((d hu y).fun_mul (d hw.derivative.derivative y))).deriv
  change deriv (deriv (deriv (rhs u w))) x + _ = _
  rw [d₂]
  have du := d hu x
  have du₁ := d hu.derivative x
  have du₂ := d hu.derivative.derivative x
  have du₃ := d hu.derivative.derivative.derivative x
  have dw := d hw x
  have dw₁ := d hw.derivative x
  have dw₂ := d hw.derivative.derivative x
  have dw₃ := d hw.derivative.derivative.derivative x
  unfold third
  rw [(((du₃.fun_mul dw).fun_add (du₂.fun_mul dw₁)).fun_sub
    ((du₁.fun_mul dw₂).fun_add (du.fun_mul dw₃))).deriv]
  ring

theorem third_hilbert {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g)
    (h : Hilbert f g) : Hilbert (third f) (third g) :=
  derivative_hilbert hf.derivative.derivative hg.derivative.derivative
    (derivative_hilbert hf.derivative hg.derivative (derivative_hilbert hf hg h))

theorem third_time {w : Field} (hw : Smooth w) (t : ℝ) :
    dt (fun s => third (w s)) t = third (dt w t) := by
  have h {f : Field} (hf : Smooth f) : dt (dx f) t = deriv (dt f t) :=
    funext (hf.mixed t)
  change dt (dx (dx (dx w))) t = _
  rw [h hw.space_smooth.space_smooth, h hw.space_smooth, h hw]

end DeGregorio.Sobolev
