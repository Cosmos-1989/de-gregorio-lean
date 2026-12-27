module
public import DeGregorio.EnergyRate

/-! # The divergence correction in a periodic energy pairing -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Energy

open scoped ContDiff

/-- A general majorant for a time derivative. The function c is the
Eulerian derivative, so c + u d' is the material derivative. -/
theorem transport {u d c F : ℝ → ℝ} (hu : SmoothDatum u) (hd : SmoothDatum d)
    (hc : Continuous c) (hf : Continuous F)
    (h : ∀ x ∈ Icc 0 (2*π),
      |2*d x*(c x + u x*deriv d x) + deriv u x*d x^2| ≤ F x) :
    |rate d c| ≤ ∫ x in (0:ℝ)..2*π, F x := by
  let G := fun z => u z * d z ^ 2
  have hG : SmoothDatum G :=
    ⟨hu.1.mul (hd.1.pow 2), fun y => by unfold G; rw [hu.2 y, hd.2 y]⟩
  have ic : IntervalIntegrable (fun x => 2 * d x * c x) volume 0 (2*π) :=
    ((continuous_const.mul hd.1.continuous).mul hc).intervalIntegrable _ _
  have ig := hG.derivative.1.continuous.intervalIntegrable (μ:=volume) 0 (2*π)
  have eg : (∫ r in (0:ℝ)..2*π, deriv G r) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
        ((contDiff_infty_iff_deriv.mp hG.1).1 x).hasDerivAt) ig,
      show G (2*π) = G 0 by simpa using hG.2 0, sub_self]
  have he := intervalIntegral.integral_mono_on two_pi_pos.le (ic.add ig).abs
    (hf.intervalIntegrable _ _) (by
      intro x hx
      have hg := (((contDiff_infty_iff_deriv.mp hu.1).1 x).hasDerivAt.fun_mul
        (((contDiff_infty_iff_deriv.mp hd.1).1 x).hasDerivAt.fun_pow 2)).deriv
      have e : 2*d x*c x + deriv G x = 2*d x*(c x + u x*deriv d x) + deriv u x*d x^2 := by
        unfold G
        rw [hg]
        norm_num
        ring
      rw [e]
      exact h x hx)
  have hi := (intervalIntegral.abs_integral_le_integral_abs two_pi_pos.le).trans he
  rw [intervalIntegral.integral_add ic ig, eg, add_zero] at hi
  exact hi

theorem bottom {u w : ℝ → ℝ} {M : ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
    (hq : ∀ r ∈ Icc 0 (2*π), |deriv u r| ≤ M) :
    |rate w (fun x => deriv u x*w x-u x*deriv w x)| ≤ 3*M*mass w := by
  unfold mass
  rw [← intervalIntegral.integral_const_mul]
  have cw := hw.1.continuous
  have cu := hu.1.continuous
  have cw' := hw.derivative.1.continuous
  have cu' := hu.derivative.1.continuous
  refine transport hu hw (by fun_prop) (by fun_prop) ?_
  intro x hx
  rw [sub_add_cancel,show 2*w x*(deriv u x*w x)+deriv u x*w x^2 =
      3*deriv u x*w x^2 by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_nonneg (sq_nonneg (w x))]
  exact mul_le_mul_of_nonneg_right (by linarith [hq x hx]) (sq_nonneg _)

end DeGregorio.Sobolev
