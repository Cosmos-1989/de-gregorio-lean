module
public import DeGregorio.FisherNorms
public import DeGregorio.MeanSquare
public import DeGregorio.Interior
public import DeGregorio.PeriodicHilbert
public import DeGregorio.WindowDisplacement

/-!
# Local cancellation from a square integral

A bound for the energy on a fixed interval controls every smaller
symmetric band in it. This uses only first derivatives of the datum.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Fisher
open Line

variable {f : ℝ → ℝ} {l r x a t : ℝ}

theorem difference_energy (hf : SmoothDatum f) (ht : 0 < t)
    (hl : l ≤ x-t) (hr : x+t ≤ r) :
    (f (x-t) - f (x+t))^2 ≤ (2*t)*energy f l r := by
  have hc := hf.derivative.1.continuous
  have hh := Ray.translated_square hc (fun u => (hf.1.differentiable (by simp) u).hasDerivAt)
    (x-t) (h := 2*t) (by positivity)
  rw [intervalIntegral.integral_comp_add_left (fun u => (deriv f u)^2),
    add_zero,show x-t+2*t = x+t by ring] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact intervalIntegral.integral_mono_interval hl (by linarith) hr
    (Eventually.of_forall fun u => sq_nonneg (deriv f u))
    ((hc.pow 2).intervalIntegrable _ _)

theorem delta_bound (hf : SmoothDatum f) (ht : 0 < t)
    (hl : l ≤ x-t) (hr : x+t ≤ r) :
    |delta f x t| ≤ √(2*energy f l r) * t^(-(1/2) : ℝ) := by
  have hE : 0 ≤ energy f l r := intervalIntegral.integral_nonneg (by linarith)
    fun _ _ => sq_nonneg _
  have hw := difference_energy hf ht hl hr
  have he : |f (x-t) - f (x+t)| ≤ √(2*energy f l r) * √t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt (by positivity),sq_sqrt ht.le]
    linarith only [hw]
  rw [delta,abs_div,abs_of_pos ht,rpow_neg ht.le,← sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right he ht.le).trans_eq ?_
  rw [div_eq_mul_inv]
  have hq : √t*t⁻¹ = (√t)⁻¹ := by
    have hp := sqrt_pos.mpr ht
    field_simp
    exact sq_sqrt ht.le
  rw [mul_assoc,hq]

theorem inner_band (hf : SmoothDatum f) (ha : 0 < a)
    (hl : l ≤ x-a) (hr : x+a ≤ r) :
    |band f a x| ≤ √(2*energy f l r) * (2*√a) := by
  obtain ⟨P,h⟩ := Flux.test_of_smooth hf
  have hi := h.regular.delta_int x 0 a
  have hj : IntervalIntegrable (fun t => t^(-(1/2) : ℝ)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo ha.le hi.abs
    (hj.const_mul (√(2*energy f l r))) (fun t ht =>
      delta_bound hf ht.1 (by linarith [ht.2]) (by linarith [ht.2]))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ha.le
    (f := fun t => t^(-(1/2) : ℝ)),Flux.root_eval ha.le] at he
  exact (intervalIntegral.abs_integral_le_integral_abs ha.le).trans he

theorem Control.inner_root {B c S z : ℝ} (h : Control f B c S) (hz : f z = 0)
    (ha : 0 < a) (hu : a ≤ 1/4) (hx : |x-z| ≤ a) :
    |band f a x| ≤ 6*a*(budget f B c + 4*S) := by
  have h₁ : z-2*a ≤ x-a := by linarith [(abs_le.mp hx).1]
  have h₂ : x+a ≤ z+2*a := by linarith [(abs_le.mp hx).2]
  have he := h.local_energy (show z ∈ Icc (z-2*a) (z+2*a) from
    ⟨by linarith,by linarith⟩) hz (by linarith [pi_gt_three])
  refine (inner_band h.smooth ha h₁ h₂).trans ?_
  have hb : 0 ≤ budget f B c + 4*S := add_nonneg h.nonneg (mul_nonneg (by norm_num) h.S_nonneg)
  have hi : √(2*energy f (z-2*a) (z+2*a)) ≤ 3 * √a * (budget f B c + 4*S) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt ha.le]
    linarith only [he,mul_nonneg ha.le (sq_nonneg (budget f B c + 4*S))]
  refine (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 2*√a)).trans_eq ?_
  linear_combination 6*(budget f B c + 4*S)*sq_sqrt ha.le

end DeGregorio.Fisher
