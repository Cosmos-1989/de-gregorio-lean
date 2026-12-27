module
public import DeGregorio.MomentBracket

/-! # The relative transport law and the inner flux -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment

def transport (f U : ℝ → ℝ) (r : ℝ) := deriv U r * f r - U r * deriv f r

def edge (f U : ℝ → ℝ) (r : ℝ) := (f r / r) * (U r / r)

variable {f U : ℝ → ℝ} {r : ℝ}

theorem slope (hf : SmoothDatum f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  ((contDiff_infty_iff_deriv.mp hf.1).1 x).hasDerivAt

theorem transport_data (hf : SmoothDatum f) (hu : SmoothDatum U) :
    SmoothDatum (transport f U) := by
  refine ⟨(hu.derivative.1.mul hf.1).sub (hu.1.mul hf.derivative.1),?_⟩
  intro x
  rw [transport,transport,hu.2,hf.2,hf.derivative.2,hu.derivative.2]

theorem residual_transport (hf : SmoothDatum f) (hu : SmoothDatum U)
    (hz : f 0 = 0) (hU : U 0 = 0) :
    residual (transport f U) = fun r => transport f U r / r^2 := by
  have hd : HasDerivAt (transport f U) 0 0 := by
    refine (((slope hu.derivative 0).fun_mul (slope hf 0)).fun_sub
      ((slope hu 0).fun_mul (slope hf.derivative 0))).congr_deriv ?_
    rw [hz,hU]
    ring
  have he : transport f U 0 = 0 := by simp only [transport,hz,hU,mul_zero,zero_mul,sub_zero]
  funext x
  rw [residual,hd.deriv,he,zero_mul,sub_zero,sub_zero]

theorem edge_deriv (hf : SmoothDatum f) (hu : SmoothDatum U)
    (hz : f 0 = 0) (hU : U 0 = 0) (hr : 0 < r) :
    HasDerivAt (edge f U) (2*work f U r - residual (transport f U) r) r := by
  rw [residual_transport hf hu hz hU]
  refine (((slope hf r).fun_div (hasDerivAt_id' r) hr.ne').fun_mul
    ((slope hu r).fun_div (hasDerivAt_id' r) hr.ne')).congr_deriv ?_
  unfold work transport
  field_simp
  ring

theorem slope_small (hf : SmoothDatum f) (hz : f 0 = 0) :
    Tendsto (fun r => f r / r) (𝓝[>] 0) (𝓝 (deriv f 0)) := by
  simpa only [zero_add,hz,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
    using (slope hf 0).tendsto_slope_zero_right

theorem slope_large (hf : SmoothDatum f) :
    Tendsto (fun r => f r / r) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop (a := supNorm f) tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [norm_eq_abs,abs_div,abs_of_pos hr]
  exact div_le_div_of_nonneg_right (supNorm_bound hf.1.continuous hf.2 r) hr.le

theorem edge_limit (hf : SmoothDatum f) (hu : SmoothDatum U)
    (hz : f 0 = 0) (hU : U 0 = 0) :
    Tendsto (fun r => edge f U r - edge f U r⁻¹) atTop (𝓝 (0 - deriv f 0 * deriv U 0)) := by
  have hi := ((slope_small hf hz).mul (slope_small hu hU)).comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have ho := (slope_large hf).mul (slope_large hu)
  rw [mul_zero] at ho
  exact ho.sub hi

end DeGregorio.Moment
