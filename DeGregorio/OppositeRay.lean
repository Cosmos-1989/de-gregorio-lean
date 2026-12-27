module
public import DeGregorio.Forms
public import DeGregorio.MomentBridge
public import DeGregorio.MomentBracket

/-! # The opposite ray has no principal value singularity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
namespace Mixed
variable {r s : ℝ}

theorem K_nonneg (hr : 0 < r) (hs : 0 < s) : 0 ≤ K r s := by
  have hp : 0 < 1+r/s := by positivity
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hp)
  have he : (1+r/s)⁻¹ - 1 = -(r/(r+s)) := by field_simp; ring
  rw [log_inv,he] at ht
  exact div_nonneg (sub_nonneg.mpr (neg_le_neg_iff.mp ht)) (by positivity)

theorem K_le (hr : 0 < r) (hs : 0 < s) : K r s ≤ 1 / (r*s*(r+s)) := by
  have hp := log_le_sub_one_of_pos (show 0 < 1+r/s by positivity)
  refine (div_le_div_of_nonneg_right (sub_le_sub hp (le_refl (r/(r+s)))) (pow_pos hr 3).le).trans_eq ?_
  field_simp
  ring

theorem K_meas : Measurable (Function.uncurry K) := by
  unfold Function.uncurry K
  fun_prop

end Mixed

namespace Moment
open Ray Mixed
variable {f : ℝ → ℝ} {P r s : ℝ}

theorem cross_int (hf : Flux.Test f P) (hz : f 0 = 0) (hr : 0 < r) :
    IntegrableOn (fun s => f s * K r s) (Ioi 0) := by
  have hm := hf.cont.measurable.mul (K_meas.comp
    ((measurable_const (a := r)).prodMk (measurable_id (α := ℝ))))
  have hp := hf.nonneg
  refine (majorant_int (P/r^2) (P/r)).integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hv : 0 < s := hs
  change ‖f s * K r s‖ ≤ _
  rw [norm_eq_abs,abs_mul,abs_of_nonneg (K_nonneg hr hv),majorant]
  refine (mul_le_mul_of_nonneg_left (K_le hr hv) (abs_nonneg _)).trans ?_
  split
  · refine (mul_le_mul_of_nonneg_right (linear hf hz hv) (by positivity)).trans ?_
    field_simp
    nlinarith [mul_nonneg hp hv.le]
  refine (mul_le_mul_of_nonneg_right (hf.bound s) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_nonneg hp hr.le,mul_nonneg hp hv.le]

theorem raw_negative (f : ℝ → ℝ) (hr : 0 < r) (hs : 0 < s) :
    raw f (-r) s = f s * K r s := by
  have he : log (1+r/s) = log (r+s) - log s := by
    rw [show 1+r/s = (r+s)/s by field_simp; ring,log_div (by positivity) hs.ne']
  rw [raw,logPiece,K,he,zero_sub,log_neg_eq_log,show -r-s = -(r+s) by ring,log_neg_eq_log,inv_neg]
  field_simp
  ring

theorem raw_positive (f : ℝ → ℝ) (hr : 0 < r) (hs : 0 < s) (hne : s ≠ r) :
    raw f r s = -(f s * rawOne r s) := by
  rw [raw,logPiece,rawOne,zero_sub,log_neg_eq_log,
    log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm)) hs.ne',log_abs]
  field_simp
  ring

end Moment
end DeGregorio
