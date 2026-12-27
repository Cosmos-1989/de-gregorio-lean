module
public import DeGregorio.MomentLimit
public import DeGregorio.BoundaryFlux

/-!
# The strain minus its average on the ray

Taylor expansion at the point of evaluation controls the cancellation
at a zero. The other end only needs bounded vorticity and strain.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Moment

def work (f U : ℝ → ℝ) (r : ℝ) := f r / r^2 * (deriv U r - U r/r)

variable {f U : ℝ → ℝ} {P B r : ℝ}

theorem linear (hf : Flux.Test f P) (hz : f 0 = 0) (hr : 0 < r) :
    |f r| ≤ P * r := by
  simpa only [hz, sub_zero, abs_of_pos hr] using hf.lip r 0

theorem work_small (hf : Flux.Test f P) (hu : Flux.Profile U B)
    (hz : f 0 = 0) (hU : U 0 = 0) (hr : 0 < r) :
    |work f U r| ≤ P * B := by
  have hs : |deriv U r * r - U r| ≤ B*r^2 := by
    simpa only [hU,zero_sub,mul_neg,neg_neg,abs_neg,abs_of_pos hr] using hu.taylor r 0
  rw [work,← mul_div_cancel_right₀ (deriv U r) hr.ne', ← sub_div,
    div_mul_div_comm, abs_div, abs_mul, abs_of_pos (by positivity : 0 < r^2*r)]
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul (linear hf hz hr) hs (abs_nonneg _) (mul_nonneg hf.nonneg hr.le)).trans ?_
  exact le_of_eq (by ring)

theorem work_large (hf : Flux.Test f P) (hu : SmoothDatum U)
    (hU : U 0 = 0) (hr : 0 < r) :
    |work f U r| ≤ 2 * (P * supNorm (deriv U)) / r^2 := by
  have hd := supNorm_bound hu.derivative.1.continuous hu.derivative.2
  have hl := Flux.lip_of_deriv (contDiff_infty_iff_deriv.mp hu.1).1 hd r 0
  rw [hU,sub_zero,sub_zero,abs_of_pos hr] at hl
  have hv : |U r/r| ≤ supNorm (deriv U) := by
    rwa [abs_div,abs_of_pos hr,div_le_iff₀ hr]
  have he := (abs_sub (deriv U r) (U r/r)).trans (add_le_add (hd r) hv)
  rw [work,abs_mul,abs_div,abs_of_pos (pow_pos hr _)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hf.bound r) (sq_nonneg _)) he
    (abs_nonneg _) (div_nonneg hf.nonneg (sq_nonneg _))).trans ?_
  exact le_of_eq (by ring)

theorem work_int (hf : SmoothDatum f) (hu : SmoothDatum U) (hz : f 0 = 0) (hU : U 0 = 0) :
    IntegrableOn (work f U) (Ioi 0) := by
  obtain ⟨P,hp⟩ := Flux.test_of_smooth hf
  obtain ⟨B,hb⟩ := Flux.profile_of_smooth hu
  have hm : Measurable (work f U) :=
    (hp.cont.measurable.div (measurable_id.pow_const 2)).mul
      (hu.derivative.1.continuous.measurable.sub (hu.1.continuous.measurable.div measurable_id))
  refine (majorant_int (P*B) (P*supNorm (deriv U))).integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [norm_eq_abs,majorant]
  split
  · exact work_small hp hb hz hU hr
  exact work_large hp hu hU hr

end DeGregorio.Moment
