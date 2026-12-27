module
public import DeGregorio.HardyRay

/-! # The logarithmic pole on the inner strip -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher

variable {f : ℝ → ℝ} {a b B s : ℝ}

theorem pole (ha : 0 < a) (hab : a ≤ b) (hc : Continuous f)
    (he : ∀ t, 0 < t → |f t - s*t| ≤ B*t^2) :
    |(∫ t in a..b, f t/t^2) - s*(log b-log a)| ≤ B*(b-a) := by
  have hp := pole_left ha (ha.trans_le hab) s
  simp only [sub_zero] at hp
  have hi : IntervalIntegrable (fun t => f t/t^2) volume a b :=
    (hc.continuousOn.div (by fun_prop) (fun t (ht : t ∈ Icc a b) =>
      pow_ne_zero 2 (ha.trans_le ht.1).ne')).intervalIntegrable_of_Icc hab
  rw [← hp.2,← intervalIntegral.integral_sub hi hp.1,← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
  intro t ht
  rw [uIoc_of_le hab] at ht
  have ht' := ha.trans ht.1
  rw [norm_eq_abs,show f t/t^2-s/t = (f t-s*t)/t^2 by field_simp,
    abs_div,abs_of_pos (by positivity : 0 < t^2),div_le_iff₀ (by positivity)]
  exact he t ht'

theorem taylor (hp : Flux.Profile f B) (hz : f 0 = 0) (t : ℝ) :
    |f t - deriv f 0*t| ≤ B*t^2 := by
  simpa only [hz,sub_zero,sq_abs] using hp.taylor 0 t

theorem near (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0)
    (ha : 0 < a) (hab : a ≤ start f B) :
    (∫ t in a..start f B, weight f t) ≤ |deriv f 0| * (1+log (start f B)-log a) := by
  have h := pole ha hab hf.1.continuous.abs (B:=B) (s:=|deriv f 0|) (fun t ht => by
    simpa only [abs_mul,abs_of_pos ht] using
      (abs_abs_sub_abs_le_abs_sub (f t) (deriv f 0*t)).trans (taylor hp hz t))
  change (∫ t in a..start f B, |f t| / t^2) ≤ _
  linarith only [(abs_le.mp h).2,start_eq hp,mul_pos hp.pos ha]

theorem subtracted (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0)
    (ha : 0 < a) (hab : a ≤ start f B) :
    |(∫ t in Ioi a, f t/t^2) - deriv f 0 * log (1/a)| ≤
      |deriv f 0| * (1+|log (start f B)|) + ∫ t in Ioi (start f B), weight f t := by
  have ht := pole ha hab hf.1.continuous (fun t _ => taylor hp hz t)
  have hi := Moment.quotient_int hf ha
  have hj := Moment.quotient_int hf (ha.trans_le hab)
  have he := (join_Ioi hab ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hi.mono_set Ioc_subset_Ioi_self)) hj).2
  rw [he,one_div,log_inv]
  have hr : |deriv f 0 * log (start f B)| = |deriv f 0| * |log (start f B)| := abs_mul _ _
  have H := abs_le.mp (signed_tail f (start f B))
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp hr.le,H,start_eq hp,mul_pos hp.pos ha]

end DeGregorio.Hardy
