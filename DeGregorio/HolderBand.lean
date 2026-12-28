module
public import DeGregorio.CappedHolder
public import DeGregorio.Available

/-! # Integrating the middle annulus and the inner core -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material Fisher Line


variable {f : ℝ → ℝ} {z x r A a P R : ℝ}

theorem holder.middle (h : holder f z A) (ha : 0 ≤ A) (ht : Flux.Test f P)
    (hb : 0 < a) (hu : a ≤ r) (hx : |x-z| ≤ r) :
    |band f r x-band f a x| ≤ 4*A*rho r*(log r-log a) := by
  have hr := hb.trans_le hu
  have hi := pole_left hb hr (4*A*rho r)
  rw [band,band,← intervalIntegral.integral_add_adjacent_intervals (ht.regular.delta_int x 0 a)
    (ht.regular.delta_int x a r),add_sub_cancel_left]
  refine (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_
  have he := intervalIntegral.integral_mono_on hu (ht.regular.delta_int x a r).abs hi.1
    (fun t hy => by
      dsimp only [delta]
      have hp := hb.trans_le hy.1
      rw [sub_zero,abs_div,abs_of_pos hp,sub_eq_add_neg x t]
      have hh := h.near ha hr hx t (by rw [abs_of_pos hp]; exact hy.2)
      have hg := h.near ha hr hx (-t) (by rw [abs_neg,abs_of_pos hp]; exact hy.2)
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hp.le
      linarith only [hh,hg])
  rwa [hi.2,sub_zero,sub_zero] at he

theorem log_four (hr : 1 ≤ R) (hb : (R^4)⁻¹ ≤ r) (hu : r ≤ 1) :
    |log r| ≤ 4*log R ∧ log r-log ((R^4)⁻¹) ≤ 4*log R := by
  have hp := zero_lt_one.trans_le hr
  have hd : 0 < (R^4)⁻¹ := by positivity
  have ht := log_le_log hd hb
  have hn := log_nonpos (hd.le.trans hb) hu
  rw [log_inv,log_pow] at ht ⊢
  rw [abs_of_nonpos hn]
  constructor <;> norm_num at * <;> linarith only [ht,hn]

theorem inner_tiny (hf : SmoothDatum f) (hr : 1 ≤ R)
    (hg : Energy.mass (deriv f) ≤ 8*R^2) (x : ℝ) :
    |band f ((R^4)⁻¹) x| ≤ 8/R := by
  have hp := zero_lt_one.trans_le hr
  refine (inner_period hf (by positivity : 0 < (R^4)⁻¹)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hr)) x).trans ?_
  have hh : √(2*energy f 0 (2*π)) ≤ 4*R := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by change energy f 0 (2*π) ≤ _ at hg; linarith only [hg]⟩
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*√((R^4)⁻¹))).trans_eq
  rw [sqrt_inv,show R^4 = (R^2)^2 by ring,sqrt_sq (sq_nonneg R)]
  field_simp
  ring

end DeGregorio.Boost
