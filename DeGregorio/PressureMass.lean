module
public import DeGregorio.TraceEstimate
public import DeGregorio.TraceSlope

/-!
# Recovering the signed primitive from one pressure value

The trace is averaged over length 1/R. Its imaginary part is
2R-Lipschitz under the linear growth estimate at the root.
This choice gives a bound uniform in the signed displacement.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Trace
open Pressure

theorem from_average {g : ℝ → ℝ} (hc : Continuous g) {M : ℝ}
    (hm : 0 ≤ M) (hb : ∀ s t, |g s - g t| ≤ M * |s-t|)
    (s : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) :
    ℓ * |g s| ≤ M * ℓ^2 + |∫ t in s..s+ℓ, g t| := by
  have ha := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := s+ℓ) (f := fun t => g s-g t) (C := M*ℓ)
    (fun t ht => by
      rw [uIoc_of_le (by linarith : s ≤ s+ℓ)] at ht
      rw [Real.norm_eq_abs]
      refine (hb s t).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hm)
      · linarith only [ht.2]
      · linarith only [ht.1, hl])
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub intervalIntegrable_const
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const,add_sub_cancel_left,
    smul_eq_mul,abs_of_pos hl] at ha
  have hv := (abs_sub_abs_le_abs_sub _ _).trans ha
  rw [abs_mul,abs_of_pos hl] at hv
  linarith only [hv]

variable {u w : ℝ → ℝ} {x R : ℝ}

theorem G_average (hu : SmoothDatum u) (x a : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) :
    |∫ t in a..a+ℓ, G u x t| ≤ ℓ*√(2*P u x*(1+2*log (1+2/ℓ))) := by
  have he : (∫ t in a..a+ℓ, G u x t) = (∫ t in a..a+ℓ, L u x t).im := by
    simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right hl.le)]
    exact integral_im ((trace_cont hu x).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [he]
  refine (Complex.abs_im_le_norm _).trans ?_
  have hb := trace_average hu x a hl
  rw [price,show 2*P u x*(ℓ^2*(1+2*log (1+2/ℓ))) =
    ℓ^2*(2*P u x*(1+2*log (1+2/ℓ))) by ring] at hb
  simpa only [sqrt_mul (sq_nonneg ℓ),sqrt_sq hl.le] using le_sqrt_of_sq_le hb

theorem G_bound (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
    (hr : 0 < R) (hb : ∀ y, |w y| ≤ |y-x| * R) (s : ℝ) :
    |G u x s| ≤ 2+√(2*P u x*(1+2*log (1+2*R))) := by
  have hi := inv_pos.mpr hr
  have he := from_average (G_cont hu x) (by positivity : 0 ≤ 2*R)
    (G_lip hr.le hb hu hw hh) s hi
  have ha := G_average hu x s hi
  rw [div_inv_eq_mul] at ha
  apply le_of_mul_le_mul_left _ hi
  refine (he.trans (add_le_add le_rfl ha)).trans_eq ?_
  field_simp

theorem signed_mass (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
    (hr : 0 < R) (hb : ∀ y, |w y| ≤ |y-x| * R) (s : ℝ) :
    |∫ t in (0:ℝ)..s, w (x+t)| ≤
      |s| * (|(coeff w 0).re| + 2 + √(2*P u x*(1+2*log (1+2*R)))) := by
  have he : (∫ t in (0:ℝ)..s, w (x+t)) = s*((coeff w 0).re-G u x s) := by
    rw [G,mul_sub,trace_im hu hw hh]
    ring
  rw [he,abs_mul,add_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add le_rfl (G_bound hu hw hh hr hb s))) (abs_nonneg _)

end DeGregorio.Trace
