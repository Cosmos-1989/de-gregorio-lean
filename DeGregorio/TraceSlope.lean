module
public import DeGregorio.TraceFormula

/-!
# Lipschitz control of the imaginary trace from a single base point

A linear bound relative to the base point is enough. We subtract
the two primitive identities before dividing by the larger radius.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Trace

def G (u : ℝ → ℝ) (x t : ℝ) := (L u x t).im

theorem G_cont {u : ℝ → ℝ} (hu : SmoothDatum u) (x : ℝ) : Continuous (G u x) :=
  Complex.continuous_im.comp (trace_cont hu x)

variable {u w : ℝ → ℝ} {x R : ℝ}
  (hr : 0 ≤ R) (hb : ∀ y, |w y| ≤ |y-x| * R)

include hr hb
theorem mass_between (s t : ℝ) :
    |∫ v in s..t, w (x+v)| ≤ max |s| |t| * R * |t-s| := by
  rw [← norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
  have hm := uIoc_subset_uIcc hv
  have hs := (abs_le.mp (le_max_left |s| |t|))
  have ht := (abs_le.mp (le_max_right |s| |t|))
  have he : |v| ≤ max |s| |t| :=
    abs_le.mpr ⟨(le_min hs.1 ht.1).trans hm.1,hm.2.trans (max_le hs.2 ht.2)⟩
  rw [Real.norm_eq_abs]
  refine (hb _).trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right he hr

variable (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
include hu hw hh

theorem G_size (t : ℝ) : |G u x t - (coeff w 0).re| ≤ |t| * R := by
  by_cases ht : t = 0
  · have he : w x = 0 := abs_nonpos_iff.mp (by simpa using hb x)
    simp [ht,G,trace_origin hu hw hh,jet,he]
  have he : t * (G u x t - (coeff w 0).re) = -(∫ v in (0:ℝ)..t, w (x+v)) := by
    rw [G,mul_sub,trace_im hu hw hh]
    ring
  apply le_of_mul_le_mul_right _ (abs_pos.mpr ht)
  rw [mul_comm,← abs_mul,he,abs_neg]
  simpa using mass_between hr hb 0 t

theorem G_ordered {s t : ℝ} (ht : |s| ≤ |t|) :
    |G u x t - G u x s| ≤ 2*R * |t-s| := by
  by_cases hz : t = 0
  · have hs : s = 0 := abs_nonpos_iff.mp (by simpa [hz] using ht)
    simp [hz,hs]
  have hc : Continuous (fun v => w (x+v)) := hw.1.continuous.comp (continuous_const.add continuous_id)
  have he : t * (G u x t - G u x s) =
      (t-s)*((coeff w 0).re-G u x s) - ∫ v in s..t, w (x+v) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable s t)
    unfold G
    linarith only [ha,trace_im hu hw hh x s,trace_im hu hw hh x t]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hz)
  rw [← abs_mul,he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_sub_comm (coeff w 0).re]
  have hi := mass_between hr hb s t
  rw [max_eq_right ht] at hi
  have hs := (G_size hr hb hu hw hh s).trans (mul_le_mul_of_nonneg_right ht hr)
  exact (add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hi).trans_eq (by ring)

theorem G_lip (t s : ℝ) : |G u x t - G u x s| ≤ 2*R * |t-s| := by
  rcases le_total |s| |t| with ht|ht
  · exact G_ordered hr hb hu hw hh ht
  rw [abs_sub_comm,abs_sub_comm t]
  exact G_ordered hr hb hu hw hh ht

end DeGregorio.Trace
