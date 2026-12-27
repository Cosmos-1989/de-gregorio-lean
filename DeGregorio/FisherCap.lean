module
public import DeGregorio.CappedPole

/-!
# A one-sided bound by the finite part

Cap the density at 4B and each of the two poles at 8B. The
difference between the pole integral and its finite part depends on
the slope and B alone. No choice of a minimum gap enters the bound.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio
open Fisher

namespace Fisher

def toll (s B : ℝ) := s * (1 - log s + log (8*B))

theorem toll_bound {s B : ℝ} (hs : 0 ≤ s) :
    toll s B ≤ (1+|log (8*B)|) * entropy s := by
  rw [toll,entropy,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hs
  linarith only [neg_le_abs (log s),le_abs_self (log (8*B)),
    mul_nonneg (abs_nonneg (log s)) (abs_nonneg (log (8*B)))]

theorem cap_split {D L R B : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) (hb : 0 ≤ B)
    (he : |D - L - R| ≤ 4*B) :
    min D (4*B) ≤ D - L - R + min L (8*B) + min R (8*B) := by
  have h₁ := (abs_le.mp he).1
  rcases le_total L (8*B) with h|h
  · rw [min_eq_left h]
    rcases le_total R (8*B) with k|k
    · rw [min_eq_left k]
      linarith only [min_le_left D (4*B)]
    rw [min_eq_right k]
    linarith only [min_le_right D (4*B),h₁,hl]
  rw [min_eq_right h]
  linarith only [min_le_right D (4*B),h₁,le_min hr (show 0 ≤ 8*B by positivity)]

end Fisher
namespace SignArc

variable {f : ℝ → ℝ} {l r B x : ℝ} (a : SignArc f l r) (h : Flux.Profile f B)
include a h

theorem capped_pointwise (hx : x ∈ Ioo l r) :
    capped f B x ≤ remainder f l r x + pole |deriv f l| B (x-l) +
      pole |deriv f r| B (r-x) :=
  cap_split (div_nonneg (abs_nonneg _) (sub_nonneg.mpr hx.1.le))
    (div_nonneg (abs_nonneg _) (sub_nonneg.mpr hx.2.le)) h.pos.le (a.remainder_bound h hx)

theorem capped_integral :
    (∫ x in l..r, capped f B x) ≤ part f l r + toll |deriv f l| B + toll |deriv f r| B := by
  have hd := sub_pos.mpr a.length
  have hl : IntervalIntegrable (fun x => pole |deriv f l| B (x-l)) volume l r :=
    cap_int (measurable_const.div (measurable_id.sub measurable_const))
      (mul_nonneg (by norm_num) h.pos.le) a.length.le
      (fun _ ht => div_nonneg (abs_nonneg _) (sub_nonneg.mpr ht.1.le))
  have hr : IntervalIntegrable (fun x => pole |deriv f r| B (r-x)) volume l r :=
    cap_int (measurable_const.div (measurable_const.sub measurable_id))
      (mul_nonneg (by norm_num) h.pos.le) a.length.le
      (fun _ ht => div_nonneg (abs_nonneg _) (sub_nonneg.mpr ht.2.le))
  have hi := a.remainder_int h
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo a.length.le
    (capped_int h.diff.continuous h.pos.le a.length.le) ((hi.add hl).add hr)
    (fun _ ht => a.capped_pointwise h ht)
  have hg := h.gap a.left a.right a.length
  rw [intervalIntegral.integral_add (hi.add hl) hr,intervalIntegral.integral_add hi hl,
    intervalIntegral.integral_comp_sub_right (pole |deriv f l| B),
    intervalIntegral.integral_comp_sub_left (pole |deriv f r| B),
    sub_self,sub_self,pole_integral (abs_nonneg _) h.pos hd hg.2,
    pole_integral (abs_nonneg _) h.pos hd hg.1] at hle
  refine hle.trans_eq ?_
  rw [part,toll,toll]
  ring

theorem capped_bound :
    (∫ x in l..r, capped f B x) ≤ part f l r + (1+|log (8*B)|) *
      (entropy |deriv f l| + entropy |deriv f r|) := by
  rw [mul_add,← add_assoc]
  exact (a.capped_integral h).trans (add_le_add
    (add_le_add le_rfl (toll_bound (abs_nonneg _))) (toll_bound (abs_nonneg _)))

end SignArc
end DeGregorio
