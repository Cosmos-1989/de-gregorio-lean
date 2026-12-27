module
public import DeGregorio.CutReciprocal
public import DeGregorio.PrincipalCalculus

/-!
# Sign of the exterior and of the deleted strip

The source coordinate is s = y-z. A source to the right of y has
negative s. On the strip removed from the pole at s = r the capped
logarithm also has the favorable sign. This permits a comparison
at finite cutoff, before any principal value is taken.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Line

def bridge (r a s : ℝ) := pole a (s-r) + pole a s - 2/r * (capped a s - capped a (s-r))

theorem log_trapezoid {u : ℝ} (hu : 1 ≤ u) : 2*log u ≤ u-u⁻¹ := by
  have he := self_le_sinh_iff.mpr (log_nonneg hu)
  rw [sinh_eq,exp_neg,exp_log (zero_lt_one.trans_le hu)] at he
  linarith only [he]

theorem exterior_sign {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    -(b+r)⁻¹ + -b⁻¹ - 2/r * (log b - log (b+r)) ≤ 0 := by
  have hp := add_pos hb hr
  have he := log_trapezoid ((le_div_iff₀ hb).mpr (show 1*b ≤ b+r by linarith))
  rw [log_div hp.ne' hb.ne', inv_div] at he
  have hs : (b+r)/b - b/(b+r) = r * ((b+r)⁻¹ + b⁻¹) := by
    field_simp
    ring
  rw [hs] at he
  apply le_of_mul_le_mul_left _ hr
  rw [mul_zero,mul_sub,← mul_assoc r (2/r),mul_div_cancel₀ _ hr.ne']
  linarith only [he]

theorem bridge_left {r a s : ℝ} (hr : 0 < r) (ha : 0 < a) (hs : s < -a) :
    bridge r a s ≤ 0 := by
  have h₁ : a < |s| := by rw [abs_of_neg (by linarith : s < 0)]; linarith
  have h₂ : a < |s-r| := by rw [abs_of_neg (by linarith : s-r < 0)]; linarith
  rw [bridge,pole,pole,capped,capped,ite_eq_left h₂,ite_eq_left h₁,
    max_eq_right h₁.le,max_eq_right h₂.le,abs_of_neg (by linarith : s < 0),
    abs_of_neg (by linarith : s-r < 0)]
  have he := exterior_sign hr (show 0 < -s by linarith)
  simpa only [show -s+r = -(s-r) by ring,inv_neg,neg_neg] using he

theorem bridge_deleted {r a s : ℝ} (ha : 0 < a) (har : 4*a ≤ r) (hs : a < s)
    (hc : |s-r| ≤ a) : bridge r a s ≤ 0 := by
  have hp := ha.trans hs
  have hr : 0 < r := by linarith
  have he := log_le_sub_one_of_pos (div_pos ha hp)
  rw [log_div ha.ne' hp.ne'] at he
  rw [bridge,pole,ite_eq_right hc.not_gt,pole,abs_of_pos hp,ite_eq_left hs,capped,capped,
    abs_of_pos hp,max_eq_right hs.le,max_eq_left hc,zero_add]
  have hh : r ≤ 2*(s-a) := by linarith [(abs_le.mp hc).1]
  have hw := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_sub s (a/s),mul_div_cancel₀ _ hp.ne',mul_one] at hw
  field_simp
  linarith only [hw,hh]

theorem bridge_inside {r a s : ℝ} (ha : 0 < a) (hs : a < s) (hc : a < |s-r|) :
    bridge r a s / r^4 = Ray.rawPair r s := by
  have hp := ha.trans hs
  rw [bridge,pole,pole,ite_eq_left hc,abs_of_pos hp,ite_eq_left hs,capped,capped,
    abs_of_pos hp,max_eq_right hs.le,max_eq_right hc.le,Ray.rawPair,abs_sub_comm r s,
    log_div hp.ne' (ha.trans hc).ne',one_div,one_div,one_div]
  ring

end DeGregorio.Line
