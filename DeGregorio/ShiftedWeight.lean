module
public import DeGregorio.ShiftedPole
public import DeGregorio.FisherCut

/-! # The integral of the majorant for displaced poles -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Line
variable {r b : ℝ}

theorem weight_cont (hr : 0 < r) (y : ℝ) : Continuous (fun v => weight r |y-v|) := by
  unfold weight
  exact continuous_const.div (by fun_prop) (by intro v; positivity)

theorem weight_integral (hr : 0 < r) (hu : r ≤ 1/4) (hb : 0 < b) :
    (∫ t in (0:ℝ)..b, weight r t) ≤ 2*|log r| := by
  have hk : 0 < 1-r := by linarith
  have h₁ := Fisher.pole_left (neg_lt_zero.mpr hr) (by linarith : -r < b) 1
  have h₂ := Fisher.pole_left (by norm_num : (-1:ℝ) < 0) (by linarith : (-1:ℝ) < b) 1
  have he : (∫ t in (0:ℝ)..b, weight r t) =
      (∫ t in (0:ℝ)..b, 1/(t- -r) - 1/(t- -1))/(1-r) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [uIcc_of_le hb.le] at ht
    have := ht.1
    dsimp only [weight]
    simp only [sub_neg_eq_add]
    field_simp
    ring
  rw [he,intervalIntegral.integral_sub h₁.1 h₂.1,h₁.2,h₂.2]
  simp only [sub_neg_eq_add,zero_add,one_mul,log_one,sub_zero]
  rw [div_le_iff₀ hk]
  have hi := log_le_log (by positivity : 0 < b+r) (by linarith : b+r ≤ b+1)
  linarith only [hi,neg_le_abs (log r),abs_nonneg (log r),
    mul_le_mul_of_nonneg_left hu (abs_nonneg (log r))]

theorem both_weights (hr : 0 < r) (hu : r ≤ 1/4) (hb : 0 < b) (y : ℝ) :
    (∫ v in (y-b)..(y+b), weight r |y-v|) ≤ 4*|log r| := by
  let F := fun v => weight r |y-v|
  have hi : Continuous F := weight_cont hr y
  have h₁ := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) F y
  have h₂ := intervalIntegral.integral_comp_add_left (a := 0) (b := b) F y
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have he : (∫ t in (0:ℝ)..b, F (y-t)) = ∫ t in (0:ℝ)..b, weight r t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hb.le]
    intro t ht
    dsimp only [F]
    rw [sub_sub_cancel,abs_of_nonneg ht.1]
  have hf : (∫ t in (0:ℝ)..b, F (y+t)) = ∫ t in (0:ℝ)..b, weight r t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hb.le]
    intro t ht
    dsimp only [F]
    rw [show y-(y+t) = -t by ring,abs_neg,abs_of_nonneg ht.1]
  change (∫ v in (y-b)..(y+b), F v) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (y-b) y)
    (hi.intervalIntegrable y (y+b)),← h₁,← h₂,he,hf]
  linarith only [weight_integral hr hu hb]

end DeGregorio.Line
