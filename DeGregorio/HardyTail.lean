module
public import DeGregorio.HardyEndpoint
public import DeGregorio.MomentLimit
public import DeGregorio.FisherBudget
public import DeGregorio.FisherGradient

/-! # Control of the periodic tail by a single period of mass -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher

variable {f : ℝ → ℝ} {a : ℝ}

theorem weight_int (hf : SmoothDatum f) (ha : 0 < a) :
    IntegrableOn (weight f) (Ioi a) := by
  simpa only [weight,abs_div,abs_pow, sq_abs] using!
    (Moment.quotient_int hf ha).integrable.abs

theorem cell (hf : SmoothDatum f) (ha : 2 ≤ a) :
    (∫ t in a..a+1, weight f t) ≤ mass f * (1/(a-1) - 1/a) := by
  have ha' : 0 < a := by linarith
  have hu : a ≤ a+1 := by linarith
  have hm := window_le_period (g:=fun t => |f t|) (fun t => congrArg abs (hf.2 t))
    (fun _ => abs_nonneg _) (fun l r _ => hf.1.continuous.abs.intervalIntegrable l r)
    0 hu (by linarith [pi_gt_three])
  rw [zero_add] at hm
  calc
    _ ≤ ∫ t in a..a+1, |f t| / a^2 := by
      apply intervalIntegral.integral_mono_on hu
        ((weight_cont hf ha').intervalIntegrable_of_Icc hu)
        ((hf.1.continuous.abs.div_const _).intervalIntegrable _ _)
      intro t ht
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_left₀ ha'.le ht.1 2)
    _ ≤ mass f / a^2 := by
      rw [intervalIntegral.integral_div]
      exact div_le_div_of_nonneg_right (hm.trans (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _)
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (mass_pos f).le
      have : 0 < a-1 := by linarith
      field_simp
      linarith

theorem partial_tail (hf : SmoothDatum f) (n : ℕ) :
    (∫ t in π..π+n, weight f t) ≤ mass f * (1/(π-1) - 1/(π+n-1)) := by
  have hi (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (weight f) volume a b :=
    (weight_cont hf ha).intervalIntegrable_of_Icc hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 2 ≤ π+n := by linarith [pi_gt_three,Nat.cast_nonneg (α:=ℝ) n]
    rw [Nat.cast_succ,← add_assoc,← intervalIntegral.integral_add_adjacent_intervals
      (hi _ _ pi_pos (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      (hi _ _ (by linarith) (by linarith)),add_sub_cancel_right]
    linarith only [ih,cell hf hp]

theorem tail (hf : SmoothDatum f) :
    (∫ t in Ioi π, weight f t) ≤ mass f := by
  have ht : Tendsto (fun n : ℕ => π + (n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left pi_pos.le) tendsto_natCast_atTop_atTop
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi π (weight_int hf pi_pos) ht)
  filter_upwards with n
  apply (partial_tail hf n).trans
  apply mul_le_of_le_one_right (mass_pos _).le
  have h : 1 ≤ π-1 := by linarith [pi_gt_three]
  have h' : 0 < π+n-1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (sub_le_self _ (by positivity)).trans ((div_le_self zero_le_one h))

end DeGregorio.Hardy
