module
public import DeGregorio.WindowLower

/-!
# Sliding and halving one-sided averages

At each step the average at the evaluation point is halved in
width, while the anchor moves one unit to the left. Both changes
cost a bounded multiple of the square root of the energy.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Window
open Ray

variable {F : ℝ → ℝ} (hc : Continuous F)
include hc

omit hc in
theorem mean_bound {y d M : ℝ} (hd : 0 < d)
    (hb : ∀ t ∈ Icc (y-d) y, |F t| ≤ M) :
    |mean F y d| ≤ M := by
  rw [mean,abs_div,abs_of_pos hd,div_le_iff₀ hd,← norm_eq_abs]
  have h : y-d ≤ y := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq
    (by rw [sub_sub_cancel,abs_of_pos hd])
  rw [uIoc_of_le h]
  exact fun t ht => (Real.norm_eq_abs _).trans_le (hb t (Ioc_subset_Icc_self ht))

theorem point_error {y d M : ℝ} (hd : 0 < d)
    (hb : ∀ t ∈ Icc (y-d) y, |F y-F t| ≤ M) :
    |F y - mean F y d| ≤ M := by
  have h := mean_bound (F := fun t => F y-F t) hd hb
  rw [mean,intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at h
  rw [mean]
  convert h using 2
  field_simp

theorem mean_double (y : ℝ) {d : ℝ} (hd : 0 < d) :
    mean F y (2*d) = (mean F y d + mean F (y-d) d)/2 := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (y-d-d) (y-d)) (hc.intervalIntegrable _ y)
  unfold mean
  rw [show y-2*d = y-d-d by ring,← he]
  field_simp
  ring

variable (hf : D F ≠ ⊤)
include hf

theorem half_step (y : ℝ) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    |mean F y d| ≤ |mean F y (2*d)| + exp 1*√(D F).toReal := by
  have h := adjacent hc hf y hd hu
  have he := abs_sub_abs_le_abs_sub (mean F y d) (mean F y (2*d))
  rw [show mean F y d - mean F y (2*d) =
      (mean F y d - mean F (y-d) d)/2 by rw [mean_double hc y hd]; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith only [h,he]

theorem chain (y : ℝ) (n : ℕ) :
    |mean F y ((1/2:ℝ)^n)| ≤ |mean F (y-n) 1| + 3*exp 1*n*√(D F).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := half_step hc hf y (by positivity : 0 < (1/2:ℝ)^(n+1))
      (pow_le_one₀ (by norm_num) (by norm_num))
    rw [pow_succ,mul_left_comm (2:ℝ),show (2:ℝ)*(1/2)=1 by norm_num,mul_one] at hs
    have hv := (abs_sub_abs_le_abs_sub _ _).trans
      (adjacent hc hf (y-n) zero_lt_one le_rfl)
    rw [Nat.cast_succ,← sub_sub]
    rw [pow_succ]
    linarith only [ih,hs,hv]

end DeGregorio.Window
