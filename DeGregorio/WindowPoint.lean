module
public import DeGregorio.WindowChain
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Recovering the point value

Use the same number of steps on the translation and dilation sides.
A right endpoint and the whole half-line to its left suffice.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Window
open Ray

theorem choose_depth {A : ℝ} (ha : 0 ≤ A) :
    ∃ n : ℕ, (n:ℝ) ≤ 1+2*log (1+A) ∧
      A * exp (-(n:ℝ)/2) ≤ 1 ∧ A * (1/2:ℝ)^n ≤ 1 := by
  let n := ⌈2*log (1+A)⌉₊
  have he : 2*log (1+A) ≤ (n:ℝ) := Nat.le_ceil _
  have hh : A * exp (-(n:ℝ)/2) ≤ 1 := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((log_le_iff_le_exp (by positivity : 0 < 1+A)).mp (by linarith only [he]))
  have hb : 0 ≤ 2*log (1+A) :=
    mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_right ha))
  refine ⟨n,(Nat.ceil_lt_add_one hb).le.trans_eq (add_comm _ _),hh,?_⟩
  have hl : 1/2 ≤ exp (-(1/2)) := by linarith only [add_one_le_exp (-(1/2))]
  have hi := pow_le_pow_left₀ (by norm_num) hl n
  rw [← exp_natCast_mul,show (n:ℝ) * -(1/2) = -(n:ℝ)/2 by ring] at hi
  exact (mul_le_mul_of_nonneg_left hi ha).trans hh

theorem evaluation {F : ℝ → ℝ} (hc : Continuous F) (hf : D F ≠ ⊤) {y A : ℝ}
    (ha : 0 ≤ A) (hv : ∀ t, t ≤ y → |F t| ≤ A * exp ((t-y)/2))
    (hd : ∀ t, t ≤ y → DifferentiableAt ℝ F t ∧ |deriv F t| ≤ 3*A) :
    |F y| ≤ 4 + 3*exp 1*(1+2*log (1+A))*√(D F).toReal := by
  obtain ⟨n,hn,he,ht⟩ := choose_depth ha
  have hb : |mean F (y-n) 1| ≤ 1 := by
    refine mean_bound zero_lt_one (fun t h => (hv t (by linarith [h.2])).trans ?_)
    exact le_trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [h.2])) ha) he
  let d := (1/2:ℝ)^n
  have hp : 0 < d := by unfold d; positivity
  have hu : |F y-mean F y d| ≤ 3 := by
    refine point_error hc hp ?_
    intro t h
    have hl := (convex_Icc (y-d) y).norm_image_sub_le_of_norm_deriv_le
      (fun z (hz : z ∈ Icc (y-d) y) => (hd z hz.2).1)
      (fun z (hz : z ∈ Icc (y-d) y) => (norm_eq_abs _).trans_le (hd z hz.2).2) h
      (right_mem_Icc.mpr (by linarith))
    rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)] at hl
    refine hl.trans ?_
    have hd' : A*d ≤ 1 := ht
    linarith only [hd',mul_le_mul_of_nonneg_left h.1 ha]
  have hs := (chain hc hf y n).trans (add_le_add hb
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 3*exp 1))
      (sqrt_nonneg _)))
  change |mean F y d| ≤ _ at hs
  linarith only [hs,(abs_sub_abs_le_abs_sub _ _).trans hu]

end DeGregorio.Window
