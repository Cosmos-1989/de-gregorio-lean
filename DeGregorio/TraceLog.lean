module
public import DeGregorio.TraceWave

/-!
# The logarithmic price of a short average

The potential log(1+2/(kℓ)) accounts for both frequency ranges
at once. Its first differences dominate the squared averages
divided by the odd pressure weights.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology Finset
namespace DeGregorio.Trace

def primitive (ℓ z : ℝ) := log (1+2/(z*ℓ))
def price (ℓ : ℝ) := ℓ^2*(1+2*log (1+2/ℓ))
def modeIntegral (a ℓ : ℝ) (k : ℕ) := ∫ t in a..a+ℓ, cell k t
def expense (a ℓ : ℝ) (k : ℕ) := ‖modeIntegral a ℓ k‖^2 / (2*(k:ℝ)+1)

variable {ℓ : ℝ}

theorem price_nonneg (hl : 0 < ℓ) : 0 ≤ price ℓ := by
  have he := log_nonneg (show 1 ≤ 1+2/ℓ by exact le_add_of_nonneg_right (by positivity))
  unfold price
  positivity

theorem drop_bound (hl : 0 < ℓ) {z : ℝ} (hz : 0 < z) :
    2 / ((2+z*ℓ)*(z+1)) ≤ primitive ℓ z - primitive ℓ (z+1) := by
  rw [primitive,primitive,← log_div (by positivity) (by positivity)]
  refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  ring

theorem mode_trivial (hl : 0 < ℓ) (a : ℝ) (k : ℕ) : ‖modeIntegral a ℓ k‖ ≤ ℓ := by
  simpa only [modeIntegral,add_sub_cancel_left,abs_of_pos hl,one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a+ℓ)
      (f := cell k) (fun t _ => cell_norm k t)

theorem expense_step (hl : 0 < ℓ) (a : ℝ) {k : ℕ} (hk : 0 < k) :
    expense a ℓ k ≤ ℓ^2*2*(primitive ℓ k - primitive ℓ ((k:ℝ)+1)) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have he := mode_trivial hl a k
  have hf := (le_div_iff₀ hp).mp (cell_integral a (a+ℓ) hk)
  have hu : (2+k*ℓ)*‖modeIntegral a ℓ k‖ ≤ 4*ℓ := by
    change ‖modeIntegral a ℓ k‖ * (k:ℝ) ≤ 2 at hf
    linarith only [he,mul_le_mul_of_nonneg_right hf hl.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (drop_bound hl hp) (by positivity : 0 ≤ ℓ^2*2))
  rw [expense]
  refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (k:ℝ)+1)
    (by linarith : (k:ℝ)+1 ≤ 2*k+1)) ?_
  have hv := mul_le_mul hu he (norm_nonneg _) (by positivity)
  field_simp
  linarith only [hv]

theorem sum_expense (hl : 0 < ℓ) (a : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m+1), expense a ℓ k ≤
      ℓ^2*(1+2*(primitive ℓ 1 - primitive ℓ ((m:ℝ)+1))) := by
  induction m with
  | zero =>
    simpa [expense] using pow_le_pow_left₀ (norm_nonneg _) (mode_trivial hl a 0) 2
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have he := expense_step hl a (Nat.succ_pos m)
    rw [Nat.cast_succ] at he
    linarith only [ih,he]

theorem total_expense (hl : 0 < ℓ) (a : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, expense a ℓ k ≤ price ℓ := by
  cases m with
  | zero => simpa using price_nonneg hl
  | succ m =>
    refine (sum_expense hl a m).trans ?_
    have hp : 0 ≤ primitive ℓ ((m:ℝ)+1) := log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [price,primitive,one_mul]
    gcongr
    exact sub_le_self _ hp

end DeGregorio.Trace
