module
public import DeGregorio.FourierPairs

/-!
# The square identity with the mean correction

The symbol of the periodic Hilbert transform obeys a two-frequency
identity. The exceptional pair (0,0) contributes the square of the mean.
-/

@[expose] public section
noncomputable section
open Real
namespace DeGregorio.Fourier

theorem symbol_zero : hilbertSymbol 0 = 0 := by simp [hilbertSymbol]

theorem symbol_pos {n : ℤ} (h : 0 < n) : hilbertSymbol n = -Complex.I := by
  simp [hilbertSymbol, h]

theorem symbol_neg {n : ℤ} (h : n < 0) : hilbertSymbol n = Complex.I := by
  simp [hilbertSymbol, h, h.not_gt]

theorem symbol_odd (n : ℤ) : hilbertSymbol (-n) = -hilbertSymbol n := by
  rcases lt_trichotomy n 0 with h|h|h
  · rw [symbol_neg h, symbol_pos (neg_pos.mpr h)]
  · simp [h, symbol_zero]
  · rw [symbol_pos h, symbol_neg (neg_neg_of_pos h), neg_neg]

theorem symbol_sq {n : ℤ} (hn : n ≠ 0) : hilbertSymbol n ^ 2 = -1 := by
  rcases lt_or_gt_of_ne hn with hn|hn
  · rw [symbol_neg hn, Complex.I_sq]
  · rw [symbol_pos hn, neg_sq, Complex.I_sq]

theorem square_symbol (n j : ℤ) :
    hilbertSymbol (n+j) * (hilbertSymbol n + hilbertSymbol j) =
    hilbertSymbol n * hilbertSymbol j - 1 + (if (n,j) = (0,0) then 1 else 0) := by
  by_cases hn : n = 0
  · subst n
    by_cases hj : j = 0
    · simp [hj, symbol_zero]
    · simp [symbol_zero, hj, ← sq, symbol_sq hj]
  by_cases hj : j = 0
  · subst j
    simp [symbol_zero, hn, ← sq, symbol_sq hn]
  simp only [Prod.mk.injEq, hn, false_and, ite_false, add_zero]
  rcases lt_or_gt_of_ne hn with hn|hn <;> rcases lt_or_gt_of_ne hj with hj|hj
  · rw [symbol_neg hn, symbol_neg hj, symbol_neg (add_neg hn hj), mul_add, Complex.I_mul_I]
    ring
  · simp [symbol_neg hn, symbol_pos hj, Complex.I_mul_I]
  · simp [symbol_pos hn, symbol_neg hj, Complex.I_mul_I]
  · rw [symbol_pos hn, symbol_pos hj, symbol_pos (add_pos hn hj), mul_add,
      neg_mul_neg, Complex.I_mul_I]
    ring

def mean (f : ℝ → ℝ) : ℝ := (coeff f 0).re

theorem mean_coeff (f : ℝ → ℝ) : (mean f : ℂ) = coeff f 0 := by
  rw [mean, zero, Complex.ofReal_re]

theorem mean_integral (f : ℝ → ℝ) : mean f = (1 / (2 * π)) * ∫ x in (0 : ℝ)..(2 * π), f x := by
  rw [mean, zero, Complex.ofReal_re]

private theorem zero_pair (w : ℝ → ℝ) (x : ℝ) (z : ℤ × ℤ) :
    (if z = (0,0) then (coeff w 0) ^ 2 else 0) =
      (if z = (0,0) then 1 else 0) * (coeff w z.1 * coeff w z.2 * basis (total z) x) := by
  by_cases h : z = (0,0)
  · simp [h, total, basis_zero, sq]
  · simp [h]

theorem square_term {w q : ℝ → ℝ} (hh : Hilbert w q) (x : ℝ) (z : ℤ × ℤ) :
    wave (transformed (times q w)) x z + wave (transformed (times q w)) x z.swap =
    wave (times q q) x z - wave (times w w) x z +
      (if z = (0,0) then (coeff w 0) ^ 2 else 0) := by
  rw [zero_pair w x z]
  rcases z with ⟨n,j⟩
  simp only [wave, transformed, times, total, Prod.swap_prod_mk, hh n, hh j, add_comm j n]
  linear_combination (coeff w n * coeff w j * basis (n+j) x) * square_symbol n j

theorem square_sum {w q : ℝ → ℝ} (hw : SmoothDatum w) (hq : SmoothDatum q) (hh : Hilbert w q)
    (x : ℝ) :
    HasSum (wave (transformed (times q w)) x)
      (((q x ^ 2 - w x ^ 2 + mean w ^ 2) / 2 : ℝ) : ℂ) := by
  have hs := wave_summable (transformed_summable (product hq hw).summable) x
  have ht := (((product hq hq).sum x).sub ((product hw hw).sum x)).add
    (hasSum_ite_eq ((0,0) : ℤ × ℤ) (coeff w 0 ^ 2))
  have he := (symmetrize hs.hasSum).unique (ht.congr_fun (square_term hh x))
  apply hs.hasSum_iff.mpr
  push_cast at he ⊢
  rw [mean_coeff]
  linear_combination he / 2

end DeGregorio.Fourier
