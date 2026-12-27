module
public import DeGregorio.HilbertSquare

/-!
# Selecting the opposite-frequency pairs in the pressure

In the transport commutator the ordered symbol vanishes in the two
same-sign quadrants. In the other quadrants its sum over the two orders
is twice the square of the smaller absolute frequency. This also handles
equal absolute frequencies, for which the output mode is zero.
-/

@[expose] public section
noncomputable section
namespace DeGregorio.Fourier

def advSymbol (n j : ℤ) : ℂ :=
  (hilbertSymbol (n+j) - hilbertSymbol j) * hilbertSymbol j * (j : ℂ) ^ 2

theorem adv_neg (n j : ℤ) : advSymbol (-n) (-j) = advSymbol n j := by
  rw [advSymbol, advSymbol, ← neg_add, symbol_odd, symbol_odd, Int.cast_neg]
  ring

theorem adv_zero (n : ℤ) : advSymbol 0 n = 0 ∧ advSymbol n 0 = 0 := by
  simp [advSymbol]

theorem adv_same (n j : ℕ) : advSymbol n j = 0 := by
  by_cases hj : j = 0
  · simp [hj, advSymbol]
  rw [advSymbol, symbol_pos (by omega : 0 < (n : ℤ) + j),
    symbol_pos (by omega : 0 < (j : ℤ)), sub_self, zero_mul, zero_mul]

private theorem adv_gt {n j : ℕ} (h : j < n) :
    advSymbol n (-j) + advSymbol (-j) n = 2 * (j : ℂ) ^ 2 := by
  by_cases hj : j = 0
  · simp [hj, advSymbol]
  unfold advSymbol
  rw [symbol_pos (by omega : 0 < (n : ℤ) + -j),
    symbol_pos (by omega : 0 < -(j : ℤ) + n), symbol_neg (by omega : -(j : ℤ) < 0),
    symbol_pos (by omega : 0 < (n : ℤ)), Int.cast_neg, Int.cast_natCast]
  linear_combination -2 * (j : ℂ) ^ 2 * Complex.I_sq

private theorem adv_eq (n : ℕ) : advSymbol n (-n) + advSymbol (-n) n = 2 * (n : ℂ) ^ 2 := by
  by_cases hn : n = 0
  · simp [hn, advSymbol]
  unfold advSymbol
  rw [add_neg_cancel, neg_add_cancel, symbol_zero, symbol_neg (by omega : -(n : ℤ) < 0),
    symbol_pos (by omega : 0 < (n : ℤ)), Int.cast_neg, Int.cast_natCast]
  linear_combination -2 * (n : ℂ) ^ 2 * Complex.I_sq

theorem adv_opposite (n j : ℕ) :
    advSymbol n (-j) + advSymbol (-j) n = 2 * (↑(min n j) : ℂ) ^ 2 := by
  rcases lt_trichotomy j n with h|h|h
  · rw [min_eq_right h.le]
    exact adv_gt h
  · subst j
    rw [min_self]
    exact adv_eq _
  · rw [min_eq_left h.le, ← adv_neg n (-j), ← adv_neg (-j) n, neg_neg, add_comm]
    exact adv_gt h

theorem gradient_coeff {u w : ℝ → ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
    (hh : Hilbert w (deriv u)) (n : ℤ) :
    coeff (deriv w) n = hilbertSymbol n * (n : ℂ) ^ 2 * coeff u n := by
  by_cases hn : n = 0
  · simp [hn, derivative hw]
  have he : hilbertSymbol n * coeff (deriv w) n = - (n : ℂ) ^ 2 * coeff u n := by
    rw [derivative hw]
    have hc := hh n
    rw [derivative hu] at hc
    rw [mul_left_comm, ← hc]
    linear_combination (n : ℂ) ^ 2 * coeff u n * Complex.I_sq
  linear_combination -hilbertSymbol n * he + coeff (deriv w) n * symbol_sq hn

private theorem split_int {f : ℤ → ℂ} (hf : Summable f) (hz : f 0 = 0) :
    (∑' i : ℤ, f i) = ∑' n : ℕ, (f n + f (-n)) := by
  simpa only [hz, add_zero] using hf.hasSum.nat_add_neg.tsum_eq.symm

theorem quadrants {a : Pairs} (ha : Summable a)
    (hl : ∀ k, a (0,k) = 0) (hr : ∀ i, a (i,0) = 0) :
    (∑' z, a z) = ∑' i : ℕ, ∑' j : ℕ,
      ((a (i,j) + a (i,-j)) + (a (-i,j) + a (-i,-j))) := by
  rw [ha.tsum_prod, split_int ha.prod (by simp [hl])]
  refine tsum_congr fun i => ?_
  have hp (n : ℤ) : Summable (fun j : ℕ => a (n,j) + a (n,-j)) :=
    (ha.prod_factor n).hasSum.nat_add_neg.summable
  rw [split_int (ha.prod_factor i) (hr _), split_int (ha.prod_factor (-i)) (hr _),
    (hp i).tsum_add (hp (-i))]

end DeGregorio.Fourier
