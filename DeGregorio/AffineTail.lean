module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Positive Gram form for piecewise affine Fourier tails

For coefficients aₙ and bₙ, integrate four times r times the square of
the sum of aₙ + bₙr over n ≥ r. Instead of managing endpoints of the step
functions, use the polynomial primitive on each unit interval. Its increment
is a sum of rank-one positive forms. The first interval gives the trace
constant 2/9, i.e. 1/18 with the factor four removed.
-/

@[expose] public section
open Finset
namespace DeGregorio.Pressure

/-- The primitive of 4r(a+br)(c+dr) with value zero at zero. -/
noncomputable def primitive (a b c d t : ℝ) :=
  2 * t ^ 2 * a * c + 4 / 3 * t ^ 3 * (a * d + b * c) + t ^ 4 * b * d

private noncomputable def increment (k a b c d : ℝ) :=
  4 * k * ((a + b / 2) * (c + d / 2)) + k / 3 * (b * d) +
    2 / 9 * (a * c) + (b + 4 / 3 * a) * (d + 4 / 3 * c)

private theorem primitive_step (k a b c d : ℝ) :
    primitive a b c d (k + 1) = primitive a b c d k +
      increment k (a + k * b) b (c + k * d) d := by
  unfold primitive increment
  ring

private theorem cutoff_step (k n m : ℕ) (a b c d : ℝ) :
    primitive a b c d (min (k + 1) (min n m) : ℕ) =
    primitive a b c d (min k (min n m) : ℕ) +
    increment k (if k < n then a + k * b else 0) (if k < n then b else 0)
      (if k < m then c + k * d else 0) (if k < m then d else 0) := by
  by_cases hn : k < n
  · by_cases hm : k < m
    · have h : k < min n m := lt_min hn hm
      rw [min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le]
      simpa only [hn, hm, ↓reduceIte, Nat.cast_succ] using
        (primitive_step (k : ℝ) a b c d)
    · have h : min n m ≤ k := (min_le_right _ _).trans (le_of_not_gt hm)
      rw [min_eq_right (h.trans (Nat.le_succ k)), min_eq_right h]
      simp [hm, increment]
  · have h : min n m ≤ k := (min_le_left _ _).trans (le_of_not_gt hn)
    rw [min_eq_right (h.trans (Nat.le_succ k)), min_eq_right h]
    simp [hn, increment]

private noncomputable def prefixGram (s : Finset ℕ) (a b : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ s, ∑ m ∈ s,
    primitive (a n) (b n) (a m) (b m) (min k (min n m) : ℕ)

private theorem sum_increment (s : Finset ℕ) (k : ℝ) (a b : ℕ → ℝ) :
    (∑ n ∈ s, ∑ m ∈ s, increment k (a n) (b n) (a m) (b m)) =
      4 * k * (∑ n ∈ s, (a n + b n / 2)) ^ 2 +
      k / 3 * (∑ n ∈ s, b n) ^ 2 +
      2 / 9 * (∑ n ∈ s, a n) ^ 2 + (∑ n ∈ s, (b n + 4 / 3 * a n)) ^ 2 := by
  unfold increment
  simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private theorem prefix_step (s : Finset ℕ) (a b : ℕ → ℝ) (k : ℕ) :
    2 / 9 * (∑ n ∈ s, if k < n then a n + k * b n else 0) ^ 2 + prefixGram s a b k ≤
      prefixGram s a b (k + 1) := by
  let A := fun n => if k < n then a n + k * b n else 0
  let B := fun n => if k < n then b n else 0
  have h := sum_increment s (k : ℝ) A B
  have h₁ : 0 ≤ 4 * (k : ℝ) * (∑ n ∈ s, (A n + B n / 2)) ^ 2 := by positivity
  have h₂ : 0 ≤ (k : ℝ) / 3 * (∑ n ∈ s, B n) ^ 2 := by positivity
  have h₃ := sq_nonneg (∑ n ∈ s, (B n + 4 / 3 * A n))
  have he : prefixGram s a b (k + 1) = prefixGram s a b k +
      ∑ n ∈ s, ∑ m ∈ s, increment k (A n) (B n) (A m) (B m) := by
    simp only [prefixGram, cutoff_step, sum_add_distrib, A, B]
  rw [he, h]
  change 2 / 9 * (∑ n ∈ s, A n) ^ 2 + _ ≤ _
  linarith only [h₁, h₂, h₃]

/-- Discrete expansion of the integral of four times r times the squared affine tail. -/
noncomputable def gram (s : Finset ℕ) (a b : ℕ → ℝ) :=
  ∑ n ∈ s, ∑ m ∈ s, primitive (a n) (b n) (a m) (b m) (min n m : ℕ)

/-- A trace inequality for arbitrary finite sets of positive frequencies. -/
theorem trace_bound (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (a b : ℕ → ℝ) :
    2 / 9 * (∑ n ∈ s, a n) ^ 2 ≤ gram s a b := by
  have mono : Monotone (prefixGram s a b) := by
    apply monotone_nat_of_le_succ
    intro k
    exact le_trans (le_add_of_nonneg_left (by positivity)) (prefix_step s a b k)
  have ht := prefix_step s a b 0
  have h₀ : prefixGram s a b 0 = 0 := by simp [prefixGram, primitive]
  have h₁ : (∑ n ∈ s, if 0 < n then a n + ((0 : ℕ) : ℝ) * b n else 0) =
      ∑ n ∈ s, a n := sum_congr rfl (fun n hn => by simp [hs n hn])
  rw [h₀, h₁, add_zero] at ht
  let N := s.sup id + 1
  have he : prefixGram s a b N = gram s a b := by
    refine sum_congr rfl fun n hn => sum_congr rfl fun m _ => ?_
    have h : n ≤ s.sup id := le_sup (f := id) hn
    rw [min_eq_right ((min_le_left n m).trans (h.trans (Nat.le_succ _)))]
  rw [← he]
  exact ht.trans (mono (Nat.succ_le_succ (Nat.zero_le _)))

end DeGregorio.Pressure
