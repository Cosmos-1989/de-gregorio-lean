module
public import DeGregorio.AffineTail
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Pressure curvature on Fourier coefficients

At one point aₙ and bₙ are the real and imaginary parts of uₙ exp(inx).
The coefficient min(n,m)² is the sum of the odd weights up to min(n,m).
We prove positivity for all real two-component tests, then extract both
inequalities from the same Gram form.
-/

@[expose] public section
open Finset
namespace DeGregorio.Pressure

def valEntry (n m : ℕ) (a b c d : ℝ) : ℝ :=
  2 * ((min n m : ℕ) : ℝ) ^ 2 * (a * c + b * d)

def dxEntry (n m : ℕ) (a b c d : ℝ) : ℝ :=
  -2 * ((min n m : ℕ) : ℝ) ^ 2 * ((n : ℝ) - m) * (b * c - a * d)

def curvatureEntry (n m : ℕ) (a b c d : ℝ) : ℝ :=
  2 * ((n : ℝ) ^ 2 * (m : ℝ) ^ 2 - ((n : ℝ) - m) ^ 2 * ((min n m : ℕ) : ℝ) ^ 2) *
    (a * c + b * d)

def value (s : Finset ℕ) (a b : ℕ → ℝ) :=
  ∑ n ∈ s, ∑ m ∈ s, valEntry n m (a n) (b n) (a m) (b m)

def gradient (s : Finset ℕ) (a b : ℕ → ℝ) :=
  ∑ n ∈ s, ∑ m ∈ s, dxEntry n m (a n) (b n) (a m) (b m)

def curvature (s : Finset ℕ) (a b : ℕ → ℝ) :=
  ∑ n ∈ s, ∑ m ∈ s, curvatureEntry n m (a n) (b n) (a m) (b m)

def strain (s : Finset ℕ) (b : ℕ → ℝ) := -2 * ∑ n ∈ s, (n : ℝ) * b n

private theorem gram_entry (n m : ℕ) (a b c d X Y : ℝ) :
    primitive (X * a - 2 * Y * n * b) (2 * Y * b)
      (X * c - 2 * Y * m * d) (2 * Y * d) (min n m : ℕ) +
    primitive (X * b + 2 * Y * n * a) (-2 * Y * a)
      (X * d + 2 * Y * m * c) (-2 * Y * c) (min n m : ℕ) =
    X ^ 2 * valEntry n m a b c d + 2 * X * Y * dxEntry n m a b c d +
      (2 / 3 * Y ^ 2) * curvatureEntry n m a b c d := by
  unfold primitive valEntry dxEntry curvatureEntry
  rcases le_total n m with h|h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

theorem gram_representation (s : Finset ℕ) (a b : ℕ → ℝ) (X Y : ℝ) :
    gram s (fun n => X * a n - 2 * Y * n * b n) (fun n => 2 * Y * b n) +
    gram s (fun n => X * b n + 2 * Y * n * a n) (fun n => -2 * Y * a n) =
    X ^ 2 * value s a b + 2 * X * Y * gradient s a b + (2 / 3 * Y ^ 2) * curvature s a b := by
  unfold gram value gradient curvature
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ =>
    gram_entry n m (a n) (b n) (a m) (b m) X Y

theorem positive_form (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (a b : ℕ → ℝ) (X Y : ℝ) :
    2 / 9 * (∑ n ∈ s, (X * a n - 2 * Y * n * b n)) ^ 2 ≤
      X ^ 2 * value s a b + 2 * X * Y * gradient s a b + (2 / 3 * Y ^ 2) * curvature s a b := by
  rw [← gram_representation]
  refine le_add_of_le_of_nonneg (trace_bound s hs _ _) ?_
  exact le_trans (by positivity) (trace_bound s hs _ _)

/-- Both estimates of Lemma 2.1, for an arbitrary finite set of positive modes.
There is no constant depending on the truncation or on the coefficient vector. -/
theorem spectral_curvature (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (a b : ℕ → ℝ) :
    0 ≤ value s a b ∧ strain s b ^ 2 / 3 ≤ curvature s a b ∧
    gradient s a b ^ 2 ≤ 2 / 3 * value s a b * curvature s a b := by
  have hn (X Y : ℝ) : 0 ≤ X ^ 2 * value s a b + 2 * X * Y * gradient s a b +
      (2 / 3 * Y ^ 2) * curvature s a b :=
    le_trans (by positivity) (positive_form s hs a b X Y)
  refine ⟨by simpa using hn 1 0, ?_, ?_⟩
  · have h := positive_form s hs a b 0 1
    have he : (∑ n ∈ s, (0 * a n - 2 * 1 * n * b n)) = strain s b := by
      unfold strain
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [he] at h
    linarith only [h]
  · have ha : ∀ x : ℝ, 0 ≤ value s a b * (x * x) + (2 * gradient s a b) * x +
        2 / 3 * curvature s a b := fun x => by linarith only [hn x 1]
    have h := discrim_le_zero ha
    unfold discrim at h
    linarith only [h]

end DeGregorio.Pressure
