module
public import DeGregorio.Cuts
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Positivity on the circle and the simultaneous comparison at a frequency

A point is represented in the closed period interval. Both endpoints
represent the same point. Neither injectivity nor separation is assumed.
-/

@[expose] public section
open Finset Real Set
namespace DeGregorio.Mixed

/-- Shorter arc distance on a circle of circumference 2L. -/
noncomputable def circleDist (L x y : ℝ) : ℝ := min |x - y| (2 * L - |x - y|)

private noncomputable def fold (L x : ℝ) := if x ≤ L then x else x - L
private noncomputable def half (L x : ℝ) := decide (x ≤ L)

private theorem folded {L x : ℝ} (hx : x ∈ Icc 0 (2 * L)) : fold L x ∈ Icc 0 L := by
  unfold fold
  split
  · exact ⟨hx.1, by assumption⟩
  · exact ⟨by linarith, by linarith [hx.2]⟩

private theorem dist_folded {L x y : ℝ} (hx : x ∈ Icc 0 (2 * L)) (hy : y ∈ Icc 0 (2 * L)) :
    circleDist L x y = if half L x = half L y then |fold L x - fold L y|
      else L - |fold L x - fold L y| := by
  have sub_max (c u v : ℝ) : c - max u v = min (c-u) (c-v) := by
    rcases le_total u v with h|h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  have h₁ := hx.1
  have h₂ := hx.2
  have h₃ := hy.1
  have h₄ := hy.2
  unfold circleDist fold half
  by_cases a : x ≤ L <;> by_cases b : y ≤ L
  · have h : |x - y| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    simp [a, b, min_eq_left (show |x-y| ≤ 2 * L - |x-y| by linarith)]
  · simp only [a, b, decide_true, decide_false, reduceCtorEq, ↓reduceIte,
      abs_of_nonpos (show x - y ≤ 0 by linarith)]
    rw [abs_eq_max_neg, sub_max]
    congr 1 <;> ring
  · simp only [a, b, decide_true, decide_false, reduceCtorEq, ↓reduceIte,
      abs_of_nonneg (show 0 ≤ x - y by linarith)]
    rw [abs_eq_max_neg, sub_max, min_comm]
    congr 1 <;> ring
  · have h : |x - y| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    simp [a, b, min_eq_left (show |x-y| ≤ 2 * L - |x-y| by linarith)]

variable {ι : Type*} [Fintype ι]

/-- Positivity of the exponential of minus circular distance, for any
finite list of points. The length of a half circle need not be π. -/
theorem circle_positive {L ξ : ℝ} (hL : 0 ≤ L) (hξ : 0 ≤ ξ)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Icc 0 (2 * L)) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, exp (-ξ * circleDist L (x i) (x j)) * a i * a j := by
  let t := fun i => fold L (x i)
  let b := fun i => half L (x i)
  have h := Cuts.partial_positive t b (fun i => (folded (hx i)).1) hξ hL a
  have he i j : Cuts.partialDist t b L i j = circleDist L (x i) (x j) := by
    unfold Cuts.partialDist t b
    rw [min_eq_left (folded (hx i)).2, min_eq_left (folded (hx j)).2, dist_folded (hx i) (hx j)]
  simpa only [he] using h

/-- Cauchy's comparison for a positive symmetric kernel on signed vectors. -/
theorem compare {E : ι → ι → ℝ} (hp : Cuts.Positive E) (hs : ∀ i j, E i j = E j i)
    (a b : ι → ℝ) :
    (∑ i, ∑ j, E i j * a i * b j) ≤
    ((∑ i, ∑ j, E i j * a i * a j) + (∑ i, ∑ j, E i j * b i * b j)) / 2 := by
  have hc : (∑ i, ∑ j, E i j * b i * a j) = ∑ i, ∑ j, E i j * a i * b j := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  have h := hp (fun i => a i - b i)
  simp only [mul_sub, sub_mul, sum_sub_distrib] at h
  linarith only [h, hc]

/-- A mask can be nonsymmetric. Take absolute values before completing
the matrix, and use each diagonal entry only once. -/
theorem masked_comparison {E : ι → ι → ℝ} (hp : Cuts.Positive E) (hs : ∀ i j, E i j = E j i)
    (hn : ∀ i j, 0 ≤ E i j) (mask : ι → ι → Bool) (a b : ι → ℝ) :
    (∑ i, ∑ j, if mask i j then E i j * a i * b j else 0) ≤
    ((∑ i, ∑ j, E i j * |a i| * |a j|) + (∑ i, ∑ j, E i j * |b i| * |b j|)) / 2 := by
  refine le_trans ?_ (compare hp hs (fun i => |a i|) (fun i => |b i|))
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · simpa only [abs_mul, abs_of_nonneg (hn i j)] using le_abs_self (E i j * a i * b j)
  · exact mul_nonneg (mul_nonneg (hn i j) (abs_nonneg _)) (abs_nonneg _)

/-- Directed separation in the positive orientation, before taking the shorter arc. -/
noncomputable def directed (x y : ℝ) := if x ≤ y then y - x else 2 * π + y - x

theorem near_eq {x y : ℝ} (h : directed x y < 1) : directed x y = circleDist π x y := by
  unfold directed at *
  unfold circleDist
  split <;> rename_i hy
  · rw [ite_eq_left hy] at h
    rw [abs_of_nonpos (by linarith : x - y ≤ 0), min_eq_left (by linarith [pi_gt_three])]
    ring
  · rw [ite_eq_right hy] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y), min_eq_right (by linarith [pi_gt_three])]
    ring

/-- The full inequality at one Laplace frequency in Lemma 10.1.
The sum on the left retains only directed separations strictly below one. -/
theorem simultaneous {ξ : ℝ} (hξ : 0 ≤ ξ) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (2 * π)) (a b : ι → ℝ) :
    (∑ i, ∑ j, if directed (x i) (x j) < 1 then
      exp (-ξ * directed (x i) (x j)) * a i * b j else 0) ≤
    ((∑ i, ∑ j, exp (-ξ * circleDist π (x i) (x j)) * |a i| * |a j|) +
     (∑ i, ∑ j, exp (-ξ * circleDist π (x i) (x j)) * |b i| * |b j|)) / 2 := by
  let E := fun i j => exp (-ξ * circleDist π (x i) (x j))
  have hp : Cuts.Positive E := circle_positive pi_pos.le hξ x hx
  have hs : ∀ i j, E i j = E j i := by
    intro i j
    unfold E circleDist
    rw [abs_sub_comm (x i) (x j)]
  refine le_trans (le_of_eq ?_) (masked_comparison hp hs (fun _ _ => (exp_pos _).le)
    (fun i j => decide (directed (x i) (x j) < 1)) a b)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : directed (x i) (x j) < 1
  · simp only [h, decide_true, ↓reduceIte, E]
    rw [near_eq h]
  · simp [h]

end DeGregorio.Mixed
