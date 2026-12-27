module
public import DeGregorio.Equation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Tactic.Linarith

/-! # Extending a smooth trajectory off a closed time interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin

open scoped ContDiff ComplexConjugate

/-- Keep the identity on a neighborhood of a smaller closed interval. -/
theorem clamp {r s : ℝ} (hr : 0 < r) (hs : r < s) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
      (∀ x, c x ∈ Ioo (-s) s) ∧ (∀ x ∈ Icc (-r) r, c =ᶠ[𝓝 x] id) := by
  let b : ContDiffBump (0:ℝ) := ⟨(r+s)/2,s,by linarith,by linarith⟩
  refine ⟨fun t => b t * t, b.contDiff.mul contDiff_id, ?_, ?_⟩
  · intro t
    change -s < b t*t ∧ b t*t < s
    rw [← abs_lt]
    rcases lt_or_ge |t| s with ht|ht
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt ht
    · have h : b t = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right,Real.norm_eq_abs]
        exact ht)
      rw [h,zero_mul,abs_zero]
      linarith
  · intro x hx
    have h : x ∈ Ioo (-((r+s)/2)) ((r+s)/2) := by
      constructor <;> linarith [hx.1,hx.2]
    filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
    rw [b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      exact (abs_lt.mpr hy).le),one_mul]
    rfl

end DeGregorio.Galerkin
