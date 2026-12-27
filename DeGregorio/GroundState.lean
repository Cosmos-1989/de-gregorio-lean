module
public import DeGregorio.Interval

/-!
# A positive solution gives a weighted form bound

Use the logarithmic derivative V of the comparison function. In the paper
p = P/J². The extra nonnegative vorticity term in the oscillator only
strengthens the estimate.
-/

@[expose] public section
open Set MeasureTheory
namespace DeGregorio.Flat

/-- Forming the logarithmic derivative only needs positivity on the interval. -/
theorem log_slope {φ ψ : ℝ → ℝ} {x p χ : ℝ}
    (hp : 0 < φ x) (hn : ψ x ≤ 0)
    (hφ : HasDerivAt φ (ψ x) x) (hψ : HasDerivAt ψ χ x)
    (hχ : 2 * χ ≤ -p * φ x) :
    (ψ x / φ x ≤ 0) ∧ ∃ d, HasDerivAt (fun y => ψ y / φ y) d x ∧
      d + (ψ x / φ x) ^ 2 ≤ -p / 2 := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg hn hp.le, _, hψ.fun_div hφ hp.ne', ?_⟩
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hχ hp.le, hχ]

/-- The term V A² at r = 0 is included in the derivative.
Its sign accounts for the one-sided hypothesis on V. -/
theorem ground_inequality {r p u a v d : ℝ}
    (hr : 0 ≤ r) (hv : v ≤ 0) (hd : d + v ^ 2 ≤ -p / 2) :
    r * p * u ^ 2 - 2 * (r * (a ^ 2 - (a - u * v) ^ 2)) ≤
      -2 * ((v + r * d) * u ^ 2 + r * v * (2 * u * a)) := by
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg u),
    mul_le_mul_of_nonneg_right hd (mul_nonneg hr (sq_nonneg u))]

/-- Formula (3.2), including its nonnegative square remainder. -/
theorem ground_state {Z : ℝ} (hZ : 0 ≤ Z) (A a p V : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 Z, HasDerivAt A (a r) r)
    (ha : ContinuousOn a (Icc 0 Z)) (hp : ContinuousOn p (Icc 0 Z))
    (hAZ : A Z = 0) (hn : ∀ r ∈ Icc 0 Z, V r ≤ 0)
    (hV : ∀ r ∈ Icc 0 Z, ∃ d, HasDerivAt V d r ∧ d + V r ^ 2 ≤ -p r / 2) :
    (∫ r in (0 : ℝ)..Z, r * p r * A r ^ 2) ≤
      2 * (∫ r in (0 : ℝ)..Z, r * (a r ^ 2 - (a r - A r * V r) ^ 2)) := by
  have cA := continuous_of_derivatives hA
  have cV : ContinuousOn V (Icc 0 Z) := by
    intro r hr
    obtain ⟨_, hd, _⟩ := hV r hr
    exact hd.continuousAt.continuousWithinAt
  have c₁ : ContinuousOn (fun r => r * p r * A r ^ 2) (Icc 0 Z) :=
    (continuousOn_id.mul hp).mul (cA.pow 2)
  have c₂ : ContinuousOn (fun r => r * (a r ^ 2 - (a r - A r * V r) ^ 2)) (Icc 0 Z) :=
    continuousOn_id.mul ((ha.pow 2).sub ((ha.sub (cA.mul cV)).pow 2))
  have h := integral_le_boundary hZ
    (g := fun r => -2 * (r * V r * A r ^ 2))
    (f := fun r => r * p r * A r ^ 2 - 2 * (r * (a r ^ 2 - (a r - A r * V r) ^ 2)))
    (c₁.sub (continuousOn_const.mul c₂)) (fun r hr => by
      obtain ⟨d, hd, hn'⟩ := hV r hr
      refine ⟨_, (((hasDerivAt_id' r).fun_mul hd).fun_mul ((hA r hr).fun_pow 2)).const_mul (-2), ?_⟩
      simpa using ground_inequality (u := A r) (a := a r) hr.1 (hn r hr) hn')
  rw [intervalIntegral.integral_sub (c₁.intervalIntegrable_of_Icc hZ)
    ((c₂.intervalIntegrable_of_Icc hZ).const_mul 2), intervalIntegral.integral_const_mul, hAZ] at h
  linarith

/-- Young's inequality with the constants fixed by pressure curvature.
The estimate is valid even if one of the diagonal terms vanishes. -/
theorem pressure_young {p L X : ℝ} (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hX : X ^ 2 ≤ 2 / 3 * p * L) (u : ℝ) :
    -(p * u ^ 2 / 5 + 5 / 6 * L) ≤ u * X := by
  have hsq : (u * X) ^ 2 ≤ (p * u ^ 2 / 5 + 5 / 6 * L) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hX (sq_nonneg u),
      sq_nonneg (p * u ^ 2 / 5 - 5 / 6 * L)]
  have h := (sq_le_sq.mp hsq)
  rw [abs_of_nonneg (show 0 ≤ p * u ^ 2 / 5 + 5 / 6 * L by positivity)] at h
  exact (abs_le.mp h).1

end DeGregorio.Flat
