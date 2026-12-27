module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted pressure curvature on a single particle

Z is the endpoint of particle time. The variable r decreases as physical
time increases. A is a primitive of a with A(Z) = 0. All derivatives below
are with respect to r. The hypotheses on the trajectories are explicit.
-/

@[expose] public section
open Set

namespace DeGregorio.Flat

/-- An auxiliary radial estimate without a boundary condition at the origin. -/
theorem radial_poincare {Z : ℝ} (hZ : 0 < Z) (A a : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 Z, HasDerivAt A (a r) r)
    (ha : ContinuousOn a (Icc 0 Z)) (hAZ : A Z = 0) :
    (∫ r in (0 : ℝ)..Z, r * A r ^ 2) ≤
      Z ^ 2 / 4 * (∫ r in (0 : ℝ)..Z, r * a r ^ 2) := by sorry

/-- Equation (3.2). V is the logarithmic slope of a decreasing positive
comparison solution, and p is the pressure divided by J². -/
theorem ground_state {Z : ℝ} (hZ : 0 ≤ Z) (A a p V : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 Z, HasDerivAt A (a r) r)
    (ha : ContinuousOn a (Icc 0 Z)) (hp : ContinuousOn p (Icc 0 Z))
    (hAZ : A Z = 0) (hn : ∀ r ∈ Icc 0 Z, V r ≤ 0)
    (hV : ∀ r ∈ Icc 0 Z, ∃ d, HasDerivAt V d r ∧ d + V r ^ 2 ≤ -p r / 2) :
    (∫ r in (0 : ℝ)..Z, r * p r * A r ^ 2) ≤
      2 * (∫ r in (0 : ℝ)..Z, r * (a r ^ 2 - (a r - A r * V r) ^ 2)) := by sorry

/-- Equation (3.3). ω is initial vorticity, k half the absolute mean,
L the pressure curvature and X the spatial pressure derivative. The variable e
is physical time remaining. The comparison function is constructed in the proof. -/
theorem particle_curvature {Z ω k : ℝ} (hZ : 0 < Z) (hω : |ω * Z| ≤ 1 / 100)
    (hk : 0 ≤ k) (A a b L P X J q e : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 Z, HasDerivAt A (a r) r) (hAZ : A Z = 0)
    (ha : ∀ r ∈ Icc 0 Z, HasDerivAt a (X r / J r + ω * b r) r)
    (cb : ContinuousOn b (Icc 0 Z)) (cL : ContinuousOn L (Icc 0 Z))
    (hP : ∀ r ∈ Icc 0 Z, 0 ≤ P r) (hL : ∀ r ∈ Icc 0 Z, 0 ≤ L r)
    (hX : ∀ r ∈ Icc 0 Z, X r ^ 2 ≤ 2 / 3 * P r * L r)
    (he : ∀ r ∈ Icc 0 Z, 0 ≤ e r ∧ k * e r ≤ 1)
    (hj : ∀ r ∈ Icc 0 Z, 0 < J r) (hq : ∀ r ∈ Icc 0 Z, 0 ≤ q r)
    (de : ∀ r ∈ Icc 0 Z, HasDerivAt e (1 / J r) r)
    (dj : ∀ r ∈ Icc 0 Z, HasDerivAt J (-q r) r)
    (dq : ∀ r ∈ Icc 0 Z, HasDerivAt q
      (-(q r ^ 2 - (ω * J r) ^ 2 + 4 * k ^ 2 - 2 * P r) / (2 * J r)) r) :
    (∫ r in (0 : ℝ)..Z, r * a r ^ 2) / 2 ≤
      100 / 239 * A 0 ^ 2 + 500 / 717 * (∫ r in (0 : ℝ)..Z, r * L r) +
      (∫ r in (0 : ℝ)..Z, r * b r ^ 2) / 478 := by sorry

end DeGregorio.Flat
