module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Selected analytic estimates for the periodic De Gregorio equation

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

open Real MeasureTheory

namespace DeGregorio.Symbol

/-- Dissipation multiplier in the logarithmic coordinate. -/
noncomputable def mu (z : ℝ) := 2 * π * z * tanh (π * z)

/-- Comparison after the zero-frequency cancellation of Section 7. -/
theorem signed_multiplier (z : ℝ) :
    π * ((z ^ 2 + 9 / 4) * (1 + 4 * z ^ 2) - 3 / 4 * (3 + 4 * z ^ 2)) / cosh (π * z) ≤
      2 * (7 / (4 * π)) * mu z := by sorry

/-- The diagonal contribution of one profile in Section 10. -/
theorem diagonal (z : ℝ) :
    (π * z ^ 2 * (10 - 4 * (99 / 100) + 4 * z ^ 2) / cosh (π * z)) / 2 ≤
      151 / (100 * π) * mu z := by sorry

end DeGregorio.Symbol

namespace DeGregorio.Mixed

/-- The one-sided moment kernel. -/
noncomputable def K (r y : ℝ) :=
  (log (1 + r / y) - r / (r + y)) / r ^ 3

/-- The shifted kernel on the two densities at c = 99/100. -/
noncomputable def J (r s h : ℝ) :=
  8 / (r + s + h) ^ 3 - 2 * (99 / 100) * (K r (s + h) + K s (r + h))

/-- Basic homogeneous kernel. -/
noncomputable def W (r s h : ℝ) := √(r * s) / (r + s + h)

/-- The comparison kernel on logarithmic derivatives. -/
noncomputable def G (r s h : ℝ) := 8 * W r s h ^ 3 + (9 - 4 * (99 / 100)) * W r s h

/-- Inequality (10.2) starting with the actual density kernel. -/
theorem differential_majorization {r s h : ℝ} (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    (r * s) ^ 2 * √(r * s) * deriv (fun x => deriv (fun y => J x y h) s) r <
      r * deriv (fun x => s * deriv (fun y => G x y h) s) r := by sorry

/-- Shorter arc distance on the period interval [0,2L]. -/
noncomputable def circleDist (L x y : ℝ) : ℝ := min |x - y| (2 * L - |x - y|)

/-- Positive directed separation used to select interacting pairs. -/
noncomputable def directed (x y : ℝ) := if x ≤ y then y - x else 2 * π + y - x

/-- The Laplace pulse of one ray. -/
noncomputable def pulse (k ξ r : ℝ) := (ξ * r) ^ (k / 2) * exp (-(ξ * r))

/-- Laplace amplitude of a signed profile in logarithmic coordinates. -/
noncomputable def amplitude (f : ℝ → ℝ) (k ξ : ℝ) : ℝ :=
  ∫ u : ℝ, f u * pulse k ξ (exp u)

/-- Lebesgue measure in both logarithmic coordinates. -/
noncomputable abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)

/-- Bilinear form on profiles at directed separation h. -/
noncomputable def rayForm (f g : ℝ → ℝ) (k h : ℝ) :=
  ∫ z : ℝ × ℝ, f z.1 * g z.2 * W (exp z.1) (exp z.2) h ^ k ∂plane

/-- Same-sign cost with absolute values taken after the Laplace transform. -/
noncomputable def cost (f g : ℝ → ℝ) (k h ξ : ℝ) :=
  exp (-ξ * h) * |amplitude f k ξ| * |amplitude g k ξ| / (Gamma k * ξ)

/-- Diagonal entries return to the original form. -/
theorem diagonal_exact {f : ℝ → ℝ} (mf : Measurable f)
    (hf : Integrable f) {k : ℝ} (hk : 0 < k) :
    (∫ ξ in Ioi (0 : ℝ), cost f f k 0 ξ) = rayForm f f k 0 := by sorry

variable {ι : Type*} [Fintype ι]

/-- All centers can be tested with any signed vector. -/
theorem circle_positive {L ξ : ℝ} (hL : 0 ≤ L) (hξ : 0 ≤ ξ)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Icc 0 (2 * L)) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, exp (-ξ * circleDist L (x i) (x j)) * a i * a j := by sorry

/-- Simultaneous comparison after integrating the frequency. The left sum
uses directed separations. The right sums use all ordered pairs. -/
theorem profile_comparison {k : ℝ} (hk : 0 < k) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (2 * π)) (f g : ι → ℝ → ℝ)
    (mf : ∀ i, Measurable (f i)) (mg : ∀ i, Measurable (g i))
    (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i)) :
    (∑ i, ∑ j, if directed (x i) (x j) < 1 then
        rayForm (f i) (g j) k (directed (x i) (x j)) else 0) ≤
      ((∑ i, ∑ j, ∫ ξ in Ioi (0 : ℝ), cost (f i) (f j) k (circleDist π (x i) (x j)) ξ) +
       (∑ i, ∑ j, ∫ ξ in Ioi (0 : ℝ), cost (g i) (g j) k (circleDist π (x i) (x j)) ξ)) / 2 := by sorry

end DeGregorio.Mixed

namespace DeGregorio.Continuation

/-- Scalar conclusion from (11.1). K is uniform in the horizon and in R. -/
theorem continuation_estimate {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (T : ℝ) (R : ℝ → ℝ), ContinuousOn R (Ico 0 T) →
      (∀ t ∈ Ico 0 T, 1 ≤ R t) →
      (∀ t ∈ Ico 0 T, R t ≤ C * (1 + R t ^ ((1999 : ℝ) / 2000) * (1 + log (R t)) ^ p +
        ∫ s in (0 : ℝ)..t, R s * (1 + log (R s)))) →
      ∀ t ∈ Ico 0 T, R t ≤ exp ((1 + log K) * exp (K * T) - 1) := by sorry

end DeGregorio.Continuation
