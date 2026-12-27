module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The dissipation symbol, kernels and profile forms

Keep the entire public vocabulary together. This also keeps the names of
the implicit proofs attached to real numerals stable across compilations
of the independent statement file and the solution.
-/

@[expose] public section
open Real MeasureTheory

namespace DeGregorio.Symbol

/-- Dissipation multiplier in the logarithmic coordinate. -/
noncomputable def mu (z : ℝ) := 2 * π * z * tanh (π * z)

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

end DeGregorio.Mixed
