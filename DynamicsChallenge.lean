module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth dynamics of the periodic De Gregorio equation

The multiplier is specified at every integer frequency. The transport
equation uses the spatial derivative of a normalized real velocity.
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace DeGregorio

/-- Theorem 1.1, uniqueness of smooth solutions. -/
theorem uniqueness (T : ℝ) (w u v r : ℝ → ℝ → ℝ) :
    let solves := fun (f g : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry f) ∧ ContDiff ℝ ∞ (Function.uncurry g) ∧
      (∀ t, Function.Periodic (f t) (2 * π)) ∧ (∀ t, Function.Periodic (g t) (2 * π)) ∧
      ∀ t ∈ uIcc 0 T, (∫ x in (0 : ℝ)..(2 * π), g t x) = 0 ∧
        (∀ᶠ s in nhds t, ∀ n : ℤ,
          AddCircle.fourierCoeffOn two_pi_pos (fun y => ((deriv (g s) y : ℝ) : ℂ)) n =
          (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
            AddCircle.fourierCoeffOn two_pi_pos (fun y => (f s y : ℂ)) n) ∧
        ∀ x, deriv (fun s => f s x) t + g t x * deriv (f t) x = deriv (g t) x * f t x
    solves w u → solves v r → w 0 = v 0 → w T = v T ∧ u T = r T := by sorry

end DeGregorio

namespace DeGregorio.Pressure

/-- Equation (2.1), material derivative of the strain. -/
theorem strain_evolution (w u : ℝ → ℝ → ℝ) (t x : ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pw : ∀ s, Function.Periodic (w s) (2 * π)) (pu : ∀ s, Function.Periodic (u s) (2 * π))
    (hh : ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv (u s) y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w s y : ℂ)) n)
    (he : ∀ y, deriv (fun s => w s y) t + u t y * deriv (w t) y = deriv (u t) y * w t y) :
    let U := fun n : ℕ => AddCircle.fourierCoeffOn two_pi_pos (fun y => (u t y : ℂ)) n
    let a := fun n : ℕ => (U n).re * cos (n * x) - (U n).im * sin (n * x)
    let b := fun n : ℕ => (U n).re * sin (n * x) + (U n).im * cos (n * x)
    let P := ∑' k : ℕ, 2 * (2 * (k : ℝ) + 1) *
      ((∑' n : ℕ, if k < n then a n else 0) ^ 2 + (∑' n : ℕ, if k < n then b n else 0) ^ 2)
    let q := fun s => deriv (u s)
    let m := 1 / (2 * π) * ∫ y in (0 : ℝ)..(2 * π), w t y
    deriv (fun s => q s x) t + u t x * deriv (q t) x =
      (q t x ^ 2 - w t x ^ 2 + m ^ 2) / 2 - P ∧
    HasDerivAt (fun s => ∫ y in (0 : ℝ)..(2 * π), w s y) 0 t := by sorry

end DeGregorio.Pressure

namespace DeGregorio

/-- Theorem 1.1, a single harmonic and the constant mode. -/
theorem travelling_wave {n : ℕ} (hn : 0 < n) (m A θ : ℝ) :
    let w := fun t x : ℝ => m + A * cos (n * x + (θ - m * t))
    let u := fun t x : ℝ => (-A / n) * cos (n * x + (θ - m * t))
    ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
    (∀ t, Function.Periodic (w t) (2 * π)) ∧ (∀ t, Function.Periodic (u t) (2 * π)) ∧
    (∀ x, w 0 x = m + A * cos (n * x + θ)) ∧
    ∀ t, (∫ x in (0 : ℝ)..(2 * π), u t x) = 0 ∧
      (∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun y => ((deriv (u t) y : ℝ) : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (w t y : ℂ)) k) ∧
      ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x = deriv (u t) x * w t x := by sorry

end DeGregorio
