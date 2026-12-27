module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Sobolev estimates and smooth local theory -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff Classical

namespace DeGregorio.Sobolev

/-- Sections 1 and 6, third-order interpolation. -/
theorem product_estimate {M : ℝ} (h : 0 < M) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : Function.Periodic f (2*π)) (pg : Function.Periodic g (2*π))
    (hw : ∀ r ∈ Icc 0 (2*π), |f r| ≤ M) (hv : ∀ r ∈ Icc 0 (2*π), |g r| ≤ M) :
    (∫ r in (0:ℝ)..2*π, (deriv f r * deriv (deriv g) r)^2) ≤
      100*M^2*((∫ r in (0:ℝ)..2*π, deriv (deriv (deriv f)) r ^ 2) +
        ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv g)) r ^ 2) := by sorry

end DeGregorio.Sobolev

namespace DeGregorio.Sobolev

/-- Sections 1 and 6, Sobolev energy at order three. -/
theorem third_order (w u : ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pw : ∀ s, Function.Periodic (w s) (2*π)) (pu : ∀ s, Function.Periodic (u s) (2*π))
    {t M : ℝ}
    (he : ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n)
    (hv : ∀ r ∈ Icc 0 (2*π), |w t r| ≤ M)
    (hq : ∀ r ∈ Icc 0 (2*π), |deriv (u t) r| ≤ M) :
    ∃ d, HasDerivAt (fun s => ((∫ r in (0:ℝ)..2*π, w s r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w s))) r ^ 2)) d t ∧
    |d| ≤ 62*M*((∫ r in (0:ℝ)..2*π, w t r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w t))) r ^ 2) := by sorry

end DeGregorio.Sobolev

namespace DeGregorio.Sobolev

/-- Section 6, logarithmic estimate for continuation. -/
theorem vorticity_criterion (w u : ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pw : ∀ s, Function.Periodic (w s) (2*π)) (pu : ∀ s, Function.Periodic (u s) (2*π))
    {T : ℝ} (hT : 0 ≤ T)
    (he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (hh : ∀ t ∈ Icc 0 T, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) :
    log (1+log (1+((∫ r in (0:ℝ)..2*π, w T r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w T))) r ^ 2))) ≤ log (1+log (1+((∫ r in (0:ℝ)..2*π, w 0 r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w 0))) r ^ 2))) +
      2232*(T + ∫ t in (0:ℝ)..T, sSup ((fun x => |w t x|) '' Icc 0 (2*π))) := by sorry

end DeGregorio.Sobolev
