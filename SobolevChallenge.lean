module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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

namespace DeGregorio.Galerkin

/-- Section 1, Fourier projections and common lifespan. -/
theorem common_interval (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    {B : ℝ} (hb : ((∫ r in (0:ℝ)..2*π, f r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (f))) r ^ 2) ≤ B) (N : ℕ) :
    ∃ w u : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry w) ∧
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      (∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (w 0 x : ℂ)) n =
        if -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ) then AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) n else 0) ∧
      (∀ t (n : ℤ), (N:ℤ) < |n| → AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n = 0) ∧
      (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t, |t| ≤ (496*(1+B))⁻¹ →
        ((∫ r in (0:ℝ)..2*π, w t r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w t))) r ^ 2) ≤ 2*(1+B) ∧
        ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv (fun s => w s x) t : ℝ) : ℂ)) n =
          if -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ) then AddCircle.fourierCoeffOn two_pi_pos
            (fun x => ((deriv (u t) x*w t x - u t x*deriv (w t) x : ℝ) : ℂ)) n else 0 := by sorry

end DeGregorio.Galerkin

namespace DeGregorio.Galerkin

/-- Section 1, local existence in the smooth class. -/
theorem local_existence (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    {B : ℝ} (hb : ((∫ r in (0:ℝ)..2*π, f r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (f))) r ^ 2) ≤ B) :
    ∃ w u : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t, |t| ≤ (992*(1+B))⁻¹ → ∀ x, deriv (fun s => w s x) t + u t x*deriv (w t) x =
        deriv (u t) x*w t x := by sorry

end DeGregorio.Galerkin

namespace DeGregorio.Patch

/-- Section 1, continuation in the smooth class. -/
theorem continuation (f : ℝ → ℝ) {T B : ℝ} (_hT : 0 < T) :
    let P := (fun (w u : ℝ → ℝ → ℝ) (a b : ℝ) =>
      a < 0 ∧ 0 < b ∧ ContDiff ℝ ∞ (Function.uncurry w) ∧
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ ∀ t ∈ Ioo a b,
        (∫ x in (0:ℝ)..2*π, u t x) = 0 ∧
        (∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
          (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
        ∀ x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x)
    (∀ δ > (0:ℝ), ∃ t ∈ Ico 0 T, T-δ < t ∧
      ∃ w u a b, P w u a b ∧ t < b ∧
        ((∫ r in (0:ℝ)..2*π, w t r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w t))) r ^ 2) ≤ B) →
    ∃ w u a b, P w u a b ∧ T < b := by sorry

end DeGregorio.Patch

namespace DeGregorio.Characteristics

/-- Sections 1 and 2, existence and uniqueness of the characteristic lift. -/
theorem characteristic_lift (u : ℝ → ℝ → ℝ)
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ X : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry X) ∧ (∀ a, X 0 a = a) ∧
      (∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ a, deriv (fun r => X r a) s = u s (X s a)) ∧
      (∀ t ∈ Icc 0 T, ∀ a, deriv (X t) a =
        exp (∫ s in (0:ℝ)..t, deriv (u s) (X s a))) ∧
      ∀ a (Y : ℝ → ℝ), Y 0 = a → (∀ s ∈ Icc 0 T, HasDerivAt Y (u s (Y s)) s) →
        ∀ t ∈ Icc 0 T, Y t = X t a := by sorry

end DeGregorio.Characteristics

namespace DeGregorio

/-- Theorem 1.1 for data with only flat zeros. -/
theorem global_flat_zeros (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    (hz : ∀ x, f x = 0 → ∀ j : ℕ, iteratedDeriv j f x = 0) :
    let solves := fun (w u : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x
    ∃ w u, solves w u ∧ (∀ v r, solves v r → v = w ∧ r = u) ∧
      ∀ T : ℝ, 0 < T →
        let Q := fun s => sSup ((fun x => |deriv (u s) x|) '' Icc 0 (2*π))
        IntervalIntegrable Q volume (-T) T ∧ ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
          √(∑ j ∈ Finset.range 4, ∫ x in (0:ℝ)..2*π, iteratedDeriv j (w s) x ^ 2) +
            (∫ t in -T..T, Q t) ≤ C := by sorry

end DeGregorio
