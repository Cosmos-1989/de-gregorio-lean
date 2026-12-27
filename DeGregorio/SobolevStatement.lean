module
public import DeGregorio.LogContinuation

/-! # An endpoint estimate and an integrated vorticity criterion -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Fourier

open scoped ContDiff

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
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w t))) r ^ 2) := by
  have e : dt w t = rhs (u t) (w t) := funext fun x => eq_sub_of_add_eq (he x)
  have f : Smooth w := hw
  have g : Smooth u := hu
  refine ⟨_,square_deriv f t,?_⟩
  rw [e]
  exact pairing_bound ⟨g.space t,pu t⟩ ⟨f.space t,pw t⟩ hh hv hq

theorem integrated {T : ℝ} (hT : 0 ≤ T) {w u : Field}
    (hw : Smooth w) (hu : Smooth u) (pw : Periodic w) (pu : Periodic u)
    (he : ∀ t ∈ Icc 0 T, ∀ x, material u w t x = dx u t x*w t x)
    (hh : ∀ t ∈ Icc 0 T, Hilbert (w t) (dx u t)) :
    log (1+height (w T)) ≤ log (1+height (w 0)) +
      2232*(T + ∫ t in (0:ℝ)..T, supNorm (w t)) := by
  have hc := continuous_supNorm hw
  have b := integral_le_boundary hT
    (f:=fun t => -(2232*(1+supNorm (w t)))) (g:=fun t => -log (1+height (w t)))
    ((continuous_const.mul (continuous_const.add hc)).neg.continuousOn) (by
      intro t ht
      obtain ⟨d,hd,e⟩ := on_slice hw hu pw pu (he t ht) (hh t ht)
      exact ⟨_,hd.fun_neg,neg_le_neg ((le_abs_self d).trans e)⟩)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at b
  linarith only [b]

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
      2232*(T + ∫ t in (0:ℝ)..T, sSup ((fun x => |w t x|) '' Icc 0 (2*π))) :=
  integrated hT (w:=w) (u:=u) hw hu pw pu he hh

end DeGregorio.Sobolev
