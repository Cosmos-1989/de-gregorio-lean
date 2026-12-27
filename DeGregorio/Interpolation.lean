module
public import DeGregorio.InterpolationPoint

/-! # Third-order interpolation for unrelated periodic functions -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Energy

open scoped ContDiff

theorem product_cont {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g) :
    Continuous (fun r => deriv f r * deriv (deriv g) r) :=
  hf.derivative.1.continuous.mul hg.derivative.derivative.1.continuous

theorem interpolate {M : ℝ} (h : 0 < M) {f g : ℝ → ℝ}
    (hf : SmoothDatum f) (hg : SmoothDatum g)
    (hw : ∀ r ∈ Icc 0 (2*π), |f r| ≤ M) (hv : ∀ r ∈ Icc 0 (2*π), |g r| ≤ M) :
    mass (fun r => deriv f r * deriv (deriv g) r) ≤
    100*M^2*(mass (deriv (deriv (deriv f))) + mass (deriv (deriv (deriv g)))) := by
  have ⟨cf,ef⟩ := mean_zero M hf
  have ⟨cg,eg⟩ := mean_zero M hg
  have body {a : ℝ → ℝ} (ha : Continuous a) :
      IntervalIntegrable (fun r => a r ^ 2) volume 0 (2*π) :=
    (ha.pow 2).intervalIntegrable _ _
  have i := body (product_cont hf hg)
  have i₁ := body hf.derivative.derivative.derivative.1.continuous
  have i₂ := body hg.derivative.derivative.derivative.1.continuous
  have j₁ := cf.intervalIntegrable (μ:=volume) 0 (2*π)
  have j₂ := cg.intervalIntegrable (μ:=volume) 0 (2*π)
  have e := intervalIntegral.integral_mono_on two_pi_pos.le
    (i.const_mul (25*M^2)) (((i₁.add i₂).const_mul (2500*M^4)).add (j₁.add j₂))
    (by
      intro x hx
      rw [mul_pow]
      exact mixed (hw x hx) (hv x hx) _ _ _ _ _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((i₁.add i₂).const_mul _) (j₁.add j₂), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_add j₁ j₂, ef, eg] at e
  apply le_of_mul_le_mul_left _ (show 0 < 25*M^2 by positivity)
  unfold mass
  linarith only [e]

/-- No mean restriction or relation between the functions is needed. -/
theorem product_estimate {M : ℝ} (h : 0 < M) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : Function.Periodic f (2*π)) (pg : Function.Periodic g (2*π))
    (hw : ∀ r ∈ Icc 0 (2*π), |f r| ≤ M) (hv : ∀ r ∈ Icc 0 (2*π), |g r| ≤ M) :
    (∫ r in (0:ℝ)..2*π, (deriv f r * deriv (deriv g) r)^2) ≤
      100*M^2*((∫ r in (0:ℝ)..2*π, deriv (deriv (deriv f)) r ^ 2) +
        ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv g)) r ^ 2) :=
  interpolate h ⟨hf,pf⟩ ⟨hg,pg⟩ hw hv

end DeGregorio.Sobolev
