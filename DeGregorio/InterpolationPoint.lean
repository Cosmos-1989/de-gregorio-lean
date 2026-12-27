module
public import DeGregorio.InterpolationFlux

/-! # A pointwise bound for mixed derivatives -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Energy

private theorem pair {M w : ℝ} (hw : |w| ≤ M) (x y z : ℝ) :
    x^6 + 250*M^3*|y|^3 - 50*M^2*(x^2*y^2) - 2500*M^4*z^2 ≤ jet M w x y z := by
  have h₁ : 0 ≤ M^2 - w^2 := sub_nonneg.mpr (sq_le_sq.mpr (hw.trans (le_abs_self M)))
  have h₂ := mul_nonneg h₁ (mul_nonneg (sq_nonneg x) (sq_nonneg y))
  unfold jet
  linear_combination sq_nonneg (x^3 + 5*w*x*y) +
    25 * h₂ + 25*sq_nonneg (M*x*|y| + 10*M^2*z) + 25*M^2*x^2 * sq_abs y

private theorem weighted (x y : ℝ) {M : ℝ} (h : 0 ≤ M) :
    75*M^2*(x^2*y^2) ≤ x^6 + 250*M^3*|y|^3 := by
  have h₁ := mul_nonneg (sq_nonneg (x^2 - 5*M*|y|))
    (show 0 ≤ x^2 + 10*M*|y| by positivity)
  linear_combination h₁ - 75*M^2*x^2 * sq_abs y

private theorem self {M w : ℝ} (hw : |w| ≤ M) (x y z : ℝ) :
    25*M^2*(x^2*y^2) - 2500*M^4*z^2 ≤ jet M w x y z := by
  linarith only [pair hw x y z, weighted x y ((abs_nonneg _).trans hw)]

theorem mixed {M w g : ℝ} (hw : |w| ≤ M) (hg : |g| ≤ M) (x y z a b c : ℝ) :
    25*M^2*(x^2*b^2) ≤ 2500*M^4*(z^2 + c^2) + (jet M w x y z + jet M g a b c) := by
  have h := (abs_nonneg _).trans hw
  linarith only [pair hw x y z, pair hg a b c, self hw x y z, self hg a b c,
    weighted x b h, weighted a y h, mul_nonneg (sq_nonneg M)
      (mul_nonneg (sq_nonneg a) (sq_nonneg y))]

end DeGregorio.Sobolev
