module
public import DeGregorio.LogKernel
public import DeGregorio.MixedDerivative

/-! # The pointwise inequality for the original kernels, Section 10 -/

@[expose] public section
open Real
namespace DeGregorio.Mixed

theorem rescaled_mixed {r s h : ℝ} (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    (r * s) ^ 2 * √(r * s) * deriv (fun x => deriv (fun y => J x y h) s) r =
      H r s h := by
  rw [J_mixed hr hs hh]
  have h₁ : Kxy r (s + h) =
      (r + s + h + 2 * r) / (r ^ 2 * (s + h)) / (r + s + h) ^ 3 := by
    unfold Kxy
    rw [← add_assoc r]
    field_simp
    ring
  have h₂ : Kxy s (r + h) =
      (r + s + h + 2 * s) / (s ^ 2 * (r + h)) / (r + s + h) ^ 3 := by
    unfold Kxy
    rw [← add_assoc s, add_comm s r]
    field_simp
    ring
  rw [h₁, h₂]
  unfold H
  dsimp only
  rw [← add_div, div_mul_eq_mul_div, mul_div_assoc]

/-- Both sides are taken from the undifferentiated kernels. This includes h = 0. -/
theorem differential_majorization {r s h : ℝ} (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    (r * s) ^ 2 * √(r * s) * deriv (fun x => deriv (fun y => J x y h) s) r <
      r * deriv (fun x => s * deriv (fun y => G x y h) s) r := by
  rw [rescaled_mixed hr hs hh]
  exact kernel_majorant hr hs hh

end DeGregorio.Mixed
