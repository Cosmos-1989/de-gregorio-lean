module
public import DeGregorio.WindowApproximation

/-!
# Weighted flux at a small separation

The error constant involves just the period, a bound on the Lipschitz
constant of the derivative, and a bound on the test function and its
Lipschitz constant. Both parts of a window straddling the periodic seam
are included.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace DeGregorio.Flux

def moment (f g : ℝ → ℝ) (r : ℝ) := ∫ x in (0 : ℝ)..(2*π), g x * pair f r x
def mainTerm (f g : ℝ → ℝ) := (∑' a, coefficient f g a) / 6
def fluxCost (P B : ℝ) := P * B^2 * (4*(2*π)+(4+2*π)*(2*π)/6)

theorem pair_cont {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) : Continuous (pair f r) := by
  unfold pair
  fun_prop

theorem moment_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (moment f g) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry pair
  fun_prop

theorem bumps_integral {f : ℝ → ℝ} {B r : ℝ} (hb : 0 < B)
    {s : Finset ℝ} (hs : largeSet f B r s) (hr : 0 < r) (hp : r ≤ 2*π) (c : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..(2*π), sumBumps s c r x) = (∑ a ∈ s, c a) * (r^3/6) := by
  unfold sumBumps
  rw [intervalIntegral.integral_finsetSum (f := fun a x => c a * wrapped a r x)
    (fun a _ => ((wrapped_continuous a r).intervalIntegrable _ _).const_mul (c a)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [intervalIntegral.integral_const_mul,
    wrapped_integral hr.le hp (slope_positive ((mul_pos hb hr).trans ((hs a).mp ha))).1]

namespace Profile
variable {f g : ℝ → ℝ} {B P : ℝ} (h : Profile f B)
include h

theorem integrate_approx (hg : Test g P) {r : ℝ} (hr : 0 < r) (hp : r ≤ 2*π)
    {s : Finset ℝ} (hs : largeSet f B r s) :
    |moment f g r - (∑ a ∈ s, coefficient f g a) * (r^3/6)| ≤
      (2*π) * (P * (4*B^2*r^4)) + errorWeight P B r * ((B*(2*π)) * (r^3/6)) := by
  have cf : Continuous (fun x => g x * pair f r x) := hg.cont.mul (pair_cont h.diff.continuous r)
  have cb := sumBumps_cont s (coefficient f g) r
  have cs := sumBumps_cont s (slope f) r
  have hc := (cs.intervalIntegrable (μ := volume) 0 (2*π)).const_mul (errorWeight P B r)
  have hi := (intervalIntegrable_const (μ := volume) (a := 0) (b := 2*π)
    (c := P * (4*B^2*r^4))).add hc
  have he := intervalIntegral.integral_mono_on two_pi_pos.le
    ((cf.sub cb).abs.intervalIntegrable _ _) hi
    (fun x hx => h.approximate hg hs hr hp hx)
  rw [intervalIntegral.integral_add intervalIntegrable_const hc,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, bumps_integral h.pos hs hr hp] at he
  rw [moment, ← bumps_integral h.pos hs hr hp, ← intervalIntegral.integral_sub
    (cf.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs two_pi_pos.le).trans (he.trans ?_)
  have hn := (h.slopes.1.sum_le_tsum s (fun a _ => (slope_bounds f a).1)).trans h.slopes.2
  have hn' : 0 ≤ errorWeight P B r := by
    have hb := h.pos
    have hp' := hg.nonneg
    unfold errorWeight
    positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hn (by positivity)) hn')

theorem weighted_flux (hg : Test g P) {r : ℝ} (hr : 0 < r) (hp : r ≤ 2*π) :
    |moment f g r - mainTerm f g * r^3| ≤ fluxCost P B * r^4 := by
  obtain ⟨s,hs⟩ := h.large hr
  have hi := h.integrate_approx hg hr hp hs
  have ht := h.truncated hg hr hs
  let S := ∑ a ∈ s, coefficient f g a
  let F := ∑' a, coefficient f g a
  rw [show moment f g r - mainTerm f g * r^3 =
      (moment f g r - S*(r^3/6)) + (S-F)*(r^3/6) by unfold mainTerm F; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_sub_comm S F, abs_of_pos (by positivity : 0 < r^3/6)]
  refine (add_le_add hi (mul_le_mul_of_nonneg_right ht (by positivity))).trans_eq ?_
  unfold fluxCost errorWeight
  ring

end Profile
end DeGregorio.Flux
