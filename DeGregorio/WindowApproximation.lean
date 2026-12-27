module
public import DeGregorio.CrossingWindows

/-! # The weighted crossing expansion before integration in the base point -/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flux

def sumBumps (s : Finset ℝ) (c : ℝ → ℝ) (r x : ℝ) :=
  ∑ a ∈ s, c a * wrapped a r x

theorem sumBumps_nonneg {s : Finset ℝ} {f : ℝ → ℝ} (r x : ℝ) :
    0 ≤ sumBumps s (slope f) r x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (slope_bounds ..).1 (wrapped_nonneg ..)

theorem sumBumps_cont (s : Finset ℝ) (c : ℝ → ℝ) (r : ℝ) :
    Continuous (sumBumps s c r) :=
  continuous_finsetSum _ (fun a _ => continuous_const.mul (wrapped_continuous a r))

def errorWeight (P B r : ℝ) := P * (3*B + B*(2*π)) * r

theorem weighted_product {p n c W g h P B r : ℝ}
    (hc : 0 ≤ c) (hw : 0 ≤ W) (hp : 0 ≤ P) (hr : 0 ≤ r)
    (hg : |g| ≤ P) (hd : |g-h| ≤ P*r)
    (hu : c ≤ B*(2*π)) (he : |p*n - c^2*W| ≤ 3*(B*r)*c*W) :
    |g*(p*n) - h*c^2*W| ≤ errorWeight P B r * (c*W) := by
  rw [show g*(p*n) - h*c^2*W = g*(p*n - c^2*W) + (g-h)*(c^2*W) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg c) hw)]
  refine (add_le_add (mul_le_mul hg he (abs_nonneg _) hp)
    (mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg _) hw))).trans ?_
  unfold errorWeight
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ P*r*c*W by positivity)]

namespace Profile
variable {f g : ℝ → ℝ} {B P x r a : ℝ} (h : Profile f B)
include h

theorem hit_approx (hg : Test g P) (hr : 0 < r) (hp : r ≤ 2*π)
    (hl : B*r < slope f a) (ha : Hit a r x) :
    |g x * pair f r x - coefficient f g a * wrapped a r x| ≤
      errorWeight P B r * (slope f a * wrapped a r x) := by
  obtain ⟨z,hz,hc,hw⟩ := ha.copy hr hp
  obtain ⟨_,he,hd⟩ := slope_positive ((mul_pos h.pos hr).trans hl)
  have hg' : |g x - g a| ≤ P*r := by
    have h₀ := hg.lip x z
    rw [hc.eval hg.periodic, abs_of_neg (sub_neg.mpr hz.1),neg_sub] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hg.nonneg)
  have hh := h.lobe hz ((hc.eval h.periodic).trans he)
  rw [hc.eval (periodic_deriv h.periodic),hd,neg_neg,max_eq_left (slope_bounds _ _).1] at hh
  refine weighted_product (slope_bounds f a).1 (wrapped_nonneg ..) hg.nonneg hr.le
    (hg.bound x) hg' (h.slope_le a) ?_
  rw [hw]
  exact large_product hh.1 hh.2 (le_max_right _ _) (mul_pos h.pos hr).le hl.le
    (sub_nonneg.mpr hz.1.le) (sub_nonneg.mpr hz.2.le)

theorem sum_hit {s : Finset ℝ} (hs : largeSet f B r s) (hr : 0 < r) (hp : r ≤ 2*π)
    (ha : a ∈ s) (hn : Hit a r x) (c : ℝ → ℝ) :
    sumBumps s c r x = c a * wrapped a r x := by
  unfold sumBumps
  refine Finset.sum_eq_single_of_mem a ha ?_
  intro b hb he
  rw [wrapped_zero hr.le (fun h' => he (h.unique_large hr hp ((hs b).mp hb)
    ((hs a).mp ha) h' hn)), mul_zero]

theorem approximate (hg : Test g P) {s : Finset ℝ} (hs : largeSet f B r s)
    (hr : 0 < r) (hp : r ≤ 2*π) (hx : x ∈ Icc 0 (2*π)) :
    |g x * pair f r x - sumBumps s (coefficient f g) r x| ≤
      P*(4*B^2*r^4) + errorWeight P B r * sumBumps s (slope f) r x := by
  have hn := hg.nonneg
  by_cases he : ∃ a ∈ s, Hit a r x
  · obtain ⟨a,ha,hh⟩ := he
    rw [h.sum_hit hs hr hp ha hh, h.sum_hit hs hr hp ha hh]
    exact (h.hit_approx hg hr hp ((hs a).mp ha) hh).trans (le_add_of_nonneg_left (by positivity))
  push Not at he
  have hz (c : ℝ → ℝ) : sumBumps s c r x = 0 :=
    Finset.sum_eq_zero (fun a ha => by rw [wrapped_zero hr.le (he a ha), mul_zero])
  rw [hz, hz, mul_zero, add_zero, sub_zero,abs_mul,abs_of_nonneg (pair_nonneg ..)]
  exact mul_le_mul (hg.bound x) (h.miss hs hr hp hx he) (pair_nonneg ..) hn

end Profile
end DeGregorio.Flux
