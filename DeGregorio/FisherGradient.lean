module
public import DeGregorio.CappedGradient

/-! # Local and global integral estimates for the gradient -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Fisher

theorem mass_pos (f : ℝ → ℝ) : 0 < mass f := by
  exact add_pos_of_pos_of_nonneg one_pos
    (intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => abs_nonneg _))

theorem variation_nonneg (f : ℝ → ℝ) {l r : ℝ} (hl : l ≤ r) :
    0 ≤ variation f l r :=
  intervalIntegral.integral_nonneg hl (fun _ _ => abs_nonneg _)

namespace Control
variable {f : ℝ → ℝ} {B c S l r : ℝ} (h : Control f B c S)
include h

theorem variation_le (hl : l ≤ r) (hd : r-l ≤ 2*π) {t : ℝ} (ht : 0 ≤ t) :
    2*t * variation f l r ≤
      t^2 * (∫ x in l..r, |f x|) + budget f B c + (r-l)*(4*t*S) := by
  have hv := h.deriv_cont.abs.intervalIntegrable (μ := volume) l r
  have hw := h.profile.diff.continuous.abs.intervalIntegrable (μ := volume) l r
  have hi := capped_int h.profile.diff.continuous h.profile.pos.le hl
  have he := intervalIntegral.integral_mono_on hl (hv.const_mul (2*t))
    (((hw.const_mul (t^2)).add hi).add (intervalIntegrable_const (c := 4*t*S)))
    (fun x _ => h.young x ht)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hw.const_mul (t^2)).add hi) intervalIntegrable_const,
    intervalIntegral.integral_add (hw.const_mul (t^2)) hi,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at he
  exact he.trans (add_le_add (add_le_add le_rfl
    (subinterval_budget h.smooth h.profile h.root hl hd)) le_rfl)

theorem energy_le (hl : l ≤ r) (hd : r-l ≤ 2*π)
    {W : ℝ} (hw : ∀ x ∈ Icc l r, |f x| ≤ W) :
    energy f l r ≤ W * budget f B c + (r-l)*(4*S^2) := by
  have hv : IntervalIntegrable (fun x => (deriv f x)^2) volume l r :=
    (h.deriv_cont.pow 2).intervalIntegrable l r
  have hi := capped_int h.profile.diff.continuous h.profile.pos.le hl
  have he := intervalIntegral.integral_mono_on hl hv
    ((hi.const_mul W).add (intervalIntegrable_const (c := 4*S^2))) (fun x hx =>
      (h.square x).trans (add_le_add
        (mul_le_mul_of_nonneg_right (hw x hx) (capped_nonneg _ h.profile.pos.le _)) le_rfl))
  rw [intervalIntegral.integral_add (hi.const_mul W) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left
    (subinterval_budget h.smooth h.profile h.root hl hd)
    ((abs_nonneg _).trans (hw l ⟨le_rfl,hl⟩))) le_rfl)

theorem difference (hl : l ≤ r) : |f r - f l| ≤ variation f l r := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
    (fun x _ => (h.profile.diff x).hasDerivAt)
    (h.deriv_cont.intervalIntegrable (μ := volume) l r)
  rw [← he]
  exact intervalIntegral.abs_integral_le_integral_abs hl

theorem osc {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    |f y - f x| ≤ variation f l r := by
  have hm : ∀ u ∈ Icc l r, ∀ v ∈ Icc l r, u ≤ v → |f v - f u| ≤ variation f l r := by
    intro u hu v hv he
    exact (h.difference he).trans (intervalIntegral.integral_mono_interval hu.1 he hv.2
      (Eventually.of_forall (fun t => abs_nonneg (deriv f t)))
      (h.deriv_cont.abs.intervalIntegrable _ _))
  rcases le_total x y with he|he
  · exact hm x hx y hy he
  rw [abs_sub_comm]
  exact hm y hy x hx he

end Control
end DeGregorio.Fisher
