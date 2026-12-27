module
public import DeGregorio.InnerBand
public import DeGregorio.OuterModulus

/-! # Logarithmic modulus of the strain from any zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher
open Line

theorem scale_back {x y : ℝ} (he : |π*x| ≤ y) : |x| ≤ y := by
  rw [abs_mul,abs_of_pos pi_pos] at he
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three] : 1 ≤ π)).trans he

theorem transform_eq {f q : ℝ → ℝ} {P : ℝ} (ht : Flux.Test f P)
    (hq : Continuous q) (hp : Function.Periodic q (2*π))
    (hh : Hilbert f q) (x : ℝ) : π*q x = transform f x := by
  rw [ht.identify hq hp hh,periodicH,mul_inv_cancel_left₀ pi_ne_zero]

namespace Control
variable {f q : ℝ → ℝ} {B c S x z : ℝ} (h : Control f B c S)
include h

theorem strain_modulus (hq : Continuous q) (hp : Function.Periodic q (2*π))
    (hh : Hilbert f q) (hz : f z = 0) {r : ℝ} (hd : |x-z| = r)
    (hr : 0 < r) (hu : r ≤ 1/4) :
    |q x-q z| ≤ 256*(budget f B c+4*S)*r*(1+|log r|) := by
  obtain ⟨P,t⟩ := Flux.test_of_smooth h.smooth
  have hU : 0 ≤ budget f B c+4*S := add_nonneg h.nonneg (mul_nonneg (by norm_num) h.S_nonneg)
  have ho := t.outer_root hr hU hu hd (h.linear hz)
  have hi := (abs_sub _ _).trans (add_le_add (h.inner_root hz hr hu hd.le)
    (h.inner_root hz hr hu (x := z) (by rw [sub_self,abs_zero]; exact hr.le)))
  apply scale_back
  rw [mul_sub,transform_eq t hq hp hh x,transform_eq t hq hp hh z]
  have he := (abs_add_le _ _).trans (add_le_add ho hi)
  rw [show transform f x - band f r x - (transform f z - band f r z) +
    (band f r x-band f r z) = transform f x - transform f z by ring] at he
  linarith only [he,mul_nonneg hU hr.le]

theorem strain_zero (hq : Continuous q) (hp : Function.Periodic q (2*π))
    (hh : Hilbert f q) (hz : f z = 0) :
    |q z| ≤ 48*(budget f B c+4*S) := by
  obtain ⟨P,t⟩ := Flux.test_of_smooth h.smooth
  let U := budget f B c+4*S
  have hU : 0 ≤ U := add_nonneg h.nonneg (mul_nonneg (by norm_num) h.S_nonneg)
  have ha := t.approx_of_bound (fun v => (h.linear hz v).2) z two_pi_pos
  change |transform f z - band f (2*π) z| ≤ 2*(2*(2*π*U)*(2*π))/(2*π) at ha
  rw [mul_div_assoc, mul_div_cancel_right₀ _ two_pi_pos.ne'] at ha
  have hb : |band f (2*π) z| ≤ 2*U*(2*π) := by
    rw [band,← norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*U)
      (fun v hv => ?_)).trans_eq (by rw [sub_zero,abs_of_pos two_pi_pos])
    rw [uIoc_of_le two_pi_pos.le] at hv
    have hi := (abs_sub _ _).trans (add_le_add (h.linear hz (z-v)).1 (h.linear hz (z+v)).1)
    rw [show z-v-z = -v by ring,abs_neg,add_sub_cancel_left,abs_of_pos hv.1] at hi
    rw [norm_eq_abs,delta,abs_div,abs_of_pos hv.1,div_le_iff₀ hv.1]
    unfold U
    linarith only [hi]
  apply scale_back
  rw [transform_eq t hq hp hh z]
  have he := (abs_add_le _ _).trans (add_le_add ha hb)
  rw [sub_add_cancel] at he
  change _ ≤ 48*U
  linarith only [he,mul_le_mul_of_nonneg_right pi_lt_four.le hU]

end Control
end DeGregorio.Fisher
