module
public import DeGregorio.LogGap

/-!
# Removing the first terms of the logarithm

For orders one and two use the polynomial P that cancels the first
terms of log(1-x). Its derivative determines the entire calculation.
The same primitive remains at either order.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace DeGregorio.Ray

def index (m : ℕ) : ℝ := m + 1/2
def reduced (P : ℝ → ℝ) (x : ℝ) := log (1-x) + P x
def oriented (m : ℕ) (P : ℝ → ℝ) (h : ℝ) :=
  exp (index m * h) * reduced P (exp (-h))

structure Correction (m : ℕ) (P : ℝ → ℝ) : Prop where
  pos : 1 ≤ m
  cont : Continuous P
  zero : P 0 = 0
  differential : ∀ x : ℝ, x ≠ 1 → HasDerivAt (reduced P) (-(x^m)/(1-x)) x
  bound : ∀ x : ℝ, 1 ≤ x → |P x| ≤ 2*x^m

theorem first_correction : Correction 1 (fun x => x) := by
  refine ⟨le_rfl,continuous_id,rfl,fun x hx => ?_,fun x hx => ?_⟩
  · have hn := sub_ne_zero.mpr (Ne.symm hx)
    refine ((((hasDerivAt_id' x).const_sub 1).log hn).fun_add (hasDerivAt_id' x)).congr_deriv ?_
    rw [pow_one]
    field_simp
    ring
  rw [pow_one,abs_of_pos (by linarith : 0 < x)]
  linarith

theorem second_correction : Correction 2 (fun x => x+x^2/2) := by
  refine ⟨by decide,by fun_prop,by norm_num,fun x hx => ?_,fun x hx => ?_⟩
  · have hn := sub_ne_zero.mpr (Ne.symm hx)
    refine ((((hasDerivAt_id' x).const_sub 1).log hn).fun_add
      ((hasDerivAt_id' x).fun_add (((hasDerivAt_id' x).pow 2).div_const 2))).congr_deriv ?_
    norm_num
    field_simp
    ring
  rw [abs_of_pos (by nlinarith : 0 < x+x^2/2)]
  nlinarith

theorem primitive_exp (h : ℝ) :
    primitive h = exp (-h/2) / (1-exp (-h)) := by
  have hm : 2*sinh (h/2) = exp (h/2) * (1-exp (-h)) := by
    rw [sinh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_sub,mul_one,
      ← exp_add,show h/2 + -h = -(h/2) by ring]
  rw [primitive,hm,mul_inv,neg_div,exp_neg (h/2),div_eq_mul_inv (exp (h/2))⁻¹]

theorem index_exp (m : ℕ) (h : ℝ) :
    exp (index m * h) * exp (-h)^m * exp (-h) = exp (-h/2) := by
  rw [← exp_natCast_mul, ← exp_add, ← exp_add]
  congr 1
  unfold index
  ring

namespace Correction
variable {m : ℕ} {P : ℝ → ℝ} (c : Correction m P)
include c

theorem oriented_meas : Measurable (oriented m P) := by
  have hc : Continuous (fun h => exp (index m * h)) := by fun_prop
  exact hc.measurable.mul (logGap_meas.add
    (c.cont.comp (show Continuous (fun h : ℝ => exp (-h)) by fun_prop)).measurable)

theorem oriented_deriv {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (oriented m P) (index m * oriented m P h + primitive h) h := by
  have hn : exp (-h) ≠ 1 := by
    intro he
    exact hh (neg_eq_zero.mp (exp_injective (he.trans exp_zero.symm)))
  have hd := (c.differential _ hn).comp h (hasDerivAt_id' h).neg.exp
  refine ((((hasDerivAt_id' h).const_mul (index m)).exp).fun_mul hd).congr_deriv ?_
  rw [primitive_exp, ← index_exp m h]
  simp only [Function.comp_apply,Pi.neg_apply,oriented]
  ring

theorem little {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    |reduced P z| ≤ 2*z^m*z := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 z) := c.differential x
    (show x ≠ 1 by linarith [hx.2])
  have hb (x : ℝ) (hx : x ∈ Icc 0 z) : ‖deriv (reduced P) x‖ ≤ 2*z^m := by
    have hh : 0 < 1-x := by linarith [hx.2]
    rw [(hd x hx).deriv,norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (pow_nonneg hx.1 _),
      abs_of_pos hh,div_le_iff₀ hh]
    exact (pow_le_pow_left₀ hx.1 hx.2 _).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-x by linarith [hx.2])
        (pow_nonneg hz m)])
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hb (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz)
  simpa [reduced,c.zero,norm_eq_abs,abs_of_nonneg hz] using he

end Correction
end DeGregorio.Ray
