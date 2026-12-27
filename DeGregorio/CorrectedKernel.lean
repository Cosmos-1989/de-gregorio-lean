module
public import DeGregorio.LogTails

/-!
# A common identity for the first two corrected logarithms

The order determines the profile exponent and the factor in front
of the energy. In the two applications these pairs are (3/2,1) and
(5/2,2), respectively.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def combined (m : ℕ) (P : ℝ → ℝ) (b h : ℝ) := (m:ℝ) * combo m P b h

theorem combined_even (m : ℕ) (P : ℝ → ℝ) (h : ℝ) :
    combined m P 1 (-h) = combined m P 1 h := by
  simp only [combined,combo,neg_neg,one_mul,add_comm]

namespace Correction
variable {m : ℕ} {P : ℝ → ℝ} (c : Correction m P)
include c

theorem combined_deriv {h : ℝ} (hh : 0 < h) (b : ℝ) :
    HasDerivAt (combined m P b)
      (index m * combined m P (-b) h + (m:ℝ)*(1+b)*primitive h) h := by
  have ht := (c.oriented_deriv (neg_ne_zero.mpr hh.ne')).comp h (hasDerivAt_id' h).neg
  refine (((c.oriented_deriv hh.ne').fun_add (ht.const_mul b)).const_mul (m:ℝ)).congr_deriv ?_
  simp only [primitive_odd,combined,combo]
  ring

theorem system : System (index m) (m:ℝ) (combined m P 1) (combined m P (-1)) := by
  refine ⟨fun h hh => (c.combined_deriv hh 1).congr_deriv (by ring),
    fun h hh => (c.combined_deriv hh (-1)).congr_deriv (by rw [neg_neg]; ring),
    (c.combo_integrable 1).integrable.const_mul _,
    by simp [combined,combo],?_,?_,?_,?_⟩
  · simpa only [mul_zero] using! c.difference_zero.const_mul (m:ℝ)
  · have ht := (c.combo_small 1).const_mul (m:ℝ)
    simpa only [combined,mul_assoc,mul_zero] using! ht
  · simpa only [mul_zero] using! (c.combo_far 1).const_mul (m:ℝ)
  · simpa only [mul_zero] using! (c.combo_far (-1)).const_mul (m:ℝ)

theorem corrected {n : ℝ → ℝ} (h : Admissible (index m) n) :
    Integrable (convolution (transformed (index m) n) (combined m P 1)) plane ∧
    (∫ z, convolution (transformed (index m) n) (combined m P 1) z ∂plane) =
      -(m:ℝ) * (D (profile (index m) n)).toReal :=
  h.formula c.system (measurable_const.mul (c.combo_meas _)) (combined_even _ _)

end Correction
end DeGregorio.Ray
