module
public import DeGregorio.LogPlane
public import DeGregorio.RayClasses

/-!
# Returning to the density on the positive ray

In physical radii the two orientations are corrected logarithms
divided by odd powers. The factors from the change of variables
are included on both coordinates.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

def kernel (m : ℕ) (P : ℝ → ℝ) (r s : ℝ) :=
  (m:ℝ) * (reduced P (r/s)/r^(2*m+1) + reduced P (s/r)/s^(2*m+1))

def physical (n : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  n z.1 * n z.2 * K z.1 z.2

theorem oriented_factor (m : ℕ) (P : ℝ → ℝ) (t v : ℝ) :
    exp ((1-index m)*t) * exp ((1-index m)*v) * oriented m P (v-t) =
      exp t * exp v * (reduced P (exp t / exp v) / exp t ^ (2*m+1)) := by
  rw [oriented,neg_sub,exp_sub t v, ← mul_assoc, ← exp_add, ← exp_add,
    ← exp_natCast_mul, div_eq_mul_inv (reduced _ _),mul_comm (reduced _ _),
    ← mul_assoc,← exp_add, ← exp_neg, ← exp_add]
  congr 2
  unfold index
  push_cast
  ring

theorem pull_kernel (m : ℕ) (P n : ℝ → ℝ) :
    pull (physical n (kernel m P)) =
    convolution (transformed (index m) n) (combined m P 1) := by
  funext z
  obtain ⟨t,v⟩ := z
  simp only [pull,physical,kernel,convolution,transformed,combined,combo,neg_sub,one_mul]
  have ht := oriented_factor m P t v
  have hv := oriented_factor m P v t
  rw [mul_comm (exp ((1-index m)*v)) (exp ((1-index m)*t)),mul_comm (exp v) (exp t)] at hv
  linear_combination -(m:ℝ)*n (exp t)*n (exp v)*ht - (m:ℝ)*n (exp t)*n (exp v)*hv

theorem kernel_meas {P n : ℝ → ℝ} (m : ℕ) (hp : Continuous P) (hn : Continuous n) :
    Measurable (physical n (kernel m P)) := by
  have hc : Measurable (reduced P) :=
    (measurable_log.comp (measurable_const.sub measurable_id)).add hp.measurable
  exact ((hn.measurable.comp measurable_fst).mul (hn.measurable.comp measurable_snd)).mul
    (measurable_const.mul (((hc.comp (measurable_fst.div measurable_snd)).div
      (measurable_fst.pow_const _)).add
      ((hc.comp (measurable_snd.div measurable_fst)).div (measurable_snd.pow_const _))))

theorem Correction.physical_identity {m : ℕ} {P n : ℝ → ℝ} (c : Correction m P)
    (h : Admissible (index m) n) :
    Integrable (physical n (kernel m P)) quadrant ∧
    (∫ z, physical n (kernel m P) z ∂quadrant) = -(m:ℝ) * (D (profile (index m) n)).toReal := by
  obtain ⟨hi,he⟩ := c.corrected h
  rw [← pull_kernel] at hi he
  have hm := kernel_meas m c.cont h.cont
  exact ⟨(pull_iff hm).mp hi,(pull_integral hm hi).symm.trans he⟩

end DeGregorio.Ray
