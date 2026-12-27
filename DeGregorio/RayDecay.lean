module
public import DeGregorio.RayBound
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Two-sided exponential control for logarithmic profiles
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Ray

structure Decay (F : ℝ → ℝ) : Prop where
  cont : Continuous F
  bounds : ∃ a M q : ℝ, q < 0 ∧ (∀ t ≤ a, |F t| ≤ M * exp ((1/2)*t)) ∧
    (∀ t > a, |F t| ≤ M * exp (q*t))

theorem exp_bound_integrable {F : ℝ → ℝ} (hc : Continuous F)
    {c C p q : ℝ} (hp : 0 < p) (hq : q < 0)
    (hl : ∀ t ≤ c, |F t| ≤ C * exp (p*t)) (hr : ∀ t > c, |F t| ≤ C * exp (q*t)) :
    Integrable F := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := c),integrableOn_union]
  constructor
  · refine ((integrableOn_exp_mul_Iic hp c).integrable.const_mul C).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [norm_eq_abs]
    exact hl t ht
  · refine ((integrableOn_exp_mul_Ioi hq c).integrable.const_mul C).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_eq_abs]
    exact hr t ht

namespace Decay
variable {F : ℝ → ℝ} (h : Decay F)
include h

theorem integrable : Integrable F := by
  obtain ⟨a,M,q,hq,hl,hr⟩ := h.bounds
  exact exp_bound_integrable h.cont (by norm_num) hq hl hr

theorem square_exp {a M b q : ℝ} (hl : -1 < b) (hr : b + 2*q < 0)
    (h₁ : ∀ t ≤ a, |F t| ≤ M * exp ((1/2)*t)) (h₂ : ∀ t > a, |F t| ≤ M * exp (q*t)) :
    Integrable (fun t => exp (b*t) * F t^2) := by
  have hc := h.cont
  have he (t x : ℝ) (hx : |F t| ≤ M * exp (x*t)) :
      |exp (b*t) * F t^2| ≤ M^2 * exp ((b + 2*x)*t) := by
    rw [abs_mul,abs_of_pos (exp_pos _),abs_sq]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow] at hs
    refine (mul_le_mul_of_nonneg_left hs (exp_pos (b*t)).le).trans_eq ?_
    rw [add_mul,mul_assoc (2:ℝ), exp_add,two_mul,exp_add]
    ring
  exact exp_bound_integrable (by fun_prop) (by linarith : 0 < b+2*(1/2))
    hr
    (fun t ht => he t _ (h₁ t ht)) (fun t ht => he t _ (h₂ t ht))

theorem square : Integrable (fun t => F t^2) := by
  obtain ⟨a,M,q,hq,h₁,h₂⟩ := h.bounds
  simpa using h.square_exp (b := 0) (by norm_num) (by linarith : 0 + 2*q < 0) h₁ h₂

theorem weight {a M q : ℝ} (hq : q < -1/2)
    (h₁ : ∀ t ≤ a, |F t| ≤ M * exp ((1/2)*t)) (h₂ : ∀ t > a, |F t| ≤ M * exp (q*t)) :
    Integrable (weighted F) := by
  simpa using! h.square_exp (b := 1) (by norm_num) (by linarith : 1 + 2*q < 0) h₁ h₂

theorem bounded : ∃ K : ℝ, ∀ t, |F t| ≤ K := by
  obtain ⟨a,M,q,hq,h₁,h₂⟩ := h.bounds
  have hm : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (h₁ a le_rfl)) (exp_pos _)
  refine ⟨max (M * exp ((1/2)*a)) (M * exp (q*a)),fun t => ?_⟩
  rcases le_or_gt t a with ht|ht
  · exact (h₁ t ht).trans (le_max_of_le_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hm))
  exact (h₂ t ht).trans (le_max_of_le_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.le hq.le)) hm))

end Decay
end DeGregorio.Ray
