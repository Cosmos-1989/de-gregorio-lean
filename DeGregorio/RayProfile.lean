module
public import DeGregorio.RayDecay

/-!
# The primitive and the density in logarithmic coordinates

The derivative of the profile is the transformed density minus a
multiple of the profile itself. The two exponents in the paper are
handled by the same first-order equation.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

def transformed (α : ℝ) (n : ℝ → ℝ) (t : ℝ) := exp ((1-α)*t) * n (exp t)
def gradient (α : ℝ) (n : ℝ → ℝ) (t : ℝ) := transformed α n t - α * profile α n t

theorem profile_exp (α : ℝ) (n : ℝ → ℝ) :
    profile α n = fun t => exp (-α*t) * ∫ b in (0 : ℝ)..exp t, n b := by
  funext t
  rw [profile,rpow_def_of_pos (exp_pos t),log_exp,neg_mul,exp_neg,mul_comm α,
    inv_mul_eq_div]

theorem profile_deriv (α : ℝ) {n : ℝ → ℝ} (hn : Continuous n) (t : ℝ) :
    HasDerivAt (profile α n) (gradient α n t) t := by
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hn.intervalIntegrable (μ := volume) 0 (exp t))
    (hn.stronglyMeasurableAtFilter _ _) hn.continuousAt
  rw [gradient,profile_exp]
  refine (((hasDerivAt_id' t).const_mul (-α)).exp.fun_mul
    (hI.comp t (Real.hasDerivAt_exp t))).congr_deriv ?_
  simp only [Function.comp_apply,transformed,sub_mul,one_mul,exp_sub,neg_mul,exp_neg]
  ring

theorem profile_cont (α : ℝ) {n : ℝ → ℝ} (hn : Continuous n) :
    Continuous (profile α n) :=
  continuous_iff_continuousAt.mpr (fun t => (profile_deriv α hn t).continuousAt)

theorem transformed_cont (α : ℝ) {n : ℝ → ℝ} (hn : Continuous n) :
    Continuous (transformed α n) := by unfold transformed; fun_prop

theorem gradient_cont (α : ℝ) {n : ℝ → ℝ} (hn : Continuous n) :
    Continuous (gradient α n) :=
  (transformed_cont α hn).sub ((profile_cont α hn).const_mul _)

structure Admissible (α : ℝ) (n : ℝ → ℝ) : Prop where
  cont : Continuous n
  primitive : Decay (profile α n)
  value : Decay (transformed α n)
  derivative : Decay (gradient α n)

theorem admissible_of_bounds {α M a q : ℝ} {n : ℝ → ℝ} (hn : Continuous n) (hq : q < 0)
    (hl : ∀ t ≤ a, |profile α n t| ≤ M * exp ((1/2)*t) ∧
      |transformed α n t| ≤ M * exp ((1/2)*t))
    (hr : ∀ t > a, |profile α n t| ≤ M * exp (q*t) ∧
      |transformed α n t| ≤ M * exp (q*t)) : Admissible α n := by
  have he (t r : ℝ) (hh : |profile α n t| ≤ M*r ∧ |transformed α n t| ≤ M*r) :
      |gradient α n t| ≤ ((1+|α|)*M) * r := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add hh.2 (mul_le_mul_of_nonneg_left hh.1 (abs_nonneg α))).trans_eq ?_
    ring
  exact ⟨hn, ⟨profile_cont α hn, a,M,q,hq,fun t ht => (hl t ht).1,fun t ht => (hr t ht).1⟩,
    ⟨transformed_cont α hn,a,M,q,hq,fun t ht => (hl t ht).2,fun t ht => (hr t ht).2⟩,
    ⟨gradient_cont α hn,a,(1+|α|)*M,q,hq,
      fun t ht => he t _ (hl t ht),fun t ht => he t _ (hr t ht)⟩⟩

theorem Admissible.finite {α : ℝ} {n : ℝ → ℝ} (h : Admissible α n) :
    D (profile α n) ≠ ⊤ :=
  (sobolev_control _ _ h.primitive.square h.derivative.cont h.derivative.square
    (profile_deriv α h.cont)).1

theorem profile_bound {α t : ℝ} {n : ℝ → ℝ} {M : ℝ}
    (hh : ∀ x ∈ Icc (0 : ℝ) (exp t), |n x| ≤ M) :
    |profile α n t| ≤ M * exp ((1-α)*t) ∧
    |transformed α n t| ≤ M * exp ((1-α)*t) := by
  have hi : |∫ x in (0 : ℝ)..exp t, n x| ≤ M * exp t := by
    rw [← norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq
      (by rw [sub_zero,abs_of_pos (exp_pos _)])
    rw [uIoc_of_le (exp_pos _).le]
    intro x hx
    rw [norm_eq_abs]
    exact hh x (Ioc_subset_Icc_self hx)
  constructor
  · rw [profile_exp, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans_eq ?_
    rw [show (1-α)*t = -α*t+t by ring,exp_add]
    ring
  rw [transformed,abs_mul,abs_of_pos (exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hh _ (right_mem_Icc.mpr (exp_pos _).le)) (exp_pos _).le

end DeGregorio.Ray
