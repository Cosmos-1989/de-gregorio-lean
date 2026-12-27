module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# An absolutely convergent representation on a finite interval

Introduce a Laplace parameter for the reciprocal. The integral of
the absolute value in that parameter is bounded by one, so exchanging
the order on a finite interval is legitimate.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def oscillation (b : ℝ) := ∫ t in (0:ℝ)..b, sin t / t
def transient (b s : ℝ) := exp (-s*b) * (cos b + s*sin b)
def laplaceSine (b s : ℝ) := (1-transient b s) / (1+s^2)

theorem reciprocal_exp {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0:ℝ), exp (-t*s)) = t⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ht),mul_zero,exp_zero,neg_div_neg_eq,one_div]

theorem laplace_eval (b s : ℝ) :
    (∫ t in (0:ℝ)..b, sin t * exp (-t*s)) = laplaceSine b s := by
  have hd (t : ℝ) : HasDerivAt (fun u => laplaceSine u s) (sin t * exp (-t*s)) t := by
    refine ((((hasDerivAt_id' t).const_mul (-s)).exp.fun_mul
      ((hasDerivAt_cos t).fun_add ((hasDerivAt_sin t).const_mul s))).const_sub 1
        |>.div_const (1+s^2)).congr_deriv ?_
    rw [show -t*s = -s*t by ring]
    field_simp
    ring
  have hc : Continuous (fun t => sin t * exp (-t*s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp [laplaceSine,transient]

theorem sine_exchange {b : ℝ} (hb : 0 ≤ b) :
    oscillation b = ∫ s in Ioi (0:ℝ), laplaceSine b s := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 b)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let W := fun t s : ℝ => sin t * exp (-t*s)
  have hc : Continuous (Function.uncurry W) := by unfold W Function.uncurry; fun_prop
  have ht : ∀ᵐ t ∂μ, 0 < t := (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1
  have hi : Integrable (Function.uncurry W) (μ.prod ν) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ht] with t hp
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).integrable.const_mul (sin t)
    refine (integrable_const (μ := μ) (1:ℝ)).mono'
      hc.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ht] with t hp
    simp only [Function.uncurry_apply_pair,W,norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),
      ν,integral_const_mul,reciprocal_exp hp,abs_abs,abs_inv,abs_of_pos hp]
    rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
    simpa only [abs_of_pos hp] using (abs_sin_le_abs (x := t))
  rw [oscillation,intervalIntegral.integral_of_le hb]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · refine integral_congr_ae (ht.mono fun t hp => ?_)
    simp only [W,ν,integral_const_mul,reciprocal_exp hp,div_eq_mul_inv]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    simpa only [intervalIntegral.integral_of_le hb] using! laplace_eval b s)

end DeGregorio.Line
