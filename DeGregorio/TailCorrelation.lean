module
public import DeGregorio.HardyTurns
public import DeGregorio.PairCubic
public import DeGregorio.ShellCenter

/-! # One far-pair bound for the periodic source and all centered sources -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Moment


def productRow (f : ℝ → ℝ) (r x : ℝ) := |f x| * |f (x+r)|

def trace (f : ℝ → ℝ) (r : ℝ) := ∫ x in (0:ℝ)..2*π, productRow f r x

variable {f : ℝ → ℝ} {r : ℝ} (hf : SmoothDatum f)

theorem product_nn (f : ℝ → ℝ) (r x : ℝ) : 0 ≤ productRow f r x :=
  mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem trace_nn (f : ℝ → ℝ) (r : ℝ) : 0 ≤ trace f r :=
  intervalIntegral.integral_nonneg two_pi_pos.le (fun x _ => product_nn f r x)

include hf

theorem product_cont (r : ℝ) : Continuous (productRow f r) := by
  have := hf.1.continuous
  unfold productRow
  fun_prop

theorem product_periodic (r : ℝ) : Function.Periodic (productRow f r) (2*π) := by
  intro x
  rw [productRow,productRow,hf.2,add_right_comm x (2*π),hf.2]

theorem trace_tail :
    IntegrableOn (fun r => trace f r/r^2) (Ioi π) ∧
    (∫ r in Ioi π, trace f r/r^2) ≤ Fisher.mass f^2 := by
  let A := fun x r => productRow f r x/r^2
  have hc := hf.1.continuous
  have hm : Measurable (Function.uncurry A) := by
    have hp : Continuous (fun p : ℝ × ℝ => productRow f p.2 p.1) := by
      unfold productRow; fun_prop
    exact hp.measurable.div (measurable_snd.pow_const 2)
  have hi : Integrable (fun t => |f t|) Flux.periodMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
      (hc.abs.intervalIntegrable _ _)
  have hh : Integrable (Function.uncurry A) (Flux.periodMeasure.prod
      (volume.restrict (Ioi π))) := by
    refine ((hi.mul_prod (Moment.inverse_square pi_pos).integrable).mul_const
      (supNorm f)).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by
      change ‖|f p.1| * |f (p.1+p.2)| / p.2^2‖ ≤ |f p.1| * (p.2^2)⁻¹ * supNorm f
      rw [norm_eq_abs,abs_of_nonneg (by positivity),div_eq_mul_inv,mul_right_comm]
      exact mul_le_mul_of_nonneg_left (supNorm_bound hc hf.2 _) (by positivity)
  have he (r : ℝ) : trace f r/r^2 = ∫ x, A x r ∂Flux.periodMeasure := by
    rw [trace,intervalIntegral.integral_of_le two_pi_pos.le,← integral_div]
  simp_rw [he]
  refine ⟨hh.integral_prod_right,?_⟩
  rw [← integral_integral_swap hh]
  have hg := (integral_mono_ae hh.integral_prod_left (hi.mul_const (Fisher.mass f))
    (Eventually.of_forall fun x => by
      have hl := Hardy.tail (oriented_data right hf x)
      rw [Hardy.mass_eq hf right] at hl
      simp only [Hardy.weight,oriented,one_mul] at hl
      simp only [Function.uncurry_apply_pair,A,productRow,mul_div_assoc,integral_const_mul]
      exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)))
  rw [integral_mul_const] at hg
  apply hg.trans
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (mass_pos _).le
  rw [Fisher.mass,intervalIntegral.integral_of_le two_pi_pos.le]
  exact le_add_of_nonneg_left zero_le_one

end DeGregorio.Crossing
