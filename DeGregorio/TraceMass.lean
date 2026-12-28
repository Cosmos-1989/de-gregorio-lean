module
public import DeGregorio.TailCorrelation
public import DeGregorio.LabelPrimitive
public import DeGregorio.FisherLevel

/-! # Paying for the part of the period beyond unit separation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Crossing Fisher


variable {f : ℝ → ℝ} (hf : SmoothDatum f)
include hf

theorem trace_cont : Continuous (Crossing.trace f) := by
  have := hf.1.continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold productRow
  fun_prop

theorem trace_mass :
    (∫ r in (0:ℝ)..2*π, Crossing.trace f r) = (mass f-1)^2 := by
  have hc := hf.1.continuous
  have hp : Function.Periodic (fun x => |f x|) (2*π) := fun _ => congrArg abs (hf.2 _)
  have hs : Continuous (Function.uncurry (productRow f)) := by
    unfold Function.uncurry productRow
    fun_prop
  have he (x : ℝ) : (∫ r in (0:ℝ)..2*π, productRow f r x) = |f x| * (mass f-1) := by
    unfold productRow
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun r => |f r|),add_zero,mass,add_sub_cancel_left]
    simpa only [zero_add] using congrArg (|f x| * ·) (hp.intervalIntegral_add_eq x 0)
  unfold Crossing.trace
  rw [Flow.rectangle_swap hs]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,sq,mass,add_sub_cancel_left]

theorem trace_middle :
    IntegrableOn (Crossing.trace f) (Ioc 0 π) ∧
    (∫ r in Ioc (0:ℝ) π, Crossing.trace f r) ≤ mass f^2 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    ((trace_cont hf).intervalIntegrable (μ:=volume) _ _)
  have hs : Ioc (0:ℝ) π ⊆ Ioc 0 (2*π) := Ioc_subset_Ioc_right (by linarith only [pi_pos])
  refine ⟨hi.mono_set hs, (setIntegral_mono_set hi (Eventually.of_forall (trace_nn f))
    (Eventually.of_forall fun _ h => hs h)).trans ?_⟩
  rw [← intervalIntegral.integral_of_le two_pi_pos.le,trace_mass hf]
  nlinarith only [mass_ge f]

theorem imbalance_middle {r : ℝ} (hr : 1 ≤ r) :
    imbalance f r/r^3 ≤ Crossing.trace f r := by
  have ht := intervalIntegral.integral_mono_on two_pi_pos.le
    ((Flux.pair_cont hf.1.continuous.neg r).intervalIntegrable (μ:=volume) _ _)
    ((product_cont hf r).intervalIntegrable _ _) (fun x _ => by
      simp only [Flux.pair,Pi.neg_apply,neg_neg,productRow]
      exact mul_le_mul (max_le (neg_le_abs _) (abs_nonneg _))
        (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) (abs_nonneg _))
  have hd : imbalance f r ≤ Crossing.trace f r :=
    (sub_le_self _ (Flux.mass_nonneg _ _)).trans ht
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _)]
  exact hd.trans (le_mul_of_one_le_right (trace_nn _ _) (one_le_pow₀ hr))

end DeGregorio.Local
