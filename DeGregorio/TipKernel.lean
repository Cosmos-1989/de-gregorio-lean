module
public import DeGregorio.Tip
public import DeGregorio.Interval
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Integration of the crossing minorant with uniformity in its radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux

variable {η ρ ε : ℝ}

theorem ramp_int (hη : 0 < η) (he : η ≤ ε) (ρ : ℝ) :
    IntervalIntegrable (fun r => ramp ρ r/r) volume η ε := by
  have hc : Continuous (ramp ρ) := by unfold ramp; fun_prop
  exact (hc.continuousOn.div continuousOn_id
    (fun r (hr : r ∈ Icc η ε) => (hη.trans_le hr.1).ne')).intervalIntegrable_of_Icc he

theorem ramp_integral (hη : 0 < η) (he : η ≤ ε) (hρ : 0 < ρ) (hl : ρ ≤ ε) :
    log ρ + log (1/η) - 2 ≤ ∫ r in η..ε, ramp ρ r/r := by
  rw [one_div,log_inv]
  have hi := ramp_int hη he ρ
  have hn (r : ℝ) (hr : r ∈ Icc η ε) : 0 ≤ ramp ρ r / r :=
    div_nonneg (ramp_nonneg _ _) (hη.le.trans hr.1)
  rcases le_total ρ η with hs|hs
  · exact le_trans (by linarith only [log_le_log hρ hs]) (intervalIntegral.integral_nonneg he hn)
  have hh := intervalIntegral.integral_mono_interval le_rfl hs hl
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun _ hr => hn _ (Ioc_subset_Icc_self hr))) hi
  refine le_trans ?_ hh
  let A := fun r : ℝ => log r - 2 * √r / √ρ
  have hd (r : ℝ) (hr : r ∈ uIcc η ρ) :
      HasDerivAt A (ramp ρ r/r) r := by
    rw [uIcc_of_le hs] at hr
    have hp := hη.trans_le hr.1
    have hv := sqrt_pos.mpr hp
    have hu := sqrt_pos.mpr hρ
    have ht := (div_le_one hu).mpr (sqrt_le_sqrt hr.2)
    refine ((hasDerivAt_log hp.ne').fun_sub
      (((hasDerivAt_sqrt hp.ne').const_mul 2).div_const (√ρ))).congr_deriv ?_
    rw [ramp,max_eq_left (sub_nonneg.mpr ht)]
    field_simp
    nlinarith only [sq_sqrt hp.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ramp_int hη hs ρ)]
  unfold A
  rw [mul_div_cancel_right₀ _ (sqrt_pos.mpr hρ).ne']
  linarith only [show 0 ≤ 2*√η/√ρ by positivity]

end DeGregorio.Flux
