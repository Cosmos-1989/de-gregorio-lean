module
public import DeGregorio.MomentPart

/-! # Differentiation of the renormalized ray functional -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment
variable {v : Field}

theorem uniform (hv : Smooth v) (pv : Periodic v) (a b : ℝ) :
    ∃ B M, ∀ t ∈ uIcc a b, ∀ r : ℝ, 0 < r →
      ‖residual (v t) r‖ ≤ majorant B M r := by
  obtain ⟨M,_,hm⟩ := Flux.strip_sup hv pv a b
  obtain ⟨B,hb,hB⟩ := Flux.strip_sup hv.space_smooth.space_smooth pv.space.space a b
  refine ⟨B+1,M,?_⟩
  intro t ht r hr
  have hp : Flux.Profile (v t) (B+1) :=
    ⟨(hv.space t).differentiable (by simp),pv t,by positivity,
      Flux.lip_of_deriv ((hv.space_smooth.space t).differentiable (by simp)) (fun x =>
        (hB t ht x).trans (le_add_of_nonneg_right zero_le_one))⟩
  exact residual_le hp (hm t ht) hr

theorem residual_deriv (hv : Smooth v) (t r : ℝ) :
    HasDerivAt (fun s => residual (v s) r) (residual (dt v t) r) t := by
  have hl := (hv.space_smooth.time_deriv t 0).mul_const (cutoff r)
  rw [hv.mixed] at hl
  exact (((hv.time_deriv t r).fun_sub hl).fun_sub (hv.time_deriv t 0)).div_const _

theorem finite_deriv (hv : Smooth v) (pv : Periodic v) (t : ℝ) :
    HasDerivAt (fun s => finite (v s)) (finite (dt v t)) t := by
  have hs : uIcc (t-1) (t+1) ∈ 𝓝 t := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B,M,hm⟩ := uniform hv.time_smooth pv.time (t-1) (t+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => residual (v s)) (F' := fun s => residual (dt v s))
    (μ := volume.restrict (Ioi 0)) (bound := majorant B M) hs
    (Eventually.of_forall fun s => (residual_meas (hv.space s).continuous).aestronglyMeasurable)
    (residual_int ⟨hv.space t,pv t⟩).integrable
    (residual_meas (hv.time_smooth.space t).continuous).aestronglyMeasurable ?_
    (majorant_int B M).integrable (Eventually.of_forall fun r s _ => residual_deriv hv s r)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact fun s hs' => hm s hs' r hr

theorem finite_cont (hv : Smooth v) (pv : Periodic v) :
    Continuous (fun t => finite (v t)) :=
  continuous_iff_continuousAt.mpr fun t => (finite_deriv hv pv t).continuousAt

end DeGregorio.Moment
