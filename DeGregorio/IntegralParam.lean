module
public import DeGregorio.Interval
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time derivatives under an interval integral

Joint continuity on a compact space-time rectangle supplies a single
integrable bound near each test time. This applies to real energies and complex Fourier coefficients.
-/

@[expose] public section
open Real Set Filter MeasureTheory Topology
namespace DeGregorio

theorem differentiate_interval {a b : ℝ} (hab : a ≤ b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → ℝ → E} (cf : Continuous (Function.uncurry f))
    (cg : Continuous (Function.uncurry g))
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, f s x)
      (∫ x in a..b, g t x) t := by
  have cs (s : ℝ) : Continuous (f s) := cf.comp (continuous_const.prodMk continuous_id)
  have ct : Continuous (g t) := cg.comp (continuous_const.prodMk continuous_id)
  have hI : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn cg.continuousOn
  simp only [intervalIntegral.integral_of_le hab]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => C) hI (Eventually.of_forall fun s => (cs s).aestronglyMeasurable)
    ((cs t).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ct.aestronglyMeasurable ?_ ?_ (Eventually.of_forall fun x s _ => hd s x)).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact fun s hs => hC (s,x) ⟨hs,Ioc_subset_Icc_self hx⟩
  · exact (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

end DeGregorio
