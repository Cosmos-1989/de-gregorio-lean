module
public import DeGregorio.FourierBasics
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time derivatives under the period integral

Joint continuity on a compact space-time rectangle supplies a single
integrable bound near each test time. This applies to the real energy as
well as to every complex Fourier coefficient.
-/

@[expose] public section
open Real Set Filter MeasureTheory Topology
namespace DeGregorio

theorem differentiate_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → ℝ → E} (cf : Continuous (Function.uncurry f))
    (cg : Continuous (Function.uncurry g))
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..(2 * π), f s x)
      (∫ x in (0 : ℝ)..(2 * π), g t x) t := by
  have cs (s : ℝ) : Continuous (f s) := cf.comp (continuous_const.prodMk continuous_id)
  have ct : Continuous (g t) := cg.comp (continuous_const.prodMk continuous_id)
  have hI : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn cg.continuousOn
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => C) hI (Eventually.of_forall fun s => (cs s).aestronglyMeasurable)
    ((cs t).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ct.aestronglyMeasurable ?_ ?_ (Eventually.of_forall fun x s _ => hd s x)).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact fun s hs => hC (s,x) ⟨hs,Ioc_subset_Icc_self hx⟩
  · exact (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem Smooth.integral {f : Field} (hf : Smooth f) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..(2 * π), f s x)
      (∫ x in (0 : ℝ)..(2 * π), dt f t x) t :=
  differentiate_period (ContDiff.continuous hf) (ContDiff.continuous hf.time_smooth)
    hf.time_deriv t

theorem Smooth.coeff_time {f : Field} (hf : Smooth f) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s => coeff (f s) n) (coeff (dt f t) n) t := by
  let F := fun (a : Field) (s x : ℝ) => Fourier.basis (-n) x * (a s x : ℂ)
  have hc {a : Field} (h : Smooth a) : Continuous (Function.uncurry (F a)) :=
    ((Fourier.basis_continuous (-n)).comp continuous_snd).mul (ContDiff.continuous h).ofReal
  have h := differentiate_period (hc hf) (hc hf.time_smooth)
    (fun s x => (hf.time_deriv s x).ofReal_comp.const_mul (Fourier.basis (-n) x)) t
  simp_rw [Fourier.integral_formula]
  exact h.const_smul (1 / (2 * π) : ℝ)

theorem Periodic.time {f : Field} (hf : Periodic f) : Periodic (dt f) := by
  intro t x
  unfold dt
  rw [show (fun s => f s (x + 2 * π)) = (fun s => f s x) from funext (fun s => hf s x)]

theorem hilbert_time {w q : Field} (hw : Smooth w) (hq : Smooth q) (t : ℝ)
    (hh : ∀ᶠ s in 𝓝 t, Hilbert (w s) (q s)) : Hilbert (dt w t) (dt q t) := by
  intro n
  have hd := (hw.coeff_time n t).const_mul (hilbertSymbol n)
  exact (hq.coeff_time n t).unique (hd.congr_of_eventuallyEq (hh.mono fun s hs => hs n))

end DeGregorio
