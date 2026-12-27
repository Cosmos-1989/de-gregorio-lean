module
public import DeGregorio.ThinSlice

/-!
# Integration over the longer radius

The cutoff a separates the two bounds. Only the weighted integral
over a < s ≤ T can cost a logarithm. All radii are integrated
continuously, including those arbitrarily close to zero.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Scale
open Ray

def envelope (g : ℝ → ℝ) (R B τ a T s : ℝ) :=
  2*R*τ * (Ioc 0 a).indicator (fun t => g t / t) s +
    3*B*√τ * (Ioc a T).indicator (fun t => g t / (t*√t)) s

def remainder (R B τ a T : ℝ) :=
  4*R^2*τ*a + 3*B^2*√τ*(1+3/2*log (T/a))

variable {f g : ℝ → ℝ} {R B τ h a T : ℝ}

theorem envelope_bound (hg : Density g R B) (ht : 0 < τ) (ha : 0 < a) (haT : a ≤ T) :
    Integrable (envelope g R B τ a T) ray ∧
      (∫ s, envelope g R B τ a T s ∂ray) ≤ remainder R B τ a T := by
  have he : Ioc a T ⊆ Ioi 0 := fun _ h => ha.trans h.1
  have hi : Integrable ((Ioc 0 a).indicator (fun t => g t / t)) ray :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      ((hg.quotient_int a).mono_set Ioc_subset_Icc_self)).integrableOn
  have hu : ContinuousOn (fun t => g t / (t*√t)) (Icc a T) :=
    hg.cont.continuousOn.div (by fun_prop) (fun t ht => by
      have hp := ha.trans_le ht.1
      positivity)
  have hj : Integrable ((Ioc a T).indicator (fun t => g t / (t*√t))) ray :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).integrableOn
  have hp := hg.R_nonneg
  have hq := hg.B_nonneg
  refine ⟨(hi.const_mul _).add (hj.const_mul _),?_⟩
  unfold envelope
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    ray,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr he,
    ← intervalIntegral.integral_of_le ha.le,← intervalIntegral.integral_of_le haT,remainder]
  linear_combination (2*R*τ) * hg.quotient_first ha.le + (3*B*√τ) * hg.weighted_tail ha haT

theorem slice_le (hf : Density f R B) (hg : Density g R B)
    (ht : 0 < τ) (hh : 0 ≤ h) (_haT : a ≤ T)
    (hc : ∀ s, T < s → g s = 0) {s : ℝ} (hs : 0 < s) :
    slice f g τ h s ≤ envelope g R B τ a T s := by
  unfold envelope
  by_cases hsa : s ≤ a
  · rw [indicator_of_mem (show s ∈ Ioc 0 a from ⟨hs,hsa⟩),
      indicator_of_notMem (show s ∉ Ioc a T from fun m => hsa.not_gt m.1),mul_zero,add_zero]
    exact slice_first hf hg ht hh hs
  rw [indicator_of_notMem (show s ∉ Ioc 0 a from fun m => hsa m.2),mul_zero,zero_add]
  by_cases hsT : s ≤ T
  · rw [indicator_of_mem (show s ∈ Ioc a T from ⟨lt_of_not_ge hsa,hsT⟩)]
    exact slice_second hf hg ht hh hs
  rw [indicator_of_notMem (show s ∉ Ioc a T from fun m => hsT m.2)]
  simp [slice,hc s (lt_of_not_ge hsT)]

theorem thin_cost (hf : Density f R B) (hg : Density g R B)
    (ht : 0 < τ) (hh : 0 ≤ h) (ha : 0 < a) (haT : a ≤ T) (hc : ∀ s, T < s → g s = 0) :
    Integrable (thin f g τ h) quadrant ∧
      (∫ p, thin f g τ h p ∂quadrant) ≤ remainder R B τ a T := by
  obtain ⟨he,hu⟩ := envelope_bound hg ht ha haT
  have hm := thin_meas hf.cont hg.cont τ h
  have hi : Integrable (thin f g τ h) quadrant := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (thin_row hf ht hh g hs).1
    refine he.mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans (le_of_eq ?_) (slice_le hf hg ht hh haT hc hs)
    refine (integral_congr_ae ?_).trans (thin_row hf ht hh g hs).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (norm_eq_abs _).trans (abs_of_nonneg (thin_pos hf hg hh hr hs))
  refine ⟨hi,?_⟩
  rw [quadrant,integral_prod_symm _ hi]
  refine le_trans (integral_mono_ae hi.integral_prod_right he ?_) hu
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (thin_row hf ht hh g hs).2.trans_le (slice_le hf hg ht hh haT hc hs)

end DeGregorio.Scale
