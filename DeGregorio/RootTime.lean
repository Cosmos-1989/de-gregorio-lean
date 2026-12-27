module
public import DeGregorio.RootSum
public import DeGregorio.LabelPrimitive
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# A time derivative at a fixed family of roots

The zeros are indexed at time zero. On each compact time interval
the summable weights dominate the derivatives of all summands.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher
open Flow

variable {g : Field} {f : ℝ → ℝ}

theorem root_majorant (hf : SmoothDatum f) (hg : Smooth g) (c a b : ℝ) :
    ∃ u : ℝ → ℝ, Summable u ∧ ∀ x, ∀ s ∈ Icc a b,
      ‖weight f (Ico c (c+2*π)) x * g s x‖ ≤ u x := by
  have hk := (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := c+2*π))
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (ContDiff.continuous hg).continuousOn
  refine ⟨_,(weight_sum hf (c := c) Ico_subset_Icc_self).mul_right M,?_⟩
  intro x s hs
  by_cases hx : x ∈ Ico c (c+2*π)
  · rw [norm_mul,norm_eq_abs,abs_of_nonneg (weight_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hM (s,x) ⟨hs,Ico_subset_Icc_self hx⟩) (weight_nonneg _ _ _)
  simp [weight,hx]

theorem root_continuous (hf : SmoothDatum f) (hg : Smooth g) (c : ℝ) :
    Continuous (fun t => rootSum f c (g t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨u,hu,hb⟩ := root_majorant hf hg c (t-1) (t+1)
  have he := continuousOn_tsum
    (f := fun x s => weight f (Ico c (c+2*π)) x * g s x)
    (fun x => ((hg.time x).continuous.const_mul _).continuousOn) hu hb
  exact he.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem root_primitive (hf : SmoothDatum f) (hg : Smooth g) (c t : ℝ) :
    HasDerivAt (fun s => rootSum f c (primitive g s)) (rootSum f c (g t)) t := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have h₀ : (0:ℝ) ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have ht : t ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  obtain ⟨u,hu,hb⟩ := root_majorant hf hg c a b
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun x s => weight f (Ico c (c+2*π)) x * primitive g s x)
    (g' := fun x s => weight f (Ico c (c+2*π)) x * g s x)
    hu isOpen_Ioo isPreconnected_Ioo (fun x s _ => (hg.time_primitive s x).const_mul _)
    (fun x s hs => hb x s (Ioo_subset_Icc_self hs)) h₀ (by simp [primitive]) ht

end DeGregorio.Fisher
