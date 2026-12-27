module
public import DeGregorio.RootArcs
public import DeGregorio.FisherLevel

/-!
# Summing boundary fluxes once from each side

An endpoint indicator on the lift has nonzero weight only at
simple roots. The two families of endpoints use opposite half-open
periods. Their sums agree for a periodic test.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped Classical
namespace DeGregorio.Fisher

def rootSum (f : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) :=
  ∑' x, weight f (Ico c (c+2*π)) x * g x

variable {f g : ℝ → ℝ} {c : ℝ}

theorem weight_sum (hf : SmoothDatum f) {A : Set ℝ} (hA : A ⊆ Icc c (c+2*π)) :
    Summable (weight f A) := by
  refine Summable.of_nonneg_of_le (weight_nonneg _ _) (fun x => ?_)
    (entropy_sum hf (le_add_of_nonneg_right two_pi_pos.le) hA)
  exact le_mul_of_one_le_right (weight_nonneg _ _ _) (le_add_of_nonneg_right (abs_nonneg _))

theorem weighted_sum (hf : SmoothDatum f) {A : Set ℝ} (hA : A ⊆ Icc c (c+2*π))
    (hg : Continuous g) :
    Summable (fun x => weight f A x * g x) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := c) (b := c+2*π)).exists_bound_of_continuousOn
    hg.continuousOn
  apply Summable.of_norm_bounded ((weight_sum hf hA).mul_right M)
  intro x
  rw [norm_mul,norm_eq_abs,abs_of_nonneg (weight_nonneg _ _ _)]
  by_cases hx : x ∈ A
  · exact mul_le_mul_of_nonneg_left (hM x (hA hx)) (weight_nonneg _ _ _)
  simp [weight,hx]

theorem opposite (hf : SmoothDatum f) (hg : g (c+2*π) = g c) :
    (∑' x, weight f (Ioc c (c+2*π)) x * g x) = rootSum f c g := by
  have he := lt_add_of_pos_right c two_pi_pos
  rw [rootSum,← (Equiv.swap c (c+2*π)).tsum_eq]
  apply tsum_congr
  intro x
  by_cases h : x = c
  · subst x
    rw [Equiv.swap_apply_left]
    simp [weight,he,hf.2 c,hf.derivative.2 c,hg]
  by_cases k : x = c+2*π
  · subst x
    rw [Equiv.swap_apply_right]
    simp [weight]
  rw [Equiv.swap_apply_of_ne_of_ne h k]
  have hm : x ∈ Ioc c (c+2*π) ↔ x ∈ Ico c (c+2*π) := by
    rw [mem_Ioc,mem_Ico,le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left k,or_iff_left (Ne.symm h)]
  by_cases h₀ : x ∈ Ico c (c+2*π)
  · simp [weight,h₀,hm.mpr h₀]
  simp [weight,h₀,mt hm.mp h₀]

theorem left_hasSum (hf : SmoothDatum f) (hg : Continuous g) (c : ℝ) :
    HasSum (fun z : Arcs f c => |deriv f z.val.1| * g z.val.1) (rootSum f c g) := by
  have ht := weighted_sum hf (c := c) Ico_subset_Icc_self hg
  have hv := ht.comp_injective (left_inj (f := f) (c := c))
  have he := left_inj.tsum_eq (left_range (c := c) (g := g) hf)
  have hh : HasSum (fun z : Arcs f c => weight f (Ico c (c+2*π)) z.val.1 * g z.val.1)
      (rootSum f c g) := by
    rw [← show _ = rootSum f c g from he]
    exact hv.hasSum
  refine hh.congr_fun ?_
  intro z
  rw [weight,ite_eq_left ⟨z.property.2,z.property.1.left⟩]

theorem right_hasSum (hf : SmoothDatum f) (hc : f c = 0)
    (hg : Continuous g) (hp : g (c+2*π) = g c) :
    HasSum (fun z : Arcs f c => |deriv f z.val.2| * g z.val.2) (rootSum f c g) := by
  have ht := weighted_sum hf (c := c) Ioc_subset_Icc_self hg
  have hv := ht.comp_injective (right_inj (f := f) (c := c))
  have he := (right_inj.tsum_eq (right_range (g := g) hf hc)).trans (opposite hf hp)
  have hh : HasSum (fun z : Arcs f c => weight f (Ioc c (c+2*π)) z.val.2 * g z.val.2)
      (rootSum f c g) := by
    rw [← show _ = rootSum f c g from he]
    exact hv.hasSum
  refine hh.congr_fun ?_
  intro z
  have hn : z.val.2 ∈ Ioc c (c+2*π) :=
    ⟨z.property.2.1.trans_lt z.property.1.length,right_period hf.2 hc z⟩
  rw [weight,ite_eq_left ⟨hn,z.property.1.right⟩]

end DeGregorio.Fisher
