module
public import DeGregorio.Interval
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The remaining particle time

Extend the speed by its endpoint values. Positivity of
the extended speed makes the primitive strictly decreasing on the line.
Its inverse has ordinary derivatives even at the two ends of the arc.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DeGregorio.Flow

theorem reverse_inverse {f : ℝ → ℝ} (hf : StrictAnti f) (cf : Continuous f) (x : ℝ)
    {v : ℝ} (df : HasDerivAt f v x) (hv : v ≠ 0) :
    HasDerivAt (Function.invFun f) v⁻¹ (f x) := by
  let g := Function.invFun f
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun hf.injective
  have he : ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
    filter_upwards [Ioo_mem_nhds (hf (show x < x + 1 by linarith))
      (hf (show x - 1 < x by linarith))] with y hy
    obtain ⟨z, _, rfl⟩ := intermediate_value_Icc'
      (show x - 1 ≤ x + 1 by linarith) cf.continuousOn (Ioo_subset_Icc_self hy)
    rw [hg z]
  have cg : ContinuousAt g (f x) := by
    change Tendsto g (𝓝 (f x)) (𝓝 (g (f x)))
    rw [hg x, tendsto_order]
    constructor
    · intro z hz
      filter_upwards [he, gt_mem_nhds (hf hz)] with y hy hlt
      exact hf.lt_iff_gt.mp (show f (g y) < f z by rw [hy]; exact hlt)
    · intro z hz
      filter_upwards [he, lt_mem_nhds (hf hz)] with y hy hlt
      exact hf.lt_iff_gt.mp (show f z < f (g y) by rw [hy]; exact hlt)
  exact HasDerivAt.of_local_left_inverse (g := g) cg (by rw [hg x]; exact df) hv he

structure Clock (J : ℝ → ℝ) (T Z : ℝ) (s : ℝ → ℝ) : Prop where
  start : s 0 = T
  stop : s Z = 0
  maps : MapsTo s (Icc 0 Z) (Icc 0 T)
  rate : ∀ r ∈ Icc 0 Z, HasDerivAt s (-1 / J (s r)) r

theorem reverse_clock {T : ℝ} (hT : 0 < T) {J : ℝ → ℝ} (cj : Continuous J)
    (hj : ∀ t ∈ Icc 0 T, 0 < J t) :
    let Z := ∫ t in (0 : ℝ)..T, J t
    0 < Z ∧ ∃ s, Clock J T Z s := by
  let v := fun t => J (projIcc 0 T hT.le t)
  have cv : Continuous v := cj.comp (continuous_subtypeVal.comp continuous_projIcc)
  have vp (t : ℝ) : 0 < v t := hj _ (projIcc 0 T hT.le t).property
  have ve (t : ℝ) (ht : t ∈ Icc 0 T) : v t = J t := by simp [v, projIcc_of_mem hT.le ht]
  let R := fun u => ∫ t in u..T, v t
  have dr (x : ℝ) : HasDerivAt R (-v x) x :=
    intervalIntegral.integral_hasDerivAt_left (cv.intervalIntegrable x T)
      (cv.stronglyMeasurableAtFilter _ _) cv.continuousAt
  have cr : Continuous R := continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt
  have hr : StrictAnti R := strictAnti_of_deriv_neg fun x => by
    rw [(dr x).deriv]
    exact neg_neg_of_pos (vp x)
  have h₀ : R 0 = ∫ t in (0 : ℝ)..T, J t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun t ht => ve t ht
  have ht : R T = 0 := by simp [R]
  dsimp only
  rw [← h₀]
  have he := Function.leftInverse_invFun hr.injective
  have hz := hr hT
  rw [ht] at hz
  refine ⟨hz, Function.invFun R, ?_, he 0, ?_, ?_⟩
  · exact (congrArg (Function.invFun R) ht.symm).trans (he T)
  · intro r hr'
    have hm : r ∈ Icc (R T) (R 0) := by rw [ht]; exact hr'
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' hT.le cr.continuousOn hm
    rwa [he x]
  · intro r hr'
    have hm : r ∈ Icc (R T) (R 0) := by rw [ht]; exact hr'
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' hT.le cr.continuousOn hm
    rw [he x, ← ve x hx, neg_div, one_div, ← inv_neg]
    exact reverse_inverse hr cr _ (dr x) (neg_ne_zero.mpr (vp x).ne')

end DeGregorio.Flow
