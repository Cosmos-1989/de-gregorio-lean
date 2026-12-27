module
public import DeGregorio.SmoothCutoff
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Smooth finite-dimensional trajectories on a prescribed time interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin

open scoped ContDiff ComplexConjugate

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem trajectory {F : E → E} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (x : E) :
    ∃ a : ℝ → E, ContDiff ℝ ∞ a ∧ a 0 = x ∧
      ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt a (F (a t)) t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC x)⟩
  let t₀ : Icc (-2:ℝ) 2 := ⟨0,by constructor <;> norm_num⟩
  have h : IsPicardLindelof (fun _ => F) t₀ x (L*2) 0 L K :=
    ⟨fun _ _ => hK.lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ z _ => hC z,by simp [t₀]⟩
  obtain ⟨a,h₀,ha⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd : ContDiffOn ℝ ∞ a (Icc (-2:ℝ) 2) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f:=fun _ => F)
      (u:=univ) (hf.comp contDiff_snd).contDiffOn ha (mapsTo_univ _ _)
  obtain ⟨c,hc',hs,hi⟩ := clamp (r:=1) (s:=2) one_pos (by norm_num)
  refine ⟨a ∘ c,hd.comp_contDiff hc' (fun t => Ioo_subset_Icc_self (hs t)),?_,?_⟩
  · rw [Function.comp_apply,(hi 0 (by constructor <;> norm_num)).eq_of_nhds]
    exact h₀
  intro t ht
  have e := hi t ht
  have h' := (ha t (by constructor <;> linarith [ht.1,ht.2])).hasDerivAt
    (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  rw [Function.comp_apply,e.eq_of_nhds]
  exact h'.congr_of_eventuallyEq (e.fun_comp a)

theorem capped {F : E → E} (hf : ContDiff ℝ ∞ F) (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ (a : ℝ → E) (e : ℝ → ℝ), ContDiff ℝ ∞ a ∧ a 0 = x ∧
      ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt a (e t • F (a t)) t ∧
        |e t| ≤ 1 ∧ (‖a t‖ ≤ R → e t = 1) := by
  let b : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  have hc : HasCompactSupport (fun z => b z • F z) := b.hasCompactSupport.smul_right
  obtain ⟨a,ha,h₀,h⟩ := trajectory (b.contDiff.smul hf) hc x
  refine ⟨a,fun t => b (a t),ha,h₀,fun t ht => ⟨h t ht,?_,?_⟩⟩
  · rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro hv
    exact b.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact hv)

end DeGregorio.Galerkin
