module
public import DeGregorio.FiniteODE
public import DeGregorio.Strip
public import DeGregorio.TimeStability

/-! # Simultaneous trajectories for a prescribed periodic velocity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics

open scoped ContDiff NNReal

variable {u : Field}

theorem compact_bound (hu : Smooth u) (pu : Periodic u) (S : ℝ) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc (-S) S, ∀ x, ‖u t x‖ ≤ (L:ℝ) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (-S) S) (continuous_supNorm hu).continuousOn
  refine ⟨⟨max 0 M,le_max_left _ _⟩,fun t ht x => ?_⟩
  rw [Real.norm_eq_abs]
  exact (supNorm_bound (hu.space t).continuous (pu t) x).trans
    ((le_norm_self _).trans ((hM t ht).trans (le_max_right _ _)))

theorem compact_lip (hu : Smooth u) (pu : Periodic u) (S : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (-S) S, LipschitzWith K (u t) := by
  obtain ⟨K,h⟩ := compact_bound hu.space_smooth pu.space S
  exact ⟨K,fun t ht => lipschitzWith_of_nnNorm_deriv_le
    (contDiff_infty_iff_deriv.mp (hu.space t)).1 (fun x => h t ht x)⟩

theorem unique (hu : Smooth u) (pu : Periodic u) {S : ℝ} (hs : 0 < S) {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (-S) S, HasDerivAt f (u t (f t)) t)
    (hg : ∀ t ∈ Ioo (-S) S, HasDerivAt g (u t (g t)) t) (h : f 0 = g 0) :
    EqOn f g (Ioo (-S) S) := by
  obtain ⟨K,hK⟩ := compact_lip hu pu S
  exact ODE_solution_unique_of_mem_Ioo (v:=u) (s:=fun _ => univ)
    (fun t ht => (hK t (Ioo_subset_Icc_self ht)).lipschitzOnWith)
    (show 0 ∈ Ioo (-S) S from ⟨neg_lt_zero.mpr hs,hs⟩)
    (fun t ht => ⟨hf t ht,mem_univ _⟩) (fun t ht => ⟨hg t ht,mem_univ _⟩) h

structure Motion (u X : Field) : Prop where
  continuous : Continuous (Function.uncurry X)
  initial : ∀ x, X 0 x = x
  equation : ∀ t x, HasDerivAt (fun s => X s x) (u t (X t x)) t

theorem local_paths (hu : Smooth u) (pu : Periodic u) {S : ℝ} (hs : 0 < S) (x : ℝ) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (Metric.closedBall x 1 ×ˢ Icc (-S) S) ∧
      ∀ y ∈ Metric.closedBall x 1, F (y,0) = y ∧ ∀ t ∈ Ioo (-S) S,
        HasDerivAt (fun r => F (y,r)) (u t (F (y,t))) t := by
  obtain ⟨L,hL⟩ := compact_bound hu pu S
  obtain ⟨K,hK⟩ := compact_lip hu pu S
  let t₀ : Icc (-S) S := ⟨0,⟨by linarith,hs.le⟩⟩
  let A : ℝ≥0 := ⟨L*S+1,by positivity⟩
  have pl : IsPicardLindelof u t₀ x A 1 L K := by
    refine ⟨fun t ht => (hK t ht).lipschitzOnWith,
      fun z _ => (hu.time z).continuous.continuousOn,fun t ht z _ => hL t ht z,?_⟩
    simp [t₀,A]
    change (L:ℝ)*S ≤ (L:ℝ)*S+1-1
    linarith
  obtain ⟨F,hf,hc⟩ := pl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨F,hc,fun y hy => ⟨(hf y hy).1,fun t ht => ?_⟩⟩
  exact ((hf y hy).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end DeGregorio.Characteristics
