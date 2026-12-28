module
public import DeGregorio.PeriodicLabels
public import DeGregorio.RootTime
public import DeGregorio.Contraction

/-! # Integration of the signed boundary terms over a fixed family of labels -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux Flow

variable {g : Field} {f : ℝ → ℝ} {B : ℝ}

theorem majorant (p : Profile f B) (hg : Continuous (Function.uncurry g)) (a b : ℝ) :
    ∃ u : ℝ → ℝ, Summable u ∧
      ∀ x, ∀ t ∈ Icc a b, ‖coefficient f (g t) x‖ ≤ u x := by
  have hk := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 2*π))
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨_,p.squared.mul_left M,fun x t ht => ?_⟩
  by_cases hx : x ∈ Ico 0 (2*π)
  · rw [coefficient,norm_mul,norm_eq_abs (Flux.slope f x ^ 2),abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hM (t,x) ⟨ht,Ico_subset_Icc_self hx⟩) (sq_nonneg _)
  simp [coefficient,Flux.slope,hx]

theorem sum_cont (p : Profile f B) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun t => mainTerm f (g t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨u,hu,hb⟩ := majorant p hg (t-1) (t+1)
  have hv := continuousOn_tsum
    (f := fun x s => coefficient f (g s) x)
    (fun x => ((hg.comp (f:=fun s => (s,x)) (by fun_prop)).mul continuous_const).continuousOn)
    hu hb
  exact (hv.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).div_const 6

theorem sum_deriv (p : Profile f B) (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    HasDerivAt (fun s => mainTerm f (primitive g s)) (mainTerm f (g t)) t := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have h₀ : (0:ℝ) ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have ht : t ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  obtain ⟨u,hu,hb⟩ := majorant p hg a b
  have hd (x s : ℝ) : HasDerivAt (fun v => primitive g v x) (g s x) s := by
    have hc : Continuous (fun v => g v x) := hg.comp (f := fun v => (v,x)) (by fun_prop)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine (hasDerivAt_tsum_of_isPreconnected
    (g := fun x s => coefficient f (primitive g s) x)
    (g' := fun x s => coefficient f (g s) x)
    hu isOpen_Ioo isPreconnected_Ioo (fun x s _ => (hd x s).mul_const _)
    (fun x s hs => hb x s (Ioo_subset_Icc_self hs)) h₀ ?_ ht).div_const 6
  simp [coefficient,primitive]

theorem sum_integral (p : Profile f B) (hg : Continuous (Function.uncurry g)) (T : ℝ) :
    (∫ t in (0:ℝ)..T, mainTerm f (g t)) = mainTerm f (primitive g T) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => sum_deriv p hg t)
    ((sum_cont p hg).intervalIntegrable 0 T)]
  simp [primitive,mainTerm,coefficient]

theorem summable_of_cont (p : Profile f B) {q : ℝ → ℝ} (hq : Continuous q) :
    Summable (coefficient f q) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    hq.continuousOn
  refine Summable.of_norm_bounded (p.squared.mul_left M) (fun x => ?_)
  by_cases hx : x ∈ Ico 0 (2*π)
  · rw [coefficient,norm_mul,norm_eq_abs (Flux.slope f x ^ 2),abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hM x (Ico_subset_Icc_self hx)) (sq_nonneg _)
  simp [coefficient,Flux.slope,hx]

variable {w u X : Field} {T : ℝ}

def down (u X : Field) : Field := fun t z => min (dx u t (X t z)) 0
def up (u X : Field) : Field := fun t z => max (dx u t (X t z)) 0

theorem down_cont (h : RegularFlow w u X T) : Continuous (Function.uncurry (down u X)) :=
  (ContDiff.continuous (h.final.hu.space_smooth.in_labels h.final.smooth)).min continuous_const

theorem up_cont (h : RegularFlow w u X T) : Continuous (Function.uncurry (up u X)) :=
  (ContDiff.continuous (h.final.hu.space_smooth.in_labels h.final.smooth)).max continuous_const

theorem debit_cont (h : RegularFlow w u X T) : Continuous (debit u X T) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun z t => down u X t z) ((down_cont h).comp continuous_swap) 0 T

theorem split (h : RegularFlow w u X T) (p : Profile f B) (t : ℝ) :
    mainTerm f (fun z => dx u t (X t z)) =
      mainTerm f (down u X t) + mainTerm f (up u X t) := by
  have hd : Continuous (down u X t) := (down_cont h).comp (f:=fun z => (t,z)) (by fun_prop)
  have hu : Continuous (up u X t) := (up_cont h).comp (f:=fun z => (t,z)) (by fun_prop)
  rw [mainTerm,mainTerm,mainTerm,← add_div,
    ← (summable_of_cont p hd).tsum_add (summable_of_cont p hu)]
  congr 1
  apply tsum_congr
  intro z
  simp only [coefficient,down,up,← add_mul,min_add_max,add_zero]

end DeGregorio.Material
