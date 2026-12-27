module
public import DeGregorio.FisherDerivative

/-! # Continuity and monotonicity of the running maximum -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

def current (w X : Field) (c K₀ K₁ t : ℝ) := level (w t) (X t c) K₀ K₁
def running (Y : ℝ → ℝ) (t : ℝ) := max (exp 1) (sSup (Y '' Icc 0 t))

theorem running_exp (Y : ℝ → ℝ) (t : ℝ) : exp 1 ≤ running Y t := le_max_left _ _

theorem running_dominates {Y : ℝ → ℝ} {s t : ℝ} (hy : ContinuousOn Y (Icc 0 t))
    (hs : s ∈ Icc 0 t) : Y s ≤ running Y t :=
  (le_csSup (isCompact_Icc.image_of_continuousOn hy).bddAbove (mem_image_of_mem _ hs)).trans
    (le_max_right _ _)

theorem running_mono {Y : ℝ → ℝ} {T : ℝ} (hy : ContinuousOn Y (Icc 0 T)) :
    MonotoneOn (running Y) (Icc 0 T) := by
  intro s hs t ht he
  apply max_le (running_exp _ _)
  refine csSup_le ⟨Y 0,0,⟨le_rfl,hs.1⟩,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  exact running_dominates (hy.mono (Icc_subset_Icc_right ht.2)) ⟨hv.1,hv.2.trans he⟩

theorem running_cont {Y : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (hy : ContinuousOn Y (Icc 0 T)) : ContinuousOn (running Y) (Icc 0 T) := by
  let G := fun t s : ℝ => Y (min T (max 0 (min s t)))
  have hg : Continuous (Function.uncurry G) := by
    apply hy.comp_continuous (f := fun p : ℝ × ℝ => min T (max 0 (min p.2 p.1)))
      (by fun_prop)
    intro p
    exact ⟨le_min ht (le_max_left _ _),min_le_left _ _⟩
  have hv := (isCompact_Icc (a := 0) (b := T)).continuous_sSup (f := G) hg
  refine ((continuous_const (y := exp 1)).max hv).continuousOn.congr ?_
  intro t ht'
  have he : Y '' Icc 0 t = G t '' Icc 0 T := by
    ext v
    constructor
    · rintro ⟨s,hs,rfl⟩
      refine ⟨s,⟨hs.1,hs.2.trans ht'.2⟩,?_⟩
      dsimp only [G]
      rw [min_eq_left hs.2,max_eq_right hs.1,min_eq_right (hs.2.trans ht'.2)]
    rintro ⟨s,hs,rfl⟩
    exact ⟨_,⟨le_min ht (le_max_left _ _),
      (min_le_right _ _).trans (max_le ht'.1 (min_le_right s t))⟩,rfl⟩
  rw [running,he]

theorem norm3_cont {w : Field} (hw : Smooth w) : Continuous (fun t => norm3 (w t)) := by
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun t x => w t x ^ 2) (by
      simp only [sq]
      exact (ContDiff.continuous hw).mul (ContDiff.continuous hw)) 0 (2*π)
  have hj := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun t x => dx (dx (dx w)) t x ^ 2)
    (by
      have hd := ContDiff.continuous hw.space_smooth.space_smooth.space_smooth
      simp only [sq]
      exact hd.mul hd) 0 (2*π)
  exact (hi.add hj).sqrt

theorem mass_cont {w : Field} (hw : Smooth w) : Continuous (fun t => mass (w t)) :=
  continuous_const.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t x => |w t x|) (ContDiff.continuous hw).abs 0 (2*π))

end DeGregorio.Fisher
