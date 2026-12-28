module
public import DeGregorio.SignalEstimate

/-! # A common continuous majorant for any prescribed finite list of centers -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def centers (f : ℝ → ℝ) (E : Set ℝ) := retained f E ∪ E

structure Controls (w X : Field) (T c K₀ K₁ : ℝ) (Z : Finset ℝ) (V : ℝ → ℝ) : Prop where
  cont : ∀ t ∈ Ico 0 T, ContinuousOn V (Icc 0 t)
  level : ∀ s ∈ Ico 0 T, current w X c K₀ K₁ s ≤ V s
  rays : ∀ i ∈ Z, ∀ s ∈ Ico 0 T, Boost.signal (w s) (X s i) (V s)

variable {w u X : Field} {T c K₀ K₁ W t : ℝ} {Z A : Finset ℝ}
    (b : Restart w u X T c K₀ K₁)

include b

theorem common_signal (he : ∀ i ∈ Z, i ∈ centers (w 0) (exceptional w X T))
    {P : ℝ → ℝ} (hp : Sufficient P)
    (ha : ActiveEstimate w X T (scaleAt w X c K₀ K₁) P) :
    ∃ V, Controls w X T c K₀ K₁ Z V ∧ Estimate (scaleAt w X c K₀ K₁) T V P := by
  obtain ⟨F,A,g,hz⟩ := windows b.datum (b.before.sparse b.short) c Z he
  obtain ⟨M,_,ho⟩ := b.before.covered b.short
  have hh (t) (ht : t ∈ Ico 0 T) := prefix_signal b (b.before.segment t ht).some ht g
  refine ⟨signal w u X c K₀ K₁ F,⟨fun _ ht => (hh _ ht).1,fun _ ht =>
    (hh _ ht).2.1 _ (right_mem_Icc.mpr ht.1),fun i hi s hs =>
    (hh s hs).2.2 i (hz hi) s (right_mem_Icc.mpr hs.1)⟩,?_⟩
  exact signal_estimate b g (le_max_left 1 M)
    (fun v hv s hs => (ho v hv s hs).trans (le_max_right _ _)) hp ha

theorem Controls.one {V : ℝ → ℝ} (h : Controls w X T c K₀ K₁ Z V) (ht : t ∈ Ico 0 T) :
    1 ≤ V t := (b.current_le ht).1.trans (h.level t ht)

end DeGregorio.Crossing
