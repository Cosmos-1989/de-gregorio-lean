module
public import DeGregorio.ActivityRate
public import DeGregorio.MoveWindows

/-! # Coherence of the majorant on compact subintervals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {w u X : Field} {T c K₀ K₁ W t : ℝ} {Z A : Finset ℝ}
    (b : Restart w u X T c K₀ K₁)
variable (p : Segment w u X t) (ht : t ∈ Ico 0 T)
    (g : Windows (w 0) (exceptional w X T) c Z A)
    (hw : 1 ≤ W) (ho : ∀ v ∈ omitted (w 0) (exceptional w X T), ∀ s ∈ Ico 0 T,
      |w s (X s v)| ≤ W)

include p

theorem signal_eq (c K₀ K₁ : ℝ) (Z : Finset ℝ) :
    EqOn (signal w u X c K₀ K₁ Z) (signal p.W p.U p.Y c K₀ K₁ Z) (Icc 0 t) := by
  intro s hs
  rw [signal,signal,p.levels_eq c K₀ K₁ hs,p.hw s hs,p.hu s hs,p.hx s hs]

theorem activity_eq (A : Finset ℝ) :
    EqOn (activity w X A) (activity p.W p.Y A) (uIcc 0 t) := by
  intro s hs
  exact Finset.sum_congr rfl fun i _ => (p.source_eq i hs).symm

include b

theorem constants :
    p.W 0 c = 0 ∧ coefficient (p.W 0) c (supNorm (deriv (p.W 0))) ≤ K₁ := by
  rw [p.w₀]
  exact ⟨b.root,b.coefficient⟩

theorem exceptional_zero : ∀ j ∈ exceptional w X T, p.W 0 j = 0 := by
  rw [p.w₀]
  exact fun _ hj => (b.before.isolated b.short hj).1

include g

theorem centers_zero : ∀ j ∈ Z, p.W 0 j = 0 := by
  have hg : Windows (p.W 0) (exceptional w X T) c Z A := by rwa [p.w₀]
  exact hg.zeros (exceptional_zero b p)

include ht

theorem prefix_signal :
    ContinuousOn (signal w u X c K₀ K₁ Z) (Icc 0 t) ∧
    (∀ s ∈ Icc 0 t, current w X c K₀ K₁ s ≤ signal w u X c K₀ K₁ Z s) ∧
    ∀ i ∈ Z, ∀ s ∈ Icc 0 t, Boost.signal (w s) (X s i) (signal w u X c K₀ K₁ Z s) := by
  have he := signal_eq p c K₀ K₁ Z
  have hz := centers_zero b p g
  have hh (s) (hs : s ∈ Icc 0 t) :=
    signal_bounds p.regular hz hs (show 1 ≤ current p.W p.Y c K₀ K₁ s by
      rw [p.levels_eq c K₀ K₁ hs]; exact (b.current_le ⟨hs.1,hs.2.trans_lt ht.2⟩).1)
  refine ⟨(signal_cont p.regular hz (constants b p).1 b.big K₁).congr he,?_,?_⟩
  · intro s hs
    rw [he hs,← p.levels_eq c K₀ K₁ hs]
    exact (hh s hs).1
  intro i hi s hs
  rw [he hs,← p.hw s hs,← p.hx s hs]
  exact (hh s hs).2 i hi

include hw ho

theorem prefix_selection : ∀ s ∈ Icc 0 t, Selection (p.W s) (p.Y s) Z A (p.Y s c) W := by
  intro s hs
  have hg : Windows (p.W 0) (exceptional w X T) c Z A := by rwa [p.w₀]
  refine hg.selection (p.regular.shrink hs) (b.before.sparse b.short) hw ?_
    (constants b p).1 (exceptional_zero b p)
  intro v hv
  rw [p.w₀] at hv
  rw [p.hw s hs,p.hx s hs]
  exact ho v hv s ⟨hs.1,hs.2.trans_lt ht.2⟩

end DeGregorio.Crossing
