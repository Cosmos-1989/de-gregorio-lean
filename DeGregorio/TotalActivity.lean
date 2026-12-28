module
public import DeGregorio.FullBound
public import DeGregorio.DissipationLaw
public import DeGregorio.OpenGain

/-! # Summing the active sources on a fixed finite family -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def activity (w X : Field) (A : Finset ℝ) (t : ℝ) := ∑ i ∈ A, activeSource w X i t

variable {w u X : Field} {A : Finset ℝ} {T C P : ℝ}

theorem activity_nn (w X : Field) (A : Finset ℝ) (t : ℝ) : 0 ≤ activity w X A t :=
  Finset.sum_nonneg (fun _ _ => Shell.source_nn w _ t)

theorem activity_upper {B : ℝ → ℝ}
    (hi : ∀ i ∈ A, IntervalIntegrable (activeSource w X i) volume 0 T ∧
      (∫ t in (0:ℝ)..T, activeSource w X i t) ≤ B i * P) :
    IntervalIntegrable (activity w X A) volume 0 T ∧
      (∫ t in (0:ℝ)..T, activity w X A t) ≤ (∑ i ∈ A, B i) * P := by
  have hh i h := (hi i h).1
  constructor
  · have he := IntervalIntegrable.sum A hh
    rw [show activity w X A = ∑ i ∈ A, activeSource w X i by
      ext t; simp only [activity,Finset.sum_apply]]
    exact he
  unfold activity
  rw [intervalIntegral.integral_finsetSum hh,Finset.sum_mul]
  exact Finset.sum_le_sum fun i h => (hi i h).2

theorem price_eq (h : RegularFlow w u X T) (hz : ∀ i ∈ A, w 0 i = 0)
    (K W R : ℝ) :
    price (w T) (X T) A K W R =
      overhead K W R + 2*mass (w T)^2 + activity w X A T := by
  unfold price activity
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    aligned_eq h.profile_final ((h.zero_iff _).mpr (hz i hi))

end DeGregorio.Crossing
