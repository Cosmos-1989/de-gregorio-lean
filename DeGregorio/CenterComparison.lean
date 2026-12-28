module
public import DeGregorio.CaptureBounds

/-! # An upper bound for the Fisher source by a finite collection of full moments -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {ι : Type*} {X : ι → ℝ} {Z A : Finset ι} {f : ℝ → ℝ} {a b z r W : ℝ}
variable {Y c S K₀ K₁ : ℝ} (g : LevelBounds f c S K₀ K₁) (hu : level f c K₀ K₁ ≤ Y)
  (hw : 1 ≤ W)

structure Selection (f : ℝ → ℝ) (X : ι → ℝ) (Z A : Finset ι) (a W : ℝ) : Prop where
  centers : ∀ i ∈ Z, f (X i) = 0
  active : ∀ i ∈ A, f (X i) = 0
  capture : Captures f X Z a W
  separate : ∀ i ∈ Z, Separates f X A (X i) W

def price (f : ℝ → ℝ) (X : ι → ℝ) (A : Finset ι) (K W Y : ℝ) :=
  overhead K W Y + 2*mass f^2 + ∑ i ∈ A, aligned f (X i)

include g hu hw

theorem compare (h : Selection f X Z A a W) :
    interaction f ≤ (∑ i ∈ Z, central f (X i)) +
      (1+(Z.card:ℝ))*price f X A K₁ W Y := by
  have hh := capture g hu hw h.capture h.centers
  rw [Finset.sum_add_distrib] at hh
  have hm : (∑ i ∈ Z, aligned f (X i)) ≤ Z.card * price f X A K₁ W Y := by
    have he := Finset.sum_le_sum (s:=Z) (fun i hi =>
      separate g hu hw (h.separate i hi) (h.centers i hi) h.active)
    simpa only [price,Finset.sum_const,nsmul_eq_mul] using he
  have hp : overhead K₁ W Y + mass f^2 ≤ price f X A K₁ W Y := by
    unfold price
    exact le_add_of_le_of_nonneg (add_le_add le_rfl (by linarith only [sq_nonneg (mass f)]))
      (Finset.sum_nonneg fun _ _ => aligned_nn _ _)
  linarith only [hh,hm,hp]

end DeGregorio.Crossing
