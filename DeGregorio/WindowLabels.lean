module
public import DeGregorio.LargeLabels

/-! # Two finite sets of labels independent of the regular time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Gaps


structure Windows (f : ℝ → ℝ) (E : Set ℝ) (c : ℝ) (Z A : Finset ℝ) : Prop where
  kinds : ∀ i ∈ Z, i ∈ retained f E ∨ i ∈ E
  active : ∀ i ∈ A, i ∈ E
  span : ∀ i ∈ retained f E, i ∈ Icc c (c+8*π) → i ∈ Z
  around : ∀ i ∈ Z, ∀ j ∈ E, j ∈ Icc (i-8*π) (i+8*π) → j ∈ A
  inside : ∀ i ∈ Z, i ∈ E → i ∈ A

variable {f : ℝ → ℝ} {E : Set ℝ} {c : ℝ} {Z A : Finset ℝ}

theorem windows (hf : SmoothDatum f) (hs : Sparse E) (c : ℝ)
    (extra : Finset ℝ) (he : ∀ i ∈ extra, i ∈ retained f E ∨ i ∈ E) :
    ∃ Z A, Windows f E c Z A ∧ extra ⊆ Z := by
  classical
  have ht : (retained f E ∩ Icc c (c+8*π)).Finite :=
    (ends_sparse hf.2 hs c (c+8*π)).subset (fun _ hi => ⟨hi.1.1,hi.2⟩)
  let Z := extra ∪ ht.toFinset
  let A := Z.biUnion (fun i => (hs (i-8*π) (i+8*π)).toFinset)
  have hh (i) (hi : i ∈ Z) (j) (hj : j ∈ E) (hr : j ∈ Icc (i-8*π) (i+8*π)) : j ∈ A :=
    Finset.mem_biUnion.mpr ⟨i,hi,Finite.mem_toFinset _ |>.mpr ⟨hj,hr⟩⟩
  refine ⟨Z,A,⟨?_,?_,?_,hh,fun i hi h => hh i hi i h
      ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩⟩,Finset.subset_union_left⟩
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (he i) (fun g => Or.inl (ht.mem_toFinset.mp g).1)
  · intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact ((hs (j-8*π) (j+8*π)).mem_toFinset.mp hj).1
  exact fun i hi hh' => Finset.mem_union.mpr (.inr (ht.mem_toFinset.mpr ⟨hi,hh'⟩))

theorem Windows.zeros (p : Windows f E c Z A) (hz : ∀ i ∈ E, f i = 0)
    (i : ℝ) (hi : i ∈ Z) : f i = 0 :=
  (p.kinds i hi).elim (fun h => endpoint_zero h.1) (hz i)

end DeGregorio.Crossing
