module
public import DeGregorio.IncomingRay
public import DeGregorio.OppositeRay

/-! # Accumulating the opposite-sign contributions with multiplicity one -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Mixed


namespace Division

variable {ι : Type*} (d : Division ι) {g : ℝ → ℝ} {ε r s : ℝ} {i j k : ι}

theorem column_int (g : ℝ → ℝ)
    (ha : ∀ σ, direction σ → ∀ j, Ray.Admissible (3/2) (d.ray g σ j))
    (he : direction ε) (i j : ι) :
    let F := fun q : ℝ × ℝ => d.ray g ε i q.1 * d.incoming g ε i j q.2 * K q.1 q.2
    Integrable F Ray.quadrant ∧ (∫ q, F q ∂Ray.quadrant) = d.entry g ε i j offset := by
  by_cases hu : d.gap ε i j < 1
  · simp only [incoming,entry,ite_eq_left hu]
    exact shift_column (d.gap_nn ε i j) (fun x hx => d.ray_left hx)
      (fun x hx => d.ray_left hx) (ha _ he i) (ha _ (reverse_dir he) j)
  simp [incoming,entry,hu]

variable [Fintype ι]

def rowDensity (g : ℝ → ℝ) (ε : ℝ) (i : ι) (q : ℝ × ℝ) :=
  d.ray g ε i q.1 * (∑ j, d.incoming g ε i j q.2) * K q.1 q.2

theorem row_int (g : ℝ → ℝ)
    (ha : ∀ σ, direction σ → ∀ j, Ray.Admissible (3/2) (d.ray g σ j))
    (he : direction ε) (i : ι) :
    Integrable (d.rowDensity g ε i) Ray.quadrant ∧
      (∫ q, d.rowDensity g ε i q ∂Ray.quadrant) = d.row g ε i := by
  let F := fun j (q : ℝ × ℝ) => d.ray g ε i q.1 * d.incoming g ε i j q.2 * K q.1 q.2
  have hi (j : ι) (_ : j ∈ Finset.univ) : Integrable (F j) Ray.quadrant :=
    (d.column_int g ha he i j).1
  have hx : d.rowDensity g ε i = fun q => ∑ j, F j q := by
    ext q
    simp only [F,rowDensity,Finset.mul_sum,Finset.sum_mul]
  rw [hx]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,row]
  exact Finset.sum_congr rfl (fun j _ => (d.column_int g ha he i j).2)

theorem incoming_le (he : direction ε) (hp : Function.Periodic g (2*π)) (i : ι) (s : ℝ) :
    (∑ j, d.incoming g ε i j s) ≤ max (flipped (oriented ε g (d.mid i)) s) 0 := by
  classical
  by_cases h : ∃ j, d.incoming g ε i j s ≠ 0
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single j,d.incoming_value he hp hj]
    · exact le_max_left _ _
    · exact fun k _ hne => Classical.byContradiction fun hk => hne (d.incoming_unique he hk hj)
    simp
  push Not at h
  simp only [h,Finset.sum_const_zero,le_max_iff,le_refl,or_true]

theorem row_le (he : direction ε) (hp : Function.Periodic g (2*π)) (hf : d.Fits g)
    (i : ι) (hr : 0 < r) (hs : 0 < s) :
    d.rowDensity g ε i (r,s) ≤ d.ray g ε i r *
      (max (flipped (oriented ε g (d.mid i)) s) 0 * K r s) := by
  rw [rowDensity,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (d.incoming_le he hp i s) (K_nonneg hr hs)) (hf.nonneg he i r)

end Division
end DeGregorio.Local
