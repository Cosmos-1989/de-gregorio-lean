module
public import DeGregorio.SeparateRow
public import DeGregorio.CoverIntegral

/-! # From covering the large values to bounds for the signed integrals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {ι : Type*} {X : ι → ℝ} {Z A : Finset ι} {f : ℝ → ℝ} {a b z r W : ℝ}
variable {Y c S K₀ K₁ : ℝ} (g : LevelBounds f c S K₀ K₁) (hu : level f c K₀ K₁ ≤ Y)
  (hw : 1 ≤ W)

include g hu hw

theorem capture (h : Captures f X Z a W) (hz : ∀ j ∈ Z, f (X j) = 0) :
    interaction f ≤ overhead K₁ W Y + mass f^2 +
      ∑ i ∈ Z, (central f (X i) + aligned f (X i)) := by
  have hf := g.data.smooth
  have hd := soft_bound g hu hw
  have ht := trace_tail hf
  have hg i hi := against_integral hf (hz i hi)
  rw [interaction_eq hf]
  refine (cover_integral (G:=fun i => through against f (X i)) (Z:=Z)
    (imbalance_int hf) hd.1 ht.1 (fun i hi => (hg i hi).1)
    (fun _ _ _ hr => through_nn _ _ hr.le) (fun _ hr => capture_row hf h (zero_le_one.trans hw) hr)
    (fun _ hr => imbalance_far hf hr)).trans ?_
  exact add_le_add (add_le_add hd.2 ht.2) (Finset.sum_le_sum fun i hi => (hg i hi).2.le)

theorem separate (h : Separates f X A z W) (hz : f z = 0)
    (ha : ∀ j ∈ A, f (X j) = 0) :
    aligned f z ≤ overhead K₁ W Y + 2*mass f^2 + ∑ i ∈ A, aligned f (X i) := by
  have hf := g.data.smooth
  have hy := g.one.trans hu
  have hl := weight_int hy
  have ht := trace_tail hf
  have h₁ : ∀ x, |f x| ≤ |x-z| * Y := fun x =>
    (g.data.linear hz x).1.trans (mul_le_mul_of_nonneg_left
      (g.available.trans hu) (abs_nonneg _))
  have h₂ := ht.1.integrable.const_mul 2
  have h₃ := hl.1.integrable.const_mul (2*W*Y)
  have hi := cover_integral (G:=fun i => through same f (X i)) (Z:=A)
    (through_integral (same_int hf hz)).1 h₃ h₂
    (fun i ha' => (through_integral (same_int hf (ha i ha'))).1)
    (fun _ _ _ hr => same_nn _ _ hr.le) (fun _ hr => separate_row hf.1.continuous h h₁ hy hw hr)
    (fun _ hr => through_far hf same_cont same_le hr z)
  refine hi.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · rw [integral_const_mul]
    have hp := zero_lt_one.trans_le hy
    have hw' := zero_lt_one.trans_le hw
    have hk := k_one g
    have hL : 0 < L Y := add_pos_of_pos_of_nonneg one_pos (log_nonneg hy)
    apply (mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ 2*W*Y by positivity)).trans
    unfold overhead
    linarith only [le_mul_of_one_le_left (show 0 ≤ W*Y*L Y by positivity) hk,
      show 0 ≤ W*Y*L Y by positivity]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht.2 two_pos.le

end DeGregorio.Crossing
