module
public import DeGregorio.OrientedSource
public import DeGregorio.InteriorPrice

/-! # Uniform and fourth-root bounds for the strain of a discarded source -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Line Material


structure Limited (Q : ℝ → ℝ) (W Y : ℝ) : Prop where
  high : 1 ≤ Y
  cap : 1 ≤ W
  cont : Continuous Q
  bound : ∀ x, |Q x| ≤ 208*W*L Y
  modulus : ∀ x y, |Q x-Q y| ≤ 1280*W*Y*√(√|x-y|)

variable {f : ℝ → ℝ} {P W Y : ℝ}

theorem limit_strain (ht : Flux.Test f P) (hw : 1 ≤ W) (hy : 1 ≤ Y)
    (hh : Flux.Half f (4*W*Y)) (hf : ∀ x, |f x| ≤ W) : Limited (transform f) W Y := by
  have hp := zero_lt_one.trans_le hw
  have hy' := zero_lt_one.trans_le hy
  have hl := Closure.one_log hy
  have hl' := zero_lt_one.trans_le hl
  have hb (x : ℝ) : |transform f x| ≤ 208*W*L Y := by
    have hi := uniform ht hy hh (W:=W*L Y) (by positivity)
      (fun y => mul_le_mul_of_nonneg_right (hf y) hl'.le)
      ht.periodicH_cont ht.periodicH_periodic ht.periodicH_hilbert x
    rw [← scale_H,abs_mul,abs_of_pos pi_pos]
    refine (mul_le_mul pi_lt_four.le hi (abs_nonneg _) (by norm_num)).trans ?_
    linarith only [le_mul_of_one_le_right hp.le hl]
  refine ⟨hy,hw,ht.transform_cont,hb,fun x y => ?_⟩
  rcases le_total |x-y| 1 with hd|hd
  · have hi := quarter ht hh ht.periodicH_cont ht.periodicH_periodic ht.periodicH_hilbert x y hd
    rw [← scale_H,← scale_H f y,← mul_sub,abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul pi_lt_four.le hi (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hm : L Y ≤ Y := by unfold L; linarith only [log_le_sub_one_of_pos hy']
  have he : 1 ≤ √(√|x-y|) := one_le_sqrt.mpr (one_le_sqrt.mpr hd)
  refine ((abs_sub _ _).trans (add_le_add (hb x) (hb y))).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) he)
  linarith only [mul_le_mul_of_nonneg_left hm hp.le,show 0 ≤ W*Y by positivity]

end DeGregorio.Local
