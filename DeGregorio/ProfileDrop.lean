module
public import DeGregorio.ComparisonProfile

/-!
# The corrected slope loses little across the arc

A multiple of the label and a multiple of the current position supply
primitives of the two errors in the derivative. Their total increases
depend only on the original and transported lengths.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio.Flat
open Flow

def loss (C W l : ℝ) := (C + 1) * l + 3 * W * (2 * π)

namespace Window
variable {w u X : Field} {a b T C W x y z : ℝ} (h : Window w u X a b T)
include h

theorem q_label (x : ℝ) : HasDerivAt (fun r => dx u T (X T r))
    (dx (dx u) T (X T x) * dx X T x) x :=
  (h.final.hu.space_smooth.space_deriv T _).comp x (h.final.smooth.space_deriv T x)

theorem height_label (hx : x ∈ Icc a b) :
    HasDerivAt (fun r => height (dx u T (X T r)))
      (dx X T x * (profile w u X T x + theta w X T x * factor (dx u T (X T x)))) x := by
  refine (height_deriv (h.q_label x) (h.strain_pos hx)).congr_deriv ?_
  unfold profile corrected
  ring

theorem profile_label (hx : x ∈ Icc a b) :
    HasDerivAt (profile w u X T)
      (factor (dx u T (X T x)) * (-correctedSlope w u X T x +
        5 / 4 * (dx (dx u) T (X T x) + theta w X T x) * (dx (dx u) T (X T x) * dx X T x) /
          dx u T (X T x))) x := by
  refine ((h.corrected_label x).fun_neg.fun_mul
    (factor_deriv (h.q_label x) (h.strain_pos hx))).congr_deriv ?_
  unfold corrected
  ring

theorem profile_lower (hi : Initial w u a b C) (hx : x ∈ Icc a b)
    (hw : dx w 0 x ^ 2 ≤ W) (hv : |w T (X T x)| ≤ 1 / 500) :
    ∃ d, HasDerivAt (profile w u X T) d x ∧ -(C + 1) - 3 * W * dx X T x ≤ d := by
  have hs : dx X T x * |w 0 x| ≤ 1 / 500 := by
    rw [h.advect, abs_mul, abs_of_pos (h.jac_pos x), mul_comm] at hv
    exact hv
  have hc : dx (dx (dx u)) 0 x ≤ C + 1 := by
    nlinarith only [hi.curvature x hx, sq_nonneg (dx (dx (dx u)) 0 x - 1)]
  exact ⟨_, h.profile_label hx, profile_bound (h.strain (right_mem_Icc.mpr h.time) hx)
    (h.jac_pos x).le (h.cost_nonneg x) (add_nonneg hi.nonneg zero_le_one) hc hw hs
    (h.error_bound hx) (h.gradient hx)⟩

theorem length_le (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) : X T z - X T y ≤ 2 * π := by
  rw [← h.length]
  exact h.image_bound (by linarith [h.size, hy.1, hz.2, pi_gt_three])

theorem drop (hi : Initial w u a b C)
    (hw : ∀ x ∈ Icc a b, dx w 0 x ^ 2 ≤ W)
    (hv : ∀ x ∈ Icc a b, |w T (X T x)| ≤ 1 / 500)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hyz : y ≤ z) :
    profile w u X T y ≤ profile w u X T z + loss C W (b - a) := by
  have he := integral_le_boundary hyz (f := fun _ => 0)
    (g := fun x => profile w u X T x + (C + 1) * x + 3 * W * X T x)
    continuousOn_const (fun x hx => by
      have hm := Icc_subset_Icc hy.1 hz.2 hx
      obtain ⟨d,hd,hl⟩ := h.profile_lower hi hm (hw x hm) (hv x hm)
      exact ⟨_, (hd.fun_add ((hasDerivAt_id' x).const_mul (C+1))).fun_add
        ((h.final.smooth.space_deriv T x).const_mul (3*W)), by linarith only [hl]⟩)
  rw [intervalIntegral.integral_zero] at he
  have wn := (sq_nonneg _).trans (hw y hy)
  have hc := add_nonneg hi.nonneg zero_le_one
  unfold loss
  linarith only [he, mul_le_mul_of_nonneg_left (h.length_le hy hz) (show 0 ≤ 3 * W by positivity),
    mul_le_mul_of_nonneg_left (show z - y ≤ b - a by linarith [hy.1, hz.2]) hc]

end Window
end DeGregorio.Flat
