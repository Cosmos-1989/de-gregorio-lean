module
public import DeGregorio.LobeEstimates
public import DeGregorio.EndpointSigns

/-!
# Taylor bounds from either endpoint of a sign arc

Write G for the absolute derivative and d for the distance to a
zero. A single Taylor bound at the interior point controls both
the linear approximation to the value and the error in the pole.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
namespace Fisher

def density (f : ℝ → ℝ) (x : ℝ) := (deriv f x)^2 / |f x|

def remainder (f : ℝ → ℝ) (l r x : ℝ) :=
  density f x - |deriv f l|/(x-l) - |deriv f r|/(r-x)

theorem density_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ density f x :=
  div_nonneg (sq_nonneg _) (abs_nonneg _)

theorem pole_lower {v G s B d : ℝ} (hv : 0 < v) (hd : 0 < d)
    (ht : |v-G*d| ≤ B*d^2) (hs : |G-s| ≤ B*d) :
    s/d - 2*B ≤ G^2/v := by
  have he : s/d - 2*B ≤ (G-B*d)/d := by
    rw [div_sub' hd.ne',div_le_div_iff_of_pos_right hd]
    linarith only [(abs_le.mp hs).1]
  refine he.trans ?_
  rcases le_total G (B*d) with h|h
  · exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le).trans (by positivity)
  rw [div_le_div_iff₀ hd hv]
  have ht' : v ≤ G*d+B*d^2 := by linarith [(abs_le.mp ht).2]
  refine (mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr h)).trans ?_
  linarith only [mul_nonneg (sq_nonneg (B*d)) hd.le]

theorem pole_upper {v G s B d : ℝ} (hv : 0 < v) (hd : 0 < d) (hB : 0 < B)
    (ht : |v-G*d| ≤ B*d^2) (hs : |G-s| ≤ B*d) (hc : 2*B*d ≤ G) :
    G^2/v ≤ s/d + 3*B := by
  have he : (G+2*B*d)/d ≤ s/d+3*B := by
    field_simp
    linarith only [(abs_le.mp hs).2]
  refine le_trans ?_ he
  rw [div_le_div_iff₀ hv hd]
  have ht' : G*d-B*d^2 ≤ v := by linarith [(abs_le.mp ht).1]
  have hp : 0 ≤ G+2*B*d := add_nonneg ((by positivity : 0 ≤ 2*B*d).trans hc) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' hp)
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B*d^2)]

end Fisher

namespace Flux.Profile
variable {f : ℝ → ℝ} {B : ℝ} (h : Profile f B)
include h

theorem taylor (x y : ℝ) :
    |f y - deriv f x * (y-x) - f x| ≤ B*|y-x|^2 := by
  rw [sq,← mul_assoc]
  rcases le_total x y with he|he
  · have hi : x+|y-x| = y := by rw [abs_of_nonneg (sub_nonneg.mpr he)]; ring
    exact h.affine_error (x := x) (by rw [hi]; exact left_mem_Icc.mpr he)
      (by rw [hi]; exact right_mem_Icc.mpr he)
  have hi : y+|y-x| = x := by rw [abs_of_nonpos (sub_nonpos.mpr he)]; ring
  exact h.affine_error (x := y) (by rw [hi]; exact right_mem_Icc.mpr he)
    (by rw [hi]; exact left_mem_Icc.mpr he)

theorem at_endpoint {z : ℝ} (hz : f z = 0) (x : ℝ) :
    abs (|f x| - |deriv f x| * |x-z|) ≤ B * |x-z|^2 ∧
    abs (|deriv f x| - |deriv f z|) ≤ B * |x-z| := by
  refine ⟨?_,(abs_abs_sub_abs_le_abs_sub _ _).trans (h.lip _ _)⟩
  have he := h.taylor x z
  rw [hz,zero_sub,← mul_neg,neg_sub,abs_sub_comm z x,
    abs_sub_comm _ (f x)] at he
  rw [← abs_mul]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans he

end Flux.Profile
end DeGregorio
