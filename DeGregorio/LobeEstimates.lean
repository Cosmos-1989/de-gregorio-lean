module
public import DeGregorio.ZeroSlopes
public import DeGregorio.CrossingKernel

/-!
# A pair on opposite sides of a root

The positive and negative parts are contractions. Taylor remainders
therefore carry the actual distance to the root, so the same polynomial
kernel bounds the error and gives the leading term.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flux

def pair (f : ℝ → ℝ) (r x : ℝ) := max (f x) 0 * max (-f (x+r)) 0

theorem pair_nonneg (f : ℝ → ℝ) (r x : ℝ) : 0 ≤ pair f r x :=
  mul_nonneg (le_max_right _ _) (le_max_right _ _)

theorem large_product {p n c d L R : ℝ} (hp : |p - c*L| ≤ d*L)
    (hn : |n - c*R| ≤ d*R) (hn' : 0 ≤ n)
    (hd : 0 ≤ d) (hc : d ≤ c) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    |p*n - c^2*(L*R)| ≤ 3*d*c*(L*R) := by
  have hc' := hd.trans hc
  have hu : n ≤ 2*c*R := by linarith only [(abs_le.mp hn).2, mul_le_mul_of_nonneg_right hc hr]
  rw [show p*n - c^2*(L*R) = (p-c*L)*n + c*L*(n-c*R) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hn',abs_of_nonneg (mul_nonneg hc' hl)]
  refine (add_le_add
    (mul_le_mul hp hu hn' (mul_nonneg hd hl))
    (mul_le_mul_of_nonneg_left hn (mul_nonneg hc' hl))).trans_eq ?_
  ring

theorem small_product {p n c B r L R : ℝ} (hp : |p - c*L| ≤ B*r*L)
    (hn : |n - c*R| ≤ B*r*R) (hp' : 0 ≤ p) (hn' : 0 ≤ n)
    (hb : 0 ≤ B) (hr : 0 ≤ r) (hc : c ≤ B*r) (hl : L ∈ Icc 0 r) (hm : R ∈ Icc 0 r) :
    p*n ≤ 4*B^2*r^4 := by
  have bound {x y : ℝ} (hx : |x - c*y| ≤ B*r*y) (hy : y ∈ Icc 0 r) :
      x ≤ 2*B*r^2 := by
    linarith only [(abs_le.mp hx).2, mul_le_mul_of_nonneg_right hc hy.1,
      mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hb hr)]
  exact (mul_le_mul (bound hp hl) (bound hn hm) hn' (hp'.trans (bound hp hl))).trans_eq (by ring)

namespace Profile
variable {f : ℝ → ℝ} {B : ℝ} (h : Profile f B)
include h

theorem affine_error {r a x y : ℝ} (ha : a ∈ Icc x (x+r))
    (hy : y ∈ Icc x (x+r)) :
    |f y - deriv f a * (y-a) - f a| ≤ B*r*|y-a| := by
  let F := fun z => f z - deriv f a * (z-a)
  have hd (z : ℝ) : HasDerivAt F (deriv f z - deriv f a) z := by
    simpa only [mul_one] using
      (h.diff z).hasDerivAt.fun_sub (((hasDerivAt_id' z).sub_const a).const_mul (deriv f a))
  have hl (z : ℝ) (ht : z ∈ Icc x (x+r)) : ‖deriv F z‖ ≤ B*r := by
    rw [(hd z).deriv, norm_eq_abs]
    exact (h.lip z a).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [ha.2,ht.1], by linarith [ha.1,ht.2]⟩) h.pos.le)
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt) hl ha hy
  simpa [F, norm_eq_abs] using he

theorem linear_error {r a x y : ℝ} (ha : a ∈ Icc x (x+r)) (hz : f a = 0)
    (hy : y ∈ Icc x (x+r)) :
    |f y - deriv f a * (y-a)| ≤ B*r*|y-a| := by
  simpa only [hz, sub_zero] using h.affine_error ha hy

theorem secant_error {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |(f (x+r) - f x)/r - deriv f x| ≤ B*r := by
  have hx : x ≤ x+r := by linarith
  have hm := h.affine_error (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  rw [add_sub_cancel_left, abs_of_pos hr, sub_right_comm] at hm
  rwa [div_sub' hr.ne', mul_comm r (deriv f x), abs_div, abs_of_pos hr,
    div_le_iff₀ hr]

theorem lobe {x r a : ℝ} (ha : a ∈ Ioo x (x+r)) (hz : f a = 0) :
    let c := max (-deriv f a) 0
    |max (f x) 0 - c*(a-x)| ≤ B*r*(a-x) ∧
    |max (-f (x+r)) 0 - c*(x+r-a)| ≤ B*r*(x+r-a) := by
  have hr : x ≤ x+r := ha.1.le.trans ha.2.le
  have hc := Ioo_subset_Icc_self ha
  have hp := h.linear_error hc hz (left_mem_Icc.mpr hr)
  have hn := h.linear_error hc hz (right_mem_Icc.mpr hr)
  rw [abs_of_neg (sub_neg.mpr ha.1), neg_sub] at hp
  rw [abs_of_pos (sub_pos.mpr ha.2)] at hn
  dsimp only
  rw [max_mul_of_nonneg _ _ (sub_nonneg.mpr ha.1.le),
      max_mul_of_nonneg _ _ (sub_nonneg.mpr ha.2.le),zero_mul,zero_mul]
  constructor
  · refine (abs_max_sub_max_le_abs ..).trans ?_
    rwa [show -deriv f a * (a-x) = deriv f a * (x-a) by ring]
  · refine (abs_max_sub_max_le_abs ..).trans ?_
    rwa [show -f (x+r) - -deriv f a * (x+r-a) =
      -(f (x+r) - deriv f a * (x+r-a)) by ring, abs_neg]

end Profile
end DeGregorio.Flux
