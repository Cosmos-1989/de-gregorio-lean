module
public import DeGregorio.ThetaCost

/-!
# From endpoint strain to interior strain

At the test label inspect the sign of the corrected slope. Its lower
derivative bound allows comparison with one endpoint, with the direction
chosen so that the linear part of the comparison is nonpositive.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace DeGregorio.Flat

def totalError (C M l : ℝ) :=
  loss C (squareScale M l) l * (2 * π) + thetaCost C M * l ^ 451

theorem signed_error {d r : ℝ} (hd : |d| = 1) (hr : r ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    d * (z * r) ≤ |z| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, hd, one_mul, abs_mul, abs_of_nonneg hr.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hr.2

namespace Window
variable {w u X : Field} {a b T C M x y z d : ℝ} (h : Window w u X a b T)
include h

theorem height_step (hi : Initial w u a b C) (hb : FlatBounds w a b M)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hyz : y ≤ z) (hd : |d| = 1)
    (hp : ∀ r ∈ Icc y z, d * profile w u X T r ≤ loss C (squareScale M (b-a)) (b-a)) :
    d * height (dx u T (X T z)) ≤
      d * height (dx u T (X T y)) + totalError C M (b-a) := by
  let L := loss C (squareScale M (b-a)) (b-a)
  have ht : Continuous (theta w X T) := h.flux_smooth.primitive_continuous h.time
  have cj := (h.final.smooth.space_smooth.space T).continuous
  have he := integral_le_boundary hyz
    (f := fun r => -(dx X T r * |theta w X T r|))
    (g := fun r => L * X T r - d * height (dx u T (X T r)))
    (cj.mul ht.abs).neg.continuousOn (fun r hr => by
      have hm := Icc_subset_Icc hy.1 hz.2 hr
      refine ⟨_, ((h.final.smooth.space_deriv T r).const_mul L).fun_sub
        ((h.height_label hm).const_mul d), ?_⟩
      have h₁ := hp r hr
      have h₂ := signed_error hd
        (factor_range (h.strain (right_mem_Icc.mpr h.time) hm)) (theta w X T r)
      have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (h.jac_pos r).le
      dsimp only [L]
      linarith only [h₃])
  rw [intervalIntegral.integral_neg] at he
  have hl : 0 ≤ L := by
    have hs := sub_pos.mpr h.pos
    have hc := hi.nonneg
    unfold L loss squareScale
    positivity
  have hle := mul_le_mul_of_nonneg_left (h.length_le hy hz) hl
  change _ ≤ _ + (L * (2 * π) + _)
  have hθ := h.error_integral hi hb hy hz hyz
  generalize thetaCost C M * (b-a)^451 = E at hθ ⊢
  linarith only [hθ, he, hle]

theorem height_bound (hi : Initial w u a b C) (hb : FlatBounds w a b M)
    (hv : ∀ r ∈ Icc a b, |w T (X T r)| ≤ 1 / 500)
    {Q : ℝ} (ha : height (dx u T (X T a)) ≤ Q) (hz : height (dx u T (X T b)) ≤ Q)
    (hx : x ∈ Icc a b) :
    height (dx u T (X T x)) ≤ Q + totalError C M (b-a) := by
  have hw (r : ℝ) (hr : r ∈ Icc a b) := scale_square (hb.slope r hr)
  rcases le_total (profile w u X T x) 0 with hn|hn
  · have he := h.height_step hi hb (left_mem_Icc.mpr h.pos.le) hx hx.1 (d := 1) abs_one
      (fun r hr => by
        rw [one_mul]
        exact (h.drop hi hw hv (Icc_subset_Icc_right hx.2 hr) hx hr.2).trans
          (add_le_of_nonpos_left hn))
    linarith only [he, ha]
  · have he := h.height_step hi hb hx (right_mem_Icc.mpr h.pos.le) hx.2
      (d := -1) (by norm_num) (fun r hr => by
        linarith only [h.drop hi hw hv hx (Icc_subset_Icc_left hx.1 hr) hr.1, hn])
    linarith only [he, hz]

end Window
end DeGregorio.Flat
