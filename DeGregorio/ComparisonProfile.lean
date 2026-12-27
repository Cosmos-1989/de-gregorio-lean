module
public import DeGregorio.Correction
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# An approximate monotonicity inequality in the initial label

Work throughout in the original coordinate. Multiplication by the
Jacobian converts a uniform physical error into a multiple of the
length of the image interval.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flat

def height (q : ℝ) := 4 * q ^ (-(1 / 4) : ℝ)
def factor (q : ℝ) := q ^ (-(5 / 4) : ℝ)
def profile (w u X : Field) : Field := fun t x =>
  -corrected w u X t x * factor (dx u t (X t x))

theorem height_strict {x y : ℝ} (hx : 0 < x) (hy : x < y) : height y < height x :=
  mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hx hy (by norm_num)) (by norm_num)

theorem height_anti {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : height y ≤ height x :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hy (by norm_num)) (by norm_num)

theorem factor_range {q : ℝ} (hq : 1 ≤ q) : factor q ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg (zero_le_one.trans hq) _,
    Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)⟩

theorem factor_deriv {f : ℝ → ℝ} {x a : ℝ} (hd : HasDerivAt f a x) (hp : 0 < f x) :
    HasDerivAt (fun y => factor (f y)) (a * (-(5 / 4)) * (factor (f x) / f x)) x := by
  unfold factor
  rw [← Real.rpow_sub_one hp.ne']
  exact hd.rpow_const (Or.inl hp.ne')

theorem height_deriv {f : ℝ → ℝ} {x a : ℝ} (hd : HasDerivAt f a x) (hp : 0 < f x) :
    HasDerivAt (fun y => height (f y)) (-a * factor (f x)) x := by
  refine ((hd.rpow_const (p := (-(1 / 4) : ℝ)) (Or.inl hp.ne')).const_mul 4).congr_deriv ?_
  rw [show (-(1 / 4) - 1 : ℝ) = -(5 / 4) by norm_num]
  unfold factor
  ring

theorem profile_bound {q j a b z d v E c C W H : ℝ}
    (hq : 1 ≤ q) (hj : 0 ≤ j) (he : 0 ≤ E) (hc : 0 ≤ C) (hc' : c ≤ C)
    (hw : d ^ 2 ≤ W) (hs : j * v ≤ 1 / 500)
    (hz : (b - d) ^ 2 + z ^ 2 ≤ 2 * v * E)
    (hg : H ≤ c + 6 / 5 * (j * (a ^ 2 + b ^ 2) / q) - E / 20) :
    -C - 3 * W * j ≤ factor q * (-H + 5 / 4 * (a + z) * (a * j) / q) := by
  have hq' := zero_lt_one.trans_le hq
  have h₁ := correction_square (a := a) hj he hs hz
  have h₂ := mul_le_mul_of_nonneg_left hw hj
  have hn := (sq_nonneg d).trans hw
  have h₃ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 3 * j * W by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hq he
  have h₅ : -C - 3 * W * j ≤ -H + 5 / 4 * (a + z) * (a * j) / q := by
    have ha := (le_sub_iff_add_le.mp hg)
    rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ hq'] at ha
    rw [← sub_le_iff_le_add', le_div_iff₀ hq']
    linarith only [ha, h₁, h₂, h₃, h₄, mul_le_mul_of_nonneg_right hc' hq'.le]
  obtain ⟨hf,hf'⟩ := factor_range hq
  have hneg : -C - 3 * W * j ≤ 0 := sub_nonpos.mpr (by
    exact (neg_nonpos.mpr hc).trans (by positivity))
  exact le_trans (by simpa using mul_le_mul_of_nonpos_right hf' hneg)
    (mul_le_mul_of_nonneg_left h₅ hf)

end DeGregorio.Flat
