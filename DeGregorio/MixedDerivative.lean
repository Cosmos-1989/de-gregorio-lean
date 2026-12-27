module
public import DeGregorio.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiating the two ordered kernels in Section 10

The two terms place the shift in opposite slots. Compute both orders of
differentiation on the positive quadrant before adding them.
-/

@[expose] public section
open Real Filter Topology
namespace DeGregorio.Mixed

noncomputable def K (r y : ℝ) :=
  (log (1 + r / y) - r / (r + y)) / r ^ 3

noncomputable def J (r s h : ℝ) :=
  8 / (r + s + h) ^ 3 - 2 * (99 / 100) * (K r (s + h) + K s (r + h))

private noncomputable def Ky (r y : ℝ) := -1 / (r * y * (r + y) ^ 2)
private noncomputable def Kx (r y : ℝ) :=
  1 / (r ^ 2 * (r + y) ^ 2) - 3 * (log (1 + r / y) - r / (r + y)) / r ^ 4

noncomputable def Kxy (r y : ℝ) := (3 * r + y) / (r ^ 2 * y * (r + y) ^ 3)

variable {r y s h : ℝ}

private theorem primitive_y (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (fun v => log (1 + r / v) - r / (r + v))
      (-(r ^ 2) / (y * (r + y) ^ 2)) y := by
  have d := hasDerivAt_id' y
  have h₁ := (((hasDerivAt_const y r).fun_div d hy.ne').const_add 1).log
    (show (1 + r / y) ≠ 0 by positivity)
  have h₂ := (hasDerivAt_const y r).fun_div (d.const_add r) (add_pos hr hy).ne'
  convert h₁.fun_sub h₂ using 1
  field_simp
  ring

private theorem K_right (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (fun v => K r v) (Ky r y) y := by
  unfold K Ky
  convert (primitive_y hr hy).div_const (r ^ 3) using 1
  field_simp

private theorem K_left (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (fun x => K x y) (Kx r y) r := by
  have d := hasDerivAt_id' r
  have h₁ := ((d.div_const y).const_add 1).log (show (1 + r / y) ≠ 0 by positivity)
  have h₂ := d.fun_div (d.add_const y) (add_pos hr hy).ne'
  have h₃ : HasDerivAt (fun x => log (1 + x / y) - x / (x + y)) (r / (r + y) ^ 2) r := by
    convert h₁.fun_sub h₂ using 1
    field_simp
    ring
  unfold K Kx
  convert h₃.fun_div (d.fun_pow 3) (pow_ne_zero 3 hr.ne') using 1
  norm_num
  field_simp

private theorem Ky_left (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (fun x => Ky x y) (Kxy r y) r := by
  have d := hasDerivAt_id' r
  have dn := (d.mul_const y).fun_mul ((d.add_const y).fun_pow 2)
  unfold Ky Kxy
  convert (hasDerivAt_const r (-1 : ℝ)).fun_div dn
    (show r * y * (r + y) ^ 2 ≠ 0 by positivity) using 1
  norm_num
  field_simp
  ring

private theorem Kx_right (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (fun v => Kx r v) (Kxy r y) y := by
  have d := hasDerivAt_id' y
  have h₁ := (hasDerivAt_const y (1 : ℝ)).fun_div
    (((d.const_add r).fun_pow 2).const_mul (r ^ 2))
    (show r ^ 2 * (r + y) ^ 2 ≠ 0 by positivity)
  have h₂ := ((primitive_y hr hy).const_mul 3).div_const (r ^ 4)
  unfold Kx Kxy
  convert h₁.fun_sub h₂ using 1
  norm_num
  field_simp
  ring

private theorem J_right (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    deriv (fun y => J r y h) s = -24 / (r + s + h) ^ 4 -
      2 * (99 / 100) * (Ky r (s + h) + Kx s (r + h)) := by
  have d := hasDerivAt_id' s
  have dh := (hasDerivAt_const s (8 : ℝ)).fun_div
    (((d.const_add r).add_const h).fun_pow 3)
    (show (r + s + h) ^ 3 ≠ 0 by positivity)
  have d₁ := (K_right hr (add_pos_of_pos_of_nonneg hs hh)).comp s (d.add_const h)
  have d₂ := K_left hs (add_pos_of_pos_of_nonneg hr hh)
  have hd := dh.fun_sub ((d₁.fun_add d₂).const_mul (2 * (99 / 100)))
  unfold J
  exact hd.deriv.trans (by norm_num; field_simp; ring)

/-- The unweighted mixed derivative of the actual kernel J in Section 9. -/
theorem J_mixed (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    deriv (fun x => deriv (fun y => J x y h) s) r =
      96 / (r + s + h) ^ 5 - 2 * (99 / 100) *
        (Kxy r (s + h) + Kxy s (r + h)) := by
  have he : (fun x => deriv (fun y => J x y h) s) =ᶠ[𝓝 r]
      (fun x => -24 / (x + s + h) ^ 4 -
        2 * (99 / 100) * (Ky x (s + h) + Kx s (x + h))) :=
    (eventually_gt_nhds hr).mono (fun _ hx => J_right hx hs hh)
  rw [he.deriv_eq]
  have d := hasDerivAt_id' r
  have dh := (hasDerivAt_const r (-24 : ℝ)).fun_div
    (((d.add_const s).add_const h).fun_pow 4) (show (r + s + h) ^ 4 ≠ 0 by positivity)
  have d₁ := Ky_left hr (add_pos_of_pos_of_nonneg hs hh)
  have d₂ := (Kx_right hs (add_pos_of_pos_of_nonneg hr hh)).comp r (d.add_const h)
  have hd := dh.fun_sub ((d₁.fun_add d₂).const_mul (2 * (99 / 100)))
  exact hd.deriv.trans (by norm_num; field_simp; ring)

end DeGregorio.Mixed
