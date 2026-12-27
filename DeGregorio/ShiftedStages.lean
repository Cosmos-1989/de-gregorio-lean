module
public import DeGregorio.DensityDerivatives

/-! # Differentiating the entire mixed kernel for an arbitrary coefficient -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

def first (c h r s : ℝ) :=
  8 * cubeFirst h r s - 2*c * (nearFirst h r s + farFirst h r s)

def both (c h r s : ℝ) :=
  8 * cubeBoth h r s - 2*c * (nearBoth h r s + nearBoth h s r)

variable {r s h : ℝ}

theorem first_kernel (c : ℝ) (hh : 0 ≤ h) : Kernel (first c h) :=
  ((cubeFirst_kernel hh).scale 8).sub
    (((nearFirst_kernel hh).add (farFirst_kernel hh)).scale (2*c))

theorem both_kernel (c : ℝ) (hh : 0 ≤ h) : Kernel (both c h) :=
  ((cubeBoth_kernel hh).scale 8).sub
    (((nearBoth_kernel hh).add (nearBoth_kernel hh).flip).scale (2*c))

theorem cubic_snd (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    HasDerivAt (cubic h r) (-(cubeFirst h r s)/s) s := by
  refine ((hasDerivAt_const s (1:ℝ)).fun_div
    ((((hasDerivAt_id' s).const_add r).add_const h).fun_pow 3)
    (show (r+s+h)^3 ≠ 0 by positivity)).congr_deriv ?_
  norm_num [cubeFirst]
  field_simp

theorem cubeFirst_fst (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    HasDerivAt (fun t => cubeFirst h t s) (-(cubeBoth h r s)/r) r := by
  refine ((hasDerivAt_const r (3*s)).fun_div
    ((((hasDerivAt_id' r).add_const s).add_const h).fun_pow 4)
    (show (r+s+h)^4 ≠ 0 by positivity)).congr_deriv ?_
  norm_num [cubeBoth]
  field_simp
  ring

theorem mixed_snd (c : ℝ) (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    HasDerivAt (mixed c h r) (-(first c h r s)/s) s := by
  have hn := (K_right hr (add_pos_of_pos_of_nonneg hs hh)).comp s
    ((hasDerivAt_id' s).add_const h)
  have hf := K_left hs (add_pos_of_pos_of_nonneg hr hh)
  refine (((cubic_snd hr hs hh).const_mul 8).fun_sub
    ((hn.fun_add hf).const_mul (2*c))).congr_deriv ?_
  unfold first nearFirst farFirst
  field_simp
  ring

theorem first_fst (c : ℝ) (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    HasDerivAt (fun t => first c h t s) (-(both c h r s)/r) r := by
  have hn := (Ky_left hr (add_pos_of_pos_of_nonneg hs hh)).const_mul (-s)
  have hf := ((Kx_right hs (add_pos_of_pos_of_nonneg hr hh)).comp r
    ((hasDerivAt_id' r).add_const h)).const_mul (-s)
  refine (((cubeFirst_fst hr hs hh).const_mul 8).fun_sub
    ((hn.fun_add hf).const_mul (2*c))).congr_deriv ?_
  unfold both nearBoth
  field_simp
  ring

end DeGregorio.Mixed
