module
public import DeGregorio.GradientKernel

/-! # From the comparison kernel on primitives to two logarithmic derivatives -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed
variable {h : ℝ}

theorem base_left (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (fun v => base h v y) (base h x y * center h x y) x := by
  have hx := exp_pos x
  refine ((W_deriv_left hx (exp_pos y) hh).comp x (Real.hasDerivAt_exp x)).congr_deriv ?_
  rw [div_mul_cancel₀ _ hx.ne']
  rfl

theorem base_right (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (base h x) (base h x y * center h y x) y := by
  have hy := exp_pos y
  refine ((W_deriv_right (exp_pos x) hy hh).comp y (Real.hasDerivAt_exp y)).congr_deriv ?_
  rw [div_mul_cancel₀ _ hy.ne',center,share,add_comm (exp y)]
  rfl

theorem center_left (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (center h y) (share h x y * share h y x) x := by
  have d := ((Real.hasDerivAt_exp x).const_add (exp y)).add_const h
  have ht := (hasDerivAt_const x (exp y)).fun_div d
    (show exp y + exp x + h ≠ 0 by positivity)
  refine (ht.const_sub (1/2)).congr_deriv ?_
  rw [share,share,add_comm (exp x)]
  field_simp
  ring

theorem comparison_right (c : ℝ) (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (comparison c h x)
      (0 * comparison c h x y - stage c h x y) y := by
  have hb := base_right hh x y
  refine (((hb.fun_pow 3).const_mul 8).fun_add (hb.const_mul (9-4*c))).congr_deriv ?_
  norm_num [stage]
  ring

theorem stage_left (c : ℝ) (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (fun v => stage c h v y)
      (0 * stage c h x y - finalKernel c h x y) x := by
  have hb := base_left hh x y
  have hd := ((hb.fun_pow 2).const_mul 24).add_const (9-4*c)
  refine (((hd.fun_mul hb).fun_mul (center_left hh x y)).neg).congr_deriv ?_
  norm_num [finalKernel]
  ring

theorem comparison_transfer (c : ℝ) (hh : 0 ≤ h) :
    Transfer 0 (comparison c h) (stage c h) (finalKernel c h) :=
  ⟨comparison_control c hh,stage_control c hh,final_control c hh,
    comparison_right c hh,stage_left c hh⟩

theorem profile_to_gradient {F G X Y : ℝ → ℝ} (f : Ray.Signal F X) (g : Ray.Signal G Y)
    (c : ℝ) (hh : 0 ≤ h) :
    pairing F G (finalKernel c h) = pairing X Y (comparison c h) :=
  ((comparison_transfer c hh).apply (gradient_drive f) (gradient_drive g)).symm

end DeGregorio.Mixed
