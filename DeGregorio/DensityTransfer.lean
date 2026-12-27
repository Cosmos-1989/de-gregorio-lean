module
public import DeGregorio.ShiftedStages
public import DeGregorio.Transfer

/-! # From densities to primitives on two separated rays -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

variable {h : ℝ}

theorem log_second (c : ℝ) (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (lifted (mixed c h) x)
      (3/2 * lifted (mixed c h) x y - lifted (first c h) x y) y := by
  have hd : HasDerivAt (mass x) (3/2 * mass x y) y := by
    refine (((hasDerivAt_id' y).const_add x).const_mul (3/2)).exp.congr_deriv ?_
    unfold mass
    ring
  have he := (mixed_snd c (exp_pos x) (exp_pos y) hh).comp y (Real.hasDerivAt_exp y)
  refine (hd.fun_mul he).congr_deriv ?_
  simp only [Function.comp_apply,lifted]
  field_simp
  ring

theorem log_first (c : ℝ) (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (fun w => lifted (first c h) w y)
      (3/2 * lifted (first c h) x y - lifted (both c h) x y) x := by
  have hd : HasDerivAt (fun w => mass w y) (3/2 * mass x y) x := by
    refine (((hasDerivAt_id' x).add_const y).const_mul (3/2)).exp.congr_deriv ?_
    unfold mass
    ring
  have he := (first_fst c (exp_pos x) (exp_pos y) hh).comp x (Real.hasDerivAt_exp x)
  refine (hd.fun_mul he).congr_deriv ?_
  simp only [Function.comp_apply,lifted]
  field_simp
  ring

theorem mixed_transfer (c : ℝ) (hh : 0 ≤ h) :
    Transfer (3/2) (lifted (mixed c h)) (lifted (first c h)) (lifted (both c h)) :=
  ⟨(mixed_kernel c hh).logBound,(first_kernel c hh).logBound,(both_kernel c hh).logBound,
    log_second c hh,log_first c hh⟩

theorem density_to_profile {f g : ℝ → ℝ} (hf : Ray.Admissible (3/2) f)
    (hg : Ray.Admissible (3/2) g) (c : ℝ) (hh : 0 ≤ h) :
    physical f g (mixed c h) =
      pairing (Ray.profile (3/2) f) (Ray.profile (3/2) g) (lifted (both c h)) := by
  have k := mixed_kernel c hh
  exact (density_change hf hg k.meas k.logBound).2.trans
    ((mixed_transfer c hh).apply (density_drive hf) (density_drive hg))

theorem lifted_eq (hh : 0 ≤ h) (x y : ℝ) :
    lifted (both (99/100) h) x y = H (exp x) (exp y) h := by
  rw [lifted,mass_eq]
  unfold both H cubeBoth nearBoth Kxy
  have hx := exp_pos x
  have hy := exp_pos y
  rw [add_assoc (exp x) (exp y) h,show exp y + (exp x+h) = exp x + (exp y+h) by ring]
  field_simp
  ring

end DeGregorio.Mixed
