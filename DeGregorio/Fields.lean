module
public import DeGregorio.Equation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DeGregorio.Interval

/-!
# Partial derivatives, transport and the commutator

All derivatives below are actual derivatives of scalar functions.
Commutation of the two partials follows from the symmetry of the second
Fréchet derivative on the space-time plane.
-/

@[expose] public section
open scoped ContDiff
namespace DeGregorio

theorem periodic_deriv {f : ℝ → ℝ} {p : ℝ} (h : Function.Periodic f p) :
    Function.Periodic (deriv f) p := by
  intro x
  rw [← deriv_comp_add_const, show (fun y => f (y + p)) = f from funext h]

theorem Periodic.space {f : Field} (h : Periodic f) : Periodic (dx f) :=
  fun t => periodic_deriv (h t)

namespace Smooth

variable {f u : Field} (hf : Smooth f)
include hf

theorem toDiff : Differentiable ℝ (Function.uncurry f) := (contDiff_infty_iff_fderiv.mp hf).1

theorem space (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  ContDiff.comp (f := fun x : ℝ => (t,x)) hf (contDiff_const.prodMk contDiff_id)

theorem time (x : ℝ) : ContDiff ℝ ∞ (fun t => f t x) :=
  ContDiff.comp (f := fun t : ℝ => (t,x)) hf (contDiff_id.prodMk contDiff_const)

theorem space_deriv (t x : ℝ) : HasDerivAt (f t) (dx f t x) x :=
  ((contDiff_infty_iff_deriv.mp (hf.space t)).1 x).hasDerivAt

theorem time_deriv (t x : ℝ) : HasDerivAt (fun s => f s x) (dt f t x) t :=
  ((contDiff_infty_iff_deriv.mp (hf.time x)).1 t).hasDerivAt

theorem x_repr (t x : ℝ) :
    dx f t x = fderiv ℝ (Function.uncurry f) (t,x) (0,1) := by
  exact ((hf.toDiff (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv

theorem t_repr (t x : ℝ) :
    dt f t x = fderiv ℝ (Function.uncurry f) (t,x) (1,0) := by
  exact ((hf.toDiff (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv

theorem space_smooth : Smooth (dx f) := by
  unfold Smooth
  rw [show Function.uncurry (dx f) = fun z : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry f) z (0,1) from funext fun z => hf.x_repr z.1 z.2]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem time_smooth : Smooth (dt f) := by
  unfold Smooth
  rw [show Function.uncurry (dt f) = fun z : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry f) z (1,0) from funext fun z => hf.t_repr z.1 z.2]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem jet (j : ℕ) : Smooth (fun t => iteratedDeriv j (f t)) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact ih.space_smooth

set_option maxHeartbeats 650000 in
theorem mixed (t x : ℝ) : dt (dx f) t x = dx (dt f) t x := by
  have h₂ := ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) (t,x)).hasFDerivAt
  have h₁ := (h₂.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).clm_apply (hasDerivAt_const t (0,1))
  have h₀ := (h₂.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).clm_apply (hasDerivAt_const x (1,0))
  have sym := (show ContDiffAt ℝ ∞ (Function.uncurry f) (t,x) from ContDiff.contDiffAt hf
    ).isSymmSndFDerivAt (by simp)
  have ht : dt (dx f) t x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t,x) (1,0) (0,1) := by
    unfold dt
    simp_rw [hf.x_repr]
    simpa only [Function.comp_apply, map_zero, add_zero] using! h₁.deriv
  have hx : dx (dt f) t x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t,x) (0,1) (1,0) := by
    rw [dx, show dt f t = fun z => fderiv ℝ (Function.uncurry f) (t,z) (1,0)
      from funext (hf.t_repr t)]
    simpa only [Function.comp_apply, map_zero, add_zero] using! h₀.deriv
  exact ht.trans ((sym (1,0) (0,1)).trans hx.symm)

theorem particle {X : ℝ → ℝ} {t : ℝ} (hX : HasDerivAt X (u t (X t)) t) :
    HasDerivAt (fun s => f s (X s)) (material u f t (X t)) t := by
  have hd := (hf.toDiff (t,X t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk hX)
  have he : ((1,u t (X t)) : ℝ × ℝ) = (1,0) + u t (X t) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul, ← hf.x_repr, ← hf.t_repr] at hd
  exact hd

theorem commute (hu : Smooth u) (t x : ℝ) :
    dx (material u f) t x = material u (dx f) t x + dx u t x * dx f t x := by
  have hd := ((hf.time_smooth.space_deriv t x).fun_add
    ((hu.space_deriv t x).fun_mul (hf.space_smooth.space_deriv t x))).deriv
  rw [← hf.mixed] at hd
  change dx (material u f) t x = _ at hd
  rw [hd, material]
  ring

end Smooth

theorem slope_at {w u : Field} (hw : Smooth w) (hu : Smooth u)
    (t : ℝ) (he : ∀ z, material u w t z = dx u t z * w t z) (x : ℝ) :
    material u (dx w) t x = w t x * dx (dx u) t x := by
  have hd := ((hu.space_smooth.space_deriv t x).fun_mul
    (hw.space_deriv t x)).deriv
  rw [← show material u w t = fun z => dx u t z * w t z from funext he] at hd
  change dx (material u w) t x = _ at hd
  rw [hw.commute hu] at hd
  linarith only [hd]

theorem Solution.transport_slope {w₀ : ℝ → ℝ} {w u : Field} (h : Solution w₀ w u)
    (t x : ℝ) : material u (dx w) t x = w t x * dx (dx u) t x := by
  exact slope_at h.vorticity h.velocity t (h.equation t) x

end DeGregorio
