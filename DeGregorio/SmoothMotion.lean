module
public import DeGregorio.MotionDerivative

/-! # Bootstrapping joint smoothness by averaging on a fixed interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics
open Galerkin

open scoped ContDiff NNReal

variable {u Y : Field}

theorem speed_reg {k : ℕ∞} (hu : Smooth u)
    (h : ContDiff ℝ (↑k) (Function.uncurry Y)) :
    ContDiff ℝ (↑k) (Function.uncurry (speed u Y)) := by
  have v : ContDiff ℝ (↑k) (Function.uncurry u) :=
    ContDiff.of_le hu (by exact WithTop.coe_le_coe.mpr le_top)
  exact v.comp (contDiff_fst.prodMk h)

theorem jac_reg {k : ℕ∞} (hu : Smooth u) (h : ContDiff ℝ (↑k) (Function.uncurry Y)) :
    ContDiff ℝ (↑k) (Function.uncurry (jac u Y)) := by
  let r := fun p : Plane × ℝ => (p.1.1*p.2,p.1.2)
  have hr : ContDiff ℝ (↑k) r := by unfold r; fun_prop
  let v := Function.uncurry (speed (dx u) Y)
  have hv : ContDiff ℝ (↑k) (v ∘ r) := (speed_reg hu.space_smooth h).comp hr
  have he : Function.uncurry (jac u Y) = fun p : Plane =>
      exp (p.1 * (∫ s in (0:ℝ)..1, (v ∘ r) (p,s))) := by
    funext p
    change exp (∫ s in (0:ℝ)..p.1, v (s,p.2)) =
      exp (p.1 • ∫ s in (0:ℝ)..1, v (p.1*s,p.2))
    rw [intervalIntegral.smul_integral_comp_mul_left (fun s => v (s,p.2)) p.1,mul_zero,mul_one]
  rw [he]
  exact (contDiff_fst.mul hv.parametric_intervalIntegral).exp

theorem Motion.smooth (h : Motion u Y) (hu : Smooth u) : Smooth Y := by
  unfold Smooth
  rw [contDiff_infty]
  intro k
  induction k with
  | zero => simpa using h.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (h.derivative hu p).differentiableAt,by simp,?_⟩
    have v := speed_reg (k:=k) hu ih
    have j := jac_reg (k:=k) hu ih
    have e : fderiv ℝ (Function.uncurry Y) =
        fun p : Plane => grad (speed u Y p.1 p.2) (jac u Y p.1 p.2) :=
      funext fun p => (h.derivative hu p).fderiv
    rw [e]
    exact (v.smul (contDiff_const (c:=ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (j.smul (contDiff_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ)))

theorem smooth_flow (hu : Smooth u) (pu : Periodic u) {T : ℝ} (ht : 0 ≤ T) :
    ∃ Y : Field, Smooth Y ∧ (∀ x, Y 0 x = x) ∧
      ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, dt Y s x = u s (Y s x) := by
  obtain ⟨v,X,hv,hX,he⟩ := local_motion hu pu ht
  refine ⟨X,hX.smooth hv,hX.initial,?_⟩
  intro t ht'
  filter_upwards [he t ht'] with s hs
  intro x
  rw [← hs]
  exact (hX.equation s x).deriv

end DeGregorio.Characteristics
