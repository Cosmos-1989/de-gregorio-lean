module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import DeGregorio.SmoothMotion
public import DeGregorio.FlowArcs

/-! # A jointly smooth inverse for the characteristic lift -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics
open Galerkin

open scoped ContDiff

def frame (a b : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (grad a b)

theorem frame_apply (a b : ℝ) (p : Plane) :
    frame a b p = (p.1,a*p.1+b*p.2) := rfl

def linear (a b : ℝ) (hb : b ≠ 0) : Plane ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofContinuousLinearMap (frame a b) (frame (-a/b) (1/b))
    (by
      apply ContinuousLinearMap.ext
      intro p
      rw [ContinuousLinearMap.comp_apply,frame_apply,frame_apply,ContinuousLinearMap.id_apply]
      ext
      dsimp
      field_simp
      ring)
    (by
      apply ContinuousLinearMap.ext
      intro p
      rw [ContinuousLinearMap.comp_apply,frame_apply,frame_apply,ContinuousLinearMap.id_apply]
      ext
      dsimp
      field_simp
      ring)

variable {u Y : Field}

def chart (Y : Field) (p : Plane) := (p.1,Y p.1 p.2)
def back (Y : Field) : Field := fun t => Function.invFun (Y t)

namespace Motion
variable (h : Motion u Y) (hu : Smooth u)
include h hu

theorem increasing (t : ℝ) : StrictMono (Y t) := by
  intro a b he
  rw [← sub_pos,h.separated hu]
  exact mul_pos (exp_pos _) (sub_pos.mpr he)

theorem lift (pu : Periodic u) (t x : ℝ) : Y t (x+2*π) = Y t x+2*π := by
  have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := by
    constructor <;> linarith [le_abs_self t,neg_le_abs t]
  apply unique hu pu (by positivity : 0 < |t|+1)
    (f:=fun s => Y s (x+2*π)) (g:=fun s => Y s x + 2*π)
    (fun s _ => h.equation s _) _ (by simp [h.initial]) ht
  intro s _
  rw [pu s (Y s x)]
  exact (h.equation s x).add_const _

theorem onto (pu : Periodic u) (t y : ℝ) : ∃ x, Y t x = y := by
  let D := fun x => Y t x - x
  have hp : Function.Periodic D (2*π) := by
    intro x
    simp only [D,h.lift hu pu,add_sub_add_right_eq_sub]
  have hx := ((h.smooth hu).space t).continuous
  have hc : Continuous D := hx.sub continuous_id
  let M := supNorm D
  have hb (x : ℝ) : |Y t x - x| ≤ M := supNorm_bound hc hp x
  have hm := (abs_nonneg _).trans (hb 0)
  have hl : y-M ≤ y+M := by linarith only [hm]
  have hy : y ∈ Icc (Y t (y-M)) (Y t (y+M)) :=
    ⟨by linarith only [(abs_le.mp (hb (y-M))).2],by linarith only [(abs_le.mp (hb (y+M))).1]⟩
  exact intermediate_value_Icc hl hx.continuousOn hy |>.imp (fun _ e => e.2)

theorem left (t x : ℝ) : back Y t (Y t x) = x :=
  Function.leftInverse_invFun (h.increasing hu t).injective x

theorem right (pu : Periodic u) (t x : ℝ) : Y t (back Y t x) = x :=
  Function.rightInverse_invFun (h.onto hu pu t) x

theorem inverse (pu : Periodic u) : Smooth (back Y) := by
  have hc : ContDiff ℝ ∞ (chart Y) := contDiff_fst.prodMk (h.smooth hu)
  have hi (p : Plane) : chart (back Y) (chart Y p) = p :=
    Prod.ext rfl (h.left hu _ _)
  have hr (p : Plane) : chart Y (chart (back Y) p) = p :=
    Prod.ext rfl (h.right hu pu _ _)
  suffices ContDiff ℝ ∞ (chart (back Y)) from contDiff_snd.comp this
  rw [contDiff_iff_contDiffAt]
  intro y
  let p := chart (back Y) y
  have he : y = chart Y p := (hr y).symm
  rw [he]
  let e := linear (speed u Y p.1 p.2) (jac u Y p.1 p.2) (exp_pos _).ne'
  have hd : HasFDerivAt (chart Y) (e : Plane →L[ℝ] Plane) p :=
    hasFDerivAt_fst.prodMk (h.derivative hu p)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ht := hc.contDiffAt.to_localInverse hd hn
  apply ht.congr_of_eventuallyEq
  have hs := hc.contDiffAt.hasStrictFDerivAt hd hn
  filter_upwards [hs.eventually_right_inverse] with x hx
  exact (congrArg (chart (back Y)) hx.symm).trans (hi _)

end Motion
end DeGregorio.Characteristics
