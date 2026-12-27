module
public import DeGregorio.JetLimits

/-! # Passing the full Fréchet derivative to the limit -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

namespace AllJets
variable {B : ℝ} {f : SeqField} (h : AllJets (domain B) f)
include h

theorem grad_limit :
    TendstoLocallyUniformlyOn (fun n (p : Plane) => grad (Galerkin.D f n p.1 p.2) (Galerkin.X f n p.1 p.2))
      (fun p => grad (limit (Galerkin.D f) p.1 p.2) (limit (Galerkin.X f) p.1 p.2)) along (region B) := by
  have c (L : Plane →L[ℝ] ℝ) : UniformContinuous (fun a : ℝ => a • L) :=
    (ContinuousLinearMap.toSpanSingleton ℝ L).uniformContinuous
  exact ((c (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp_tendstoLocallyUniformlyOn h.D.uniform).add
    ((c (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp_tendstoLocallyUniformlyOn h.X.uniform)

theorem derivative {p : Plane} (hp : p ∈ region B) :
    HasFDerivAt (Function.uncurry (limit f)) (grad (limit (Galerkin.D f) p.1 p.2)
      (limit (Galerkin.X f) p.1 p.2)) p := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f:=fun n => Function.uncurry (f n))
    (open_region B) h.grad_limit ?_ (fun x hx => h.value hx.1 x.2) hp
  intro n x _
  rw [show grad (Galerkin.D f n x.1 x.2) (Galerkin.X f n x.1 x.2) =
    fderiv ℝ (Function.uncurry (f n)) x from (grad_rep (h.reg n).1 x).symm]
  exact ((h.reg n).1.toDiff x).hasFDerivAt

theorem smooth : ContDiffOn ℝ ∞ (Function.uncurry (limit f)) (region B) := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing f with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using h.cont
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (open_region B)]
    refine ⟨fun _ hx => (h.derivative hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply ContDiffOn.congr
      (((ih h.D).smul (contDiffOn_const (c:=ContinuousLinearMap.fst ℝ ℝ ℝ))).add
        ((ih h.X).smul (contDiffOn_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ))))
    exact fun p hp => (h.derivative hp).fderiv

theorem dx_limit {t : ℝ} (ht : t ∈ domain B) : dx (limit f) t = limit (Galerkin.X f) t := by
  funext x
  have d := (h.derivative (p:=(t,x)) ⟨ht,mem_univ _⟩).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  have e := d.deriv
  rw [grad_apply, mul_zero,mul_one,zero_add] at e
  exact e

theorem dt_limit {t : ℝ} (ht : t ∈ domain B) : dt (limit f) t = limit (Galerkin.D f) t := by
  funext x
  have d := (h.derivative (p:=(t,x)) ⟨ht,mem_univ _⟩).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have e := d.deriv
  rw [grad_apply,mul_one,mul_zero,add_zero] at e
  exact e

theorem smooth_slice {t : ℝ} (ht : t ∈ domain B) : SmoothDatum (limit f t) :=
  ⟨h.smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x => ⟨ht,mem_univ x⟩), h.reg.periodic t⟩

end AllJets
end DeGregorio.Galerkin
