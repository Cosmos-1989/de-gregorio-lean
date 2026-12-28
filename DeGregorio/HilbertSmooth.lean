module
public import DeGregorio.HilbertPartial

/-! # Joint smoothness of the periodic Hilbert transform -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Operators
open Line Fourier

open scoped ContDiff

open Characteristics Galerkin

def translate (f : ℝ → ℝ) : Field := fun s x => f (x+s)

theorem translate_smooth {f : ℝ → ℝ} (hf : SmoothDatum f) : Smooth (translate f) :=
  hf.1.comp (contDiff_snd.add contDiff_fst)

theorem translate_period {f : ℝ → ℝ} (hf : SmoothDatum f) : Periodic (translate f) := by
  intro t x
  change f (x+2*π+t) = f (x+t)
  rw [add_right_comm x,hf.2]

theorem translate_time {f : ℝ → ℝ} (hf : SmoothDatum f) :
    dt (translate f) = translate (deriv f) := by
  funext t x
  have hd := (contDiff_infty_iff_deriv.mp hf.1).1 (x+t)
  simpa [dt,translate,Function.comp_def] using! (hd.hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)).deriv

theorem translate_strain {f : ℝ → ℝ} (hf : SmoothDatum f) (t : ℝ) :
    strain (translate f) t = translate (periodicH f) t := by
  obtain ⟨cf,pf,h⟩ := realizes hf
  obtain ⟨ct,pt,ht⟩ := slice (translate_smooth hf) (translate_period hf) t
  refine continuous_ext ct (cf.comp (continuous_id.add continuous_const)) pt
    (fun x => ?_) (fun n => ?_)
  · change periodicH f (x+2*π+t) = periodicH f (x+t)
    rw [add_right_comm x,pf]
  rw [ht n]
  change hilbertSymbol n * coeff (fun x => f (x+t)) n = coeff (fun x => periodicH f (x+t)) n
  rw [coeff_translate hf.2,coeff_translate pf,h n]
  ring

/-- Apply the time identity to a family of spatial translates. -/
theorem spatial {f : ℝ → ℝ} (hf : SmoothDatum f) (x : ℝ) :
    HasDerivAt (periodicH f) (periodicH (deriv f) x) x := by
  have hd := partial_time (translate_smooth hf) (translate_period hf) x 0
  rw [translate_time hf,translate_strain hf.derivative] at hd
  simpa only [translate_strain hf,translate,zero_add] using hd

/-- Continuous partial derivatives suffice for the joint derivative. -/
theorem from_partials {Y A B : Field} (ct : Continuous (Function.uncurry A))
    (cx : Continuous (Function.uncurry B))
    (ht : ∀ t x, HasDerivAt (fun s => Y s x) (A t x) t)
    (hx : ∀ t x, HasDerivAt (Y t) (B t x) x) (z : Plane) :
    HasFDerivAt (Function.uncurry Y) (grad (A z.1 z.2) (B z.1 z.2)) z := by
  let rt := fun a : Plane × ℝ => (z.1+a.2*(a.1.1-z.1),a.1.2)
  let rx := fun a : Plane × ℝ => (z.1,z.2+a.2*(a.1.2-z.2))
  have ha := average_continuous (ct.comp (show Continuous rt by unfold rt; fun_prop)) 0 1
  have hb := average_continuous (cx.comp (show Continuous rx by unfold rx; fun_prop)) 0 1
  have hd := joint_derivative (Y:=Function.uncurry Y) z ha hb (fun m => by
    have et := increment (f:=fun s => Y s m.2) (g:=fun s => A s m.2) (fun s => ht s m.2)
      (ct.comp (continuous_id.prodMk (continuous_const (y:=m.2)))) z.1 m.1
    have ex := increment (f:=Y z.1) (g:=B z.1) (hx z.1)
      (cx.comp ((continuous_const (y:=z.1)).prodMk continuous_id)) z.2 m.2
    exact (sub_add_sub_cancel (Y m.1 m.2) (Y z.1 m.2) (Y z.1 z.2)).symm.trans
      (congrArg₂ (· + ·) et ex))
  simpa [rt,rx,Function.comp_def,Function.uncurry] using! hd

variable {w : Field} (h : Smooth w) (p : Periodic w)
include h p

theorem differential (z : Plane) :
    HasFDerivAt (Function.uncurry (strain w))
      (grad (strain (dt w) z.1 z.2) (strain (dx w) z.1 z.2)) z :=
  from_partials (Y:=strain w) (A:=strain (dt w)) (B:=strain (dx w))
    (continuous_strain h.time_smooth p.time) (continuous_strain h.space_smooth p.space)
    (partial_time h p) (fun t x => spatial (f:=w t) ⟨h.space t,p t⟩ x) z

theorem smooth_strain : Smooth (strain w) := by
  unfold Smooth
  rw [contDiff_infty]
  intro k
  induction k generalizing w with
  | zero => simpa using continuous_strain h p
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (differential h p z).differentiableAt,by simp,?_⟩
    have e : fderiv ℝ (Function.uncurry (strain w)) =
        fun z : Plane => grad (strain (dt w) z.1 z.2) (strain (dx w) z.1 z.2) :=
      funext fun z => (differential h p z).fderiv
    rw [e]
    exact ((ih h.time_smooth p.time).smul (contDiff_const (c:=ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      ((ih h.space_smooth p.space).smul (contDiff_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ)))

end DeGregorio.Operators
