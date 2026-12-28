module
public import DeGregorio.PrincipalBudget
public import DeGregorio.RayVelocity

/-! # Rotating the two masks into observation coordinates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Line


variable {f g : ℝ → ℝ} {P L ε : ℝ}

theorem unit_sign (he : direction ε) : |ε| = 1 := by rcases he with rfl|rfl <;> norm_num

theorem oriented_abs (he : direction ε) (f : ℝ → ℝ) (z r : ℝ) :
    |oriented ε f z r| = |f (z+ε*r)| := by rw [oriented,abs_mul,unit_sign he,one_mul]

theorem turn_gap (he : direction ε) (z x y : ℝ) :
    |(z+ε*x)-(z+ε*y)| = |x-y| := by
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,unit_sign he,one_mul]

theorem turned_test (he : direction ε) (h : Flux.Test f P) (z : ℝ) :
    Flux.Test (oriented ε f z) P := by
  have hc := h.cont
  refine ⟨by unfold oriented; fun_prop,fun r =>
    congrArg (ε * ·) (turn_periodic he h.periodic z r),h.nonneg,
    fun r => (oriented_abs he _ _ _).trans_le (h.bound _),?_⟩
  intro x y
  rw [oriented,oriented,← mul_sub,abs_mul,unit_sign he,one_mul]
  exact (h.lip _ _).trans_eq (congrArg (P * ·) (turn_gap he z x y))

theorem turned_half (he : direction ε) (h : Flux.Half f L) (z : ℝ) :
    Flux.Half (oriented ε f z) L := by
  have hc := h.cont
  refine ⟨by unfold oriented; fun_prop,h.nonneg,fun r =>
    (oriented_abs he _ _ _).trans_le (h.bound _),?_⟩
  intro x y hx
  rw [oriented,oriented,← mul_sub,abs_mul,unit_sign he,one_mul]
  simpa only [turn_gap he z x y] using h.modulus _ _ ((turn_gap he z x y).trans_le hx)

theorem scale_H (f : ℝ → ℝ) (x : ℝ) :
    π * periodicH f x = transform f x := mul_inv_cancel_left₀ pi_ne_zero _

theorem difference (hf : Flux.Test f P) (hg : Flux.Test g L)
    {D : ℝ} (hd : Flux.Test (fun r => f r - g r) D) (x : ℝ) :
    transform (fun r => f r - g r) x = transform f x - transform g x := by
  have hh := hf.periodicH_hilbert.sub hg.periodicH_hilbert hf.cont
    hf.periodicH_cont hg.cont hg.periodicH_cont
  have hi := hd.identify (hf.periodicH_cont.sub hg.periodicH_cont)
    (hf.periodicH_periodic.sub hg.periodicH_periodic) hh
  rw [← scale_H,← scale_H f,← scale_H g,← mul_sub]
  exact congrArg (π * ·) (congrFun hi.symm x)

end DeGregorio.Local
