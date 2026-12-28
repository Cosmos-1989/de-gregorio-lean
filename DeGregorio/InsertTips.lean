module
public import DeGregorio.InsertFlux

/-! # Uniform retention at every radius of the decreasing schedule -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {w u X : Field} {T R b B A l z : ℝ} {f v : ℝ → ℝ}

namespace Gap

theorem nested (g : Gap f z A) (hl : 0 < l) (ha : l ≤ A) (hb : b ≤ A)
    {x y : ℝ} (hx : 0 < Flux.slope f x) (hy : |y-x| ≤ 2*b) :
    insertAt f z l y = f y := by
  rw [insertAt,raw_edge hl ((show 8*l ≤ 8*A by linarith).trans
    (g.far_from_tips hb hx hy)),shift g.data.2]

theorem generate (h : RegularFlow w u X T) (ht : T ≤ 1) (k : Fine R b)
    (g : Gap f z A) (hl : 0 < l) (ha : l ≤ A) (hb : b ≤ A)
    (p : Carried X T (insertAt f z l) v) (hf : Profile f B) (hc : 32*B*b ≤ 1)
    (hm : ∀ x, 0 < Flux.slope f x → Modulus u X T x R) :
    Tips v (fun x => rep (X T x)) (Flux.slope f) (radii u X T b f) b := by
  refine ⟨p.final.1.continuous,p.final.2,fun a => (slope_bounds f a).1,
    (rep_injective h).mono ?_,fun _ _ => rep_mem _,fun a ha' =>
      reach_le k.pos ha' (contraction_le h.time),?_⟩
  · intro a ha'
    exact (slope_positive ((slope_bounds f a).1.lt_of_ne (Ne.symm ha'))).1
  intro x hx
  obtain ⟨_,he,hd⟩ := slope_positive hx
  refine tip_rep (fine_tip (f:=f) h ht (hm x hx) k hx hf.pos.le hc ?_ ?_) p.final.2
  · intro y _
    have hh := hf.taylor x y
    rwa [hd,he,sub_zero,neg_mul,sub_neg_eq_add] at hh
  intro y hy
  rw [p.law,g.nested hl ha hb hx hy]

theorem coefficient (g : Gap f z l) (h : RegularFlow w u X T)
    (p : Carried X T (insertAt f z l) v) : logCoeff v = (∑' x, Flux.slope f x ^ 2)/6 := by
  rw [p.coefficient_eq h,show Flux.slope (insertAt f z l) = Flux.slope f from funext g.slope_eq]

theorem sum (g : Gap f z l) (h : RegularFlow w u X T)
    (p : Carried X T (insertAt f z l) v) (q : ℝ → ℝ) (hq : Function.Periodic q (2*π)) :
    mainTerm v q = mainTerm f (fun x => q (X T x)) := by
  rw [p.sum h q hq]
  unfold mainTerm Flux.coefficient
  rw [show Flux.slope (insertAt f z l) = Flux.slope f from funext g.slope_eq]

theorem retain (h : RegularFlow w u X T) (ht : T ≤ 1) (k : Fine R b)
    (g : Gap f z A) (hl : 0 < l) (ha : l ≤ A) (hb : b ≤ A)
    (p : Carried X T (insertAt f z l) v) (hf : Profile f B) (hc : 32*B*b ≤ 1)
    (hm : ∀ x, 0 < Flux.slope f x → Modulus u X T x R) :
    ordered v b + (∫ t in (0:ℝ)..T, mainTerm f (down u X t)) ≤ energy v + allowance f b := by
  have t := generate h ht k g hl ha hb p hf hc hm
  obtain ⟨_,pv⟩ := profile_of_smooth p.final
  obtain ⟨hi,he⟩ := total_contribution h hf b
  have hl' := t.energy_lower pv k.pos (by linarith only [pi_gt_three,k.cap])
    hf.squared ((g.shrink hl ha).coefficient h p) hi (contribution_bound k.pos)
  rw [he] at hl'
  linarith only [hl']

end Gap
end DeGregorio.Material
