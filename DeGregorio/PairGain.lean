module
public import DeGregorio.GainMass

/-! # Localized comparison of the separation marginals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


structure Update (f g : ℝ → ℝ) (c d M H : ℝ) : Prop where
  old : SmoothDatum f
  new : SmoothDatum g
  pos : 0 < d
  small : 32*d ≤ 2
  size : 0 ≤ M
  cost : 0 ≤ H
  linear : ∀ x, |f x| ≤ M*|x-c| ∧ |g x| ≤ M*|x-c|
  region : ∀ x, |x-c| ≤ π → f x ≠ g x → |x-c| ≤ 32*d
  gained : ∀ x, |x-c| ≤ π → gain f g x ≤ H*d
  short : ∀ r, 0 < r → r ≤ d/2 → ∀ x, pair g r x ≤ pair f r x

namespace Update
variable {f g : ℝ → ℝ} {c d M H r : ℝ}
variable (h : Update f g c d M H)
include h

theorem total : (∫ x in (0:ℝ)..2*π, gain f g x) ≤ 66*d*(H*d) := by
  refine gain_bound (gain_cont h.old.1.continuous h.new.1.continuous)
    (gain_periodic h.old.2 h.new.2) h.pos h.small ?_ h.gained
  intro x hx hh
  exact gain_same (Classical.byContradiction fun he => hh.not_ge (h.region x hx he))

theorem term {j : ℝ → ℝ} (hp : Function.Periodic j (2*π))
    (hl : ∀ x, |j x| ≤ M*|x-c|) (hr : d/2 ≤ r)
    {x y : ℝ} (hd : |y-x| = r) :
    gain f g x * |j y| ≤ gain f g x * (65*M*r) := by
  rcases (gain_nonneg f g x).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ he.le
  obtain ⟨hx,n,hn⟩ := wrap_info c x
  have hg := shift (gain_periodic h.old.2 h.new.2) c x
  have h₁ := h.region _ hx (fun hv => he.ne' (hg.symm.trans (gain_same hv)))
  have hh := abs_sub_le (y-n • (2*π)) (wrap c x) c
  rw [show y-n • (2*π)-wrap c x = y-x by linarith only [hn],hd] at hh
  have ht := hl (y-n • (2*π))
  rw [(hp.zsmul n).sub_eq] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (by linarith only [hr,hh,h₁] :
    |y-n • (2*π)-c| ≤ 65*r) h.size).trans_eq (by ring))

theorem long (hr : d/2 ≤ r) :
    mass g r ≤ mass f r + 8580*M*H*d^2*r := by
  have hi := gain_cont h.old.1.continuous h.new.1.continuous
  have hs := pair_cont h.old.1.continuous r
  have ht := pair_cont h.new.1.continuous r
  have hv := hi.comp (continuous_id.add (continuous_const (y:=r)))
  have he : (∫ x in (0:ℝ)..2*π, gain f g (x+r)) = ∫ x in (0:ℝ)..2*π, gain f g x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
      (gain_periodic h.old.2 h.new.2).intervalIntegral_add_eq _ 0,zero_add]
  have h₁ := hi.intervalIntegrable (μ:=volume) 0 (2*π)
  have h₂ : IntervalIntegrable (fun x => gain f g (x+r)) volume 0 (2*π) :=
    hv.intervalIntegrable _ _
  have h₃ := hs.intervalIntegrable (μ:=volume) 0 (2*π)
  have h₄ := ht.intervalIntegrable (μ:=volume) 0 (2*π)
  have hr' : 0 ≤ r := by linarith only [h.pos,hr]
  have hh := intervalIntegral.integral_mono_on two_pi_pos.le h₄
    ((h₃.add (h₁.mul_const (65*M*r))).add (h₂.mul_const (65*M*r))) (by
      intro x _
      exact (gain_mul f g x (x+r)).trans (add_le_add
        (add_le_add le_rfl (h.term h.new.2 (fun a => (h.linear a).2) hr
          (by rw [add_sub_cancel_left,abs_of_nonneg hr'])))
        (h.term h.old.2 (fun a => (h.linear a).1) hr
          (by rw [abs_sub_comm,add_sub_cancel_left,abs_of_nonneg hr']))))
  rw [intervalIntegral.integral_add (h₃.add (h₁.mul_const _)) (h₂.mul_const _),
    intervalIntegral.integral_add h₃ (h₁.mul_const _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,he] at hh
  unfold mass
  have hm := h.size
  linarith only [hh,mul_le_mul_of_nonneg_right h.total (show 0 ≤ 65*M*r by positivity)]

theorem close (hr : 0 < r) (hd : r ≤ d/2) : mass g r ≤ mass f r :=
  intervalIntegral.integral_mono_on two_pi_pos.le
    ((pair_cont h.new.1.continuous r).intervalIntegrable _ _)
    ((pair_cont h.old.1.continuous r).intervalIntegrable _ _) (fun x _ => h.short r hr hd x)

end Update
end DeGregorio.Material
