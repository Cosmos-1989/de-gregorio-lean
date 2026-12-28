module
public import DeGregorio.InsertLinear
public import DeGregorio.InsertTips

/-! # The one-time and dyadic costs of inserting a linear test -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {w u X : Field} {v f : ℝ → ℝ} {T z l M H B : ℝ}

namespace Needle
variable (n : Needle w u X T z l v)
include n

theorem short_order (hcap : 32*l < 4)
    (hm : ∀ y, |X T y-X T z| ≤ π → f (X T y) ≠ v (X T y) → |y-z| ≤ 16*l)
    (hp : Function.Periodic f (2*π))
    (r : ℝ) (hr : 0 < r) (hd : r ≤ dx X T z*l/2) (x : ℝ) :
    pair v r x ≤ pair f r x := by
  have hv := n.carry.final.2
  rcases le_or_gt (v x) 0 with h₁|h₁
  · rw [pair,max_eq_right h₁,zero_mul]
    exact pair_nonneg ..
  rcases le_or_gt 0 (v (x+r)) with h₂|h₂
  · rw [pair,max_eq_right (neg_nonpos.mpr h₂),mul_zero]
    exact pair_nonneg ..
  have hs (a : ℝ) (ha : |a-X T z| ≤ π ∧ f a ≠ v a ∨
        |a+r-X T z| ≤ π ∧ f (a+r) ≠ v (a+r))
      (h₃ : 0 < v a) (h₄ : v (a+r) < 0) : False := by
    obtain ⟨b,hb⟩ := n.flow.onto a
    obtain ⟨c,hc⟩ := n.flow.onto (a+r)
    refine n.close_pair (x:=b) (y:=c) hcap (n.flow.increasing.le_iff_le.mp ?_) ?_ ?_ ?_ ?_
    · rw [hb,hc]
      linarith
    · rw [hb,hc]
      linarith
    · rcases ha with ht|ht
      · exact .inl (hm b (by rw [hb]; exact ht.1) (by rw [hb]; exact ht.2))
      exact .inr (hm c (by rw [hc]; exact ht.1) (by rw [hc]; exact ht.2))
    · rwa [hb]
    rwa [hc]
  by_cases he : f x = v x
  · by_cases he' : f (x+r) = v (x+r)
    · rw [pair,pair,he,he']
    let a := wrap (X T z) (x+r)
    have h₅ : f a ≠ v a := by
      unfold a
      rwa [shift hp,shift hv]
    have h₆ : Function.Periodic (fun y => v (y-r)) (2*π) := by
      intro y
      dsimp only
      rw [add_sub_right_comm,hv]
    have h₇ : v (a-r) = v (x+r-r) := shift h₆ (X T z) (x+r)
    rw [add_sub_cancel_right] at h₇
    exact (hs (a-r) (.inr (by rw [sub_add_cancel]; exact ⟨(wrap_info ..).1,h₅⟩))
      (by rwa [h₇]) (by rw [sub_add_cancel]; unfold a; rwa [shift hv])).elim
  have h₅ : Function.Periodic (fun y => v (y+r)) (2*π) := by
    intro y
    dsimp only
    rw [add_right_comm,hv]
  exact (hs (wrap (X T z) x) (.inl ⟨(wrap_info ..).1,by rwa [shift hp,shift hv]⟩)
    (by rwa [shift hv]) ((shift h₅ (X T z) x).trans_lt h₂)).elim

theorem comparison (p : Profile (w 0) B) (hcap : 32*l < 4)
    (hm : 4 ≤ M) (hc : ∀ x, |w T x| ≤ M*|x-X T z|) (hf : SmoothDatum f)
    (hb : ∀ x, |f x| ≤ M*|x-X T z|)
    (hh : 4096*B*l ≤ H)
    (hg : ∀ y, |y-z| ≤ 2*l → gain f v (X T y) ≤ H*(dx X T z*l))
    (he : ∀ y, |X T y-X T z| ≤ π → f (X T y) ≠ w T (X T y) → |y-z| ≤ 16*l) :
    Update f v (X T z) (dx X T z*l) M H := by
  have hl := n.gap.pos
  have hB := p.pos
  have ha (y : ℝ) (hy : |X T y-X T z| ≤ π) (ht : f (X T y) ≠ v (X T y)) :
      |y-z| ≤ 16*l := by
    by_cases h : f (X T y) = w T (X T y)
    · have hs := (n.region hy (h ▸ Ne.symm ht)).1
      linarith only [hs,hl]
    exact he y hy h
  refine ⟨hf,n.carry.final,n.pos,by linarith only [n.narrow],by linarith,
    (by positivity : 0 ≤ 4096*B*l).trans hh,fun a => ⟨hb a,n.linear hm hc a⟩,?_,?_,
    n.short_order hcap ha hf.2⟩
  · intro x hx hs
    obtain ⟨y,rfl⟩ := n.flow.onto x
    have hy := ha y hx hs
    have h₀ := (n.band.image n.flow (by linarith only [hy,hl] : |y-z| ≤ 32*l)).2
    linarith only [h₀,mul_le_mul_of_nonneg_left hy (n.flow.jac_pos z).le]
  intro x hx
  by_cases hs : f x = v x
  · rw [gain_same hs]
    exact mul_nonneg ((by positivity : 0 ≤ 4096*B*l).trans hh) n.pos.le
  obtain ⟨y,rfl⟩ := n.flow.onto x
  exact n.increase p hh (ha y hx hs) (hg y)

theorem from_true (p : Profile (w 0) B) (hcap : 32*l < 4)
    (hm : 4 ≤ M) (hc : ∀ x, |w T x| ≤ M*|x-X T z|) :
    Update (w T) v (X T z) (dx X T z*l) M (4+4096*B*l) := by
  have hB := p.pos
  have hl := n.gap.pos
  refine n.comparison p hcap hm hc n.flow.profile_final hc (by linarith)
    (fun y hy => (gain_le ..).trans ((n.amplitude hy).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) n.pos.le)))
    (fun _ _ h => (h rfl).elim)

theorem halve (p : Profile (w 0) B) (m : Needle w u X T z (2*l) f)
    (hm : 4 ≤ M) (hc : ∀ x, |w T x| ≤ M*|x-X T z|) :
    Update f v (X T z) (dx X T z*l) M (4096*B*l) := by
  have hB := p.pos
  have hl := n.gap.pos
  refine n.comparison p (by linarith only [m.gap.small]) hm hc m.carry.final
    (m.linear hm hc) le_rfl (fun y hy => ?_) (fun y hy hh => ?_)
  · rw [n.core_decrease m hy]
    exact mul_nonneg (by positivity) n.pos.le
  linarith only [(m.region hy hh).1]

theorem coefficient : logCoeff v = (∑' y, Flux.slope (w 0) y ^ 2)/6 :=
  n.gap.coefficient n.flow n.carry

theorem jump (p : Profile (w 0) B) (m : Needle w u X T z (2*l) f)
    (hm : 4 ≤ M) (hc : ∀ x, |w T x| ≤ M*|x-X T z|) :
    Flux.energy v ≤ Flux.energy f + 17160*M*(4096*B*l) :=
  (n.halve p m hm hc).energy_jump (n.coefficient.trans m.coefficient.symm)

end Needle
end DeGregorio.Material
