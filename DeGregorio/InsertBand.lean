module
public import DeGregorio.InsertLabel
public import DeGregorio.SimpleCore

/-! # Transport and confinement of the inserted segment -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {w u X : Field} {T z l B : ℝ} {v : ℝ → ℝ}

theorem flow_shift {g : ℝ → ℝ} (h : RegularFlow w u X T)
    (hp : Function.Periodic g (2*π)) : Function.Periodic (fun y => g (X T y)) (2*π) :=
  fun y => by dsimp only; rw [h.lift,hp]

theorem shifted_rep (h : RegularFlow w u X T) (z y : ℝ) :
    wrap (X T z) (X T (wrap z y)) = wrap (X T z) (X T y) := by
  obtain ⟨_,n,hn⟩ := wrap_info z y
  have hp := flow_shift h (g:=wrap (X T z)) (toIcoMod_periodic two_pi_pos _)
  exact ((hp.zsmul n) _).symm.trans (congrArg (fun a => wrap (X T z) (X T a)) hn.symm)

structure Needle (w u X : Field) (T z l : ℝ) (v : ℝ → ℝ) : Prop where
  flow : RegularFlow w u X T
  gap : Gap (w 0) z l
  narrow : dx X T z * l ≤ 1/16
  band : Band X T z (32*l)
  carry : Carried X T (insertAt (w 0) z l) v

namespace Needle
variable (n : Needle w u X T z l v)
include n

theorem pos : 0 < dx X T z*l := mul_pos (n.flow.jac_pos _) n.gap.pos

theorem region {y : ℝ} (hy : |X T y-X T z| ≤ π) (he : v (X T y) ≠ w T (X T y)) :
    |y-z| < 8*l ∧ |X T y-X T z| ≤ 16*(dx X T z*l) := by
  have hh : |wrap z y-z| < 8*l := by
    by_contra! h
    apply he
    rw [n.carry.law,n.flow.advect,insertAt,raw_edge n.gap.pos h]
    obtain ⟨_,m,hm⟩ := wrap_info z y
    rw [show w 0 (wrap z y) = w 0 y from
      ((n.gap.data.2.zsmul m) _).symm.trans (congrArg (w 0) hm.symm)]
  have hi := (n.band.image n.flow (show |wrap z y-z| ≤ 32*l by
    linarith only [hh,n.gap.pos])).2
  have hu : |X T (wrap z y)-X T z| ≤ 16*(dx X T z*l) := by
    linarith only [hi,mul_le_mul_of_nonneg_left hh.le (n.flow.jac_pos z).le]
  have h₁ : |X T (wrap z y)-X T z| < π := by linarith only [hu,n.narrow,pi_gt_three]
  have hg := shifted_rep n.flow z y
  rw [wrap_eq h₁] at hg
  have hi' : wrap (X T z) (X T y) = X T y := by
    rcases hy.eq_or_lt with e|e
    · obtain ⟨_,m,hm⟩ := wrap_info (X T z) (X T y)
      by_cases hm' : m = 0
      · rw [hm',zero_smul,add_zero] at hm
        exact hm.symm
      have ha : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm'
      have hw := abs_sub_le (X T y) (X T z) (wrap (X T z) (X T y))
      rw [abs_sub_comm (X T z),show X T y-wrap (X T z) (X T y) = m • (2*π) by
        linarith only [hm],zsmul_eq_mul,abs_mul,abs_of_pos two_pi_pos,← hg] at hw
      linarith only [e,hw,h₁,mul_le_mul_of_nonneg_right ha two_pi_pos.le]
    exact wrap_eq e
  have he' := n.flow.increasing.injective (hg.trans hi')
  rw [he'] at hh hu
  exact ⟨hh,hu⟩

theorem support {x : ℝ} (hx : |x-X T z| ≤ π) (he : v x ≠ w T x) :
    |x-X T z| ≤ 16*(dx X T z*l) := by
  obtain ⟨y,rfl⟩ := n.flow.onto x
  exact (n.region hx he).2

theorem weak (p : Profile (w 0) B) :
    Linear (w 0) z (32*l) (32*B*l) := by
  intro x hx
  have h := p.taylor z x
  rw [n.gap.zero,n.gap.horizontal,zero_mul,sub_zero,sub_zero,sq,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_left hx p.pos.le]) (abs_nonneg _))

theorem local_weak (p : Profile (w 0) B) {y : ℝ} (hy : |y-z| ≤ 32*l) :
    |w T (X T y)| ≤ (128*B*l)*|X T y-X T z| := by
  rw [n.flow.advect,abs_mul,abs_of_pos (n.flow.jac_pos _)]
  have hj := (n.band.bound T (right_mem_Icc.mpr n.flow.time) y hy).2
  have ht := (n.weak p) y hy
  have hb := p.pos
  have hl := n.gap.pos
  linarith only [mul_le_mul ht hj (n.flow.jac_pos _).le (by positivity),
    mul_le_mul_of_nonneg_left (n.band.image n.flow hy).1
      (show 0 ≤ 128*B*l by positivity)]

theorem tube (p : Profile (w 0) B) {a K R : ℝ} (hr : 1 ≤ R) (hk : 1 ≤ K)
    (hc : 128*B*l*R ≤ K) (ha : 0 < a) (hd : 8*a ≤ dx X T z*l) :
    Tube.AtZero (w T) v (X T z) K R a (1/4) 1 ∧ Tube.Inner (w T) (X T z) K (3*a) := by
  have hl := n.gap.pos
  have h₁ : Steep (insertAt (w 0) z l) z l 1 1 := by
    intro y hy
    rw [n.gap.center hy]
    exact le_of_eq (by ring)
  have h₂ := (n.band.shrink le_rfl hl.le (by linarith : l ≤ 32*l)).steep
    n.flow (fun y _ => n.carry.law y) one_pos h₁
  have h₃ := (n.carry.zero n.flow z).mpr (by rw [n.gap.center (by simpa using hl.le),sub_self])
  have hf := n.flow.profile_final
  have hv := n.carry.final
  have hr' := zero_lt_one.trans_le hr
  refine ⟨⟨hf.1.continuous,hv.1.continuous,hv.2,finite_energy hv,
    h₂.core hv.1.continuous h₃ (by norm_num) (.inl rfl) ha (by linarith only [hd]),
    by linarith only [hd,n.narrow,pi_gt_three],zero_le_one.trans hk,hr',?_⟩,hf,hk,?_⟩
  · intro x hx
    by_cases he : v x = w T x
    · exact .inr (by rw [he]; exact ⟨le_rfl,le_rfl⟩)
    obtain ⟨y,rfl⟩ := n.flow.onto x
    have hh := (n.region (by linarith only [hx,pi_gt_three]) he).1
    left
    refine (min_le_left _ _).trans ((n.local_weak p (by linarith only [hh,hl])).trans ?_)
    rw [le_div_iff₀ hr']
    linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg (X T y-X T z))]
  intro x hx
  obtain ⟨y,rfl⟩ := n.flow.onto x
  have hy := n.band.preimage n.flow (by linarith only [hd,hx,ha] :
    |X T y-X T z| ≤ dx X T z / 2 * (32*l))
  have hB := p.pos
  rw [mul_comm _ K]
  exact (n.local_weak p hy).trans (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right (by positivity) hr).trans hc) (abs_nonneg _))

end Needle
end DeGregorio.Material
