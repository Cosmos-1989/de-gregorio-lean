module
public import DeGregorio.InsertModulus
public import DeGregorio.InsertUpdate
public import DeGregorio.ErrorRate

/-! # Uniform accuracy of one inserted core -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {w u X : Field} {T z l K R B : ℝ} {v : ℝ → ℝ}

namespace Shaped
variable (n : Shaped w u X T z l v K) (e : Spread w u X T z R)
include n e

theorem local_diff (x y : ℝ) (hx : correction w T v x ≠ 0)
    (hd : |x-y| ≤ dx X T z*l) :
    |correction w T v x-correction w T v y| ≤ 16*K*R*√|x-y| := by
  obtain ⟨a,ha,j,hj⟩ := n.pick hx
  obtain ⟨b,hb⟩ := n.flow.onto (y-j • (2*π))
  have hu : y = X T b+j • (2*π) := by rw [hb,sub_add_cancel]
  rw [hj,hu,add_sub_add_right_eq_sub] at hd
  rw [hj,hu,add_sub_add_right_eq_sub,n.per.zsmul,n.per.zsmul]
  exact n.inside_modulus e (by linarith only [ha,n.gap.pos])
    (n.nearby ha hd) (hd.trans (by linarith only [n.narrow]))

theorem holder : Half (correction w T v) (200000*K*R) := by
  have hk := zero_lt_one.trans_le n.constant
  have hr : 1 ≤ R := by linarith only [e.level]
  have hr' := e.R_pos
  have hh : K ≤ K*R := le_mul_of_one_le_right hk.le hr
  have hs : 2*K*(dx X T z*l) ≤ K := by
    linarith only [mul_le_mul_of_nonneg_left n.narrow hk.le,hk]
  refine ⟨n.flow.profile_final.1.continuous.sub n.carry.final.1.continuous,by positivity,
    fun x => ((n.bound x).trans hs).trans (by linarith only [hh,hk]),?_⟩
  intro x y hd
  rcases le_total |x-y| (dx X T z*l) with he|he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 16*K*R ≤ 200000*K*R by linarith only [mul_pos hk hr']) (sqrt_nonneg _))
    by_cases hx : correction w T v x = 0
    · by_cases hy : correction w T v y = 0
      · rw [hx,hy,sub_self,abs_zero]
        positivity
      rw [abs_sub_comm,abs_sub_comm x]
      exact n.local_diff e y x hy (by rwa [abs_sub_comm])
    exact n.local_diff e _ _ hx he
  refine (abs_sub ..).trans ((add_le_add (n.bound x) (n.bound y)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (he.trans (Real.le_sqrt_self_iff.mpr hd)) hk.le,
    mul_le_mul_of_nonneg_right hh (sqrt_nonneg |x-y|),mul_nonneg hk.le (sqrt_nonneg |x-y|)]

theorem short (p : Profile (w 0) B) (hb : 4096*B*l ≤ 1) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    mass v r ≤ 200000*K*R^2*r^3 := by
  have h := e.funds T (right_mem_Icc.mpr n.flow.time)
  have hm := h.pairs hr
  have hs := n.toNeedle.from_true p n.small (by linarith only [e.level] : 4 ≤ R)
    (h.linear ((n.flow.zero_iff z).mpr n.gap.zero))
  have hp := hr.1
  have hu := pow_pos hp 3
  have ht := e.R_pos
  have hk := mul_le_mul_of_nonneg_right n.constant
    (show 0 ≤ R^2*r^3 by positivity)
  rcases le_total r (dx X T z*l/2) with he|he
  · linarith only [hs.close hp he,hm,hk,mul_pos (pow_pos ht 2) hu]
  have hj := hs.long he
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (le_refl 4) hb) ht.le
  have h₂ : (dx X T z*l)^2 ≤ (2*r)^2 :=
    pow_le_pow_left₀ n.toNeedle.pos.le (by linarith only [he]) 2
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)) hp.le
  have h₄ := mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith only [e.level] : 1 ≤ R)
    (by decide : 2 ≠ 0)) hu.le
  linarith only [hj,h₃,hm,hk,h₄,mul_pos (pow_pos ht 2) hu]

theorem accurate (p : Profile (w 0) B) (hb : 4096*B*l ≤ 1)
    (hd : dx X T z*l ≤ 1/L R^2) : Accuracy (w T) v (200000*K) R := by
  have hk := zero_lt_one.trans_le n.constant
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg (by linarith only [e.level]))
  have hh := zero_lt_one.trans_le hl
  have hm : dx X T z*l*L R ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 2 ≠ 0))
      n.toNeedle.pos.le).trans ((le_div_iff₀ (by positivity)).mp hd)
  refine ⟨by linarith only [n.constant],e.level,fun _ => n.short e p hb,?_,n.holder e⟩
  intro x
  change |correction w T v x| * L R ≤ _
  linarith only [mul_le_mul_of_nonneg_right (n.bound x) hh.le,
    mul_le_mul_of_nonneg_left hm hk.le,hk]

end Shaped
end DeGregorio.Material
