module
public import DeGregorio.BandHolder

/-! # The transported correction inside and outside its material support -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


def correction (w : Field) (T : ℝ) (v : ℝ → ℝ) (x : ℝ) := w T x-v x

variable {w u X : Field} {T z l K R x y : ℝ} {v : ℝ → ℝ}

structure Shaped (w u X : Field) (T z l : ℝ) (v : ℝ → ℝ) (K : ℝ) : Prop
    extends Needle w u X T z l v where
  small : 32*l < 4
  shape : Shape (w 0) z K
  constant : 1 ≤ K

namespace Shaped
variable (n : Shaped w u X T z l v K)
include n

theorem per : Function.Periodic (correction w T v) (2*π) :=
  n.flow.profile_final.2.sub n.carry.final.2

theorem formula (a : ℝ) : correction w T v (X T a) =
    (w 0 a - insertAt (w 0) z l a) * dx X T a := by
  rw [correction,n.flow.advect,n.carry.law,sub_mul]

theorem local_bound (hx : |x-z| ≤ 32*l) :
    |correction w T v (X T x)| ≤ 2*K*(dx X T z*l) := by
  have hk := zero_lt_one.trans_le n.constant
  have hl := n.gap.pos
  rw [n.formula,abs_mul,abs_of_pos (n.flow.jac_pos _)]
  exact (mul_le_mul ((n.shape _ n.gap n.small).1 x hx)
    (n.band.bound T (right_mem_Icc.mpr n.flow.time) x hx).2
    (n.flow.jac_pos _).le (by positivity)).trans_eq (by ring)

theorem pick {a : ℝ} (ha : correction w T v a ≠ 0) :
    ∃ b, |b-z| ≤ 8*l ∧ ∃ j : ℤ, a = X T b + j • (2*π) := by
  obtain ⟨hh,hj⟩ := wrap_info (X T z) a
  have hm : v (wrap (X T z) a) ≠ w T (wrap (X T z) a) := by
    intro h
    apply ha
    rw [← shift n.per (X T z) a,correction,h,sub_self]
  obtain ⟨b,hb⟩ := n.flow.onto (wrap (X T z) a)
  refine ⟨b,(n.region (y:=b) (by rwa [hb]) (by rwa [hb])).1.le,?_⟩
  rwa [hb]

theorem bound (a : ℝ) : |correction w T v a| ≤ 2*K*(dx X T z*l) := by
  by_cases ha : correction w T v a = 0
  · rw [ha,abs_zero]
    exact mul_nonneg (by linarith only [n.constant]) n.toNeedle.pos.le
  obtain ⟨x,hx,j,hj⟩ := n.pick ha
  rw [hj,n.per.zsmul]
  exact n.local_bound (by linarith only [hx,n.gap.pos])

theorem inside_modulus (e : Spread w u X T z R)
    (hx : |x-z| ≤ 32*l) (hy : |y-z| ≤ 32*l) (hd : |X T x-X T y| ≤ 1) :
    |correction w T v (X T x)-correction w T v (X T y)| ≤
      16*K*R*√|X T x-X T y| := by
  have hk := zero_lt_one.trans_le n.constant
  have hl := n.gap.pos
  have hr := e.R_pos
  have hh := (n.shape _ n.gap n.small)
  let g := fun a => w 0 a-insertAt (w 0) z l a
  have hu := (n.band.bound T (right_mem_Icc.mpr n.flow.time) x hx).2
  have hv : |g x-g y| * |dx X T x| ≤ 4*K*|X T x-X T y| := by
    rw [abs_of_pos (n.flow.jac_pos _)]
    linarith only [mul_le_mul (show |g x-g y| ≤ _ from hh.2 x y hx hy)
      hu (n.flow.jac_pos _).le (by positivity),
      mul_le_mul_of_nonneg_left (n.band.separation n.flow hx hy).1 hk.le]
  have hw : |g y| * |dx X T x-dx X T y| ≤ 8*K*R*√|X T x-X T y| := by
    have hi := e.jac_holder n.band hx hy
    linarith only [mul_le_mul (show |g y| ≤ _ from hh.1 y hy) hi
      (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_left n.narrow
      (show 0 ≤ K*R*√|X T x-X T y| by positivity)]
  rw [n.formula,n.formula]
  change |g x*dx X T x-g y*dx X T y| ≤ _
  rw [show g x*dx X T x-g y*dx X T y =
    (g x-g y)*dx X T x + g y*(dx X T x-dx X T y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hm := Real.le_sqrt_self_iff.mpr hd
  linarith only [hv,hw,mul_le_mul_of_nonneg_left hm hk.le,mul_le_mul_of_nonneg_right e.level
    (show 0 ≤ K*√|X T x-X T y| by positivity),mul_nonneg hk.le (sqrt_nonneg |X T x-X T y|)]

theorem nearby (hx : |x-z| ≤ 8*l) (hd : |X T x-X T y| ≤ dx X T z*l) :
    |y-z| ≤ 32*l := by
  have hl := n.gap.pos
  have hu : |x-z| ≤ 32*l := by linarith
  have hj := n.flow.jac_pos z
  have hh := mul_le_mul_of_nonneg_right hl.le hj.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  by_contra! he
  have hs := abs_le.mp hd
  rcases lt_abs.mp he with h|h
  · have hm := n.flow.increasing (by linarith only [h] : z+32*l < y)
    have hv := (n.band.separation n.flow
      (by rw [add_sub_cancel_left,abs_of_pos (by positivity)] : |z+32*l-z| ≤ 32*l) hu).1
    rw [abs_of_nonneg (sub_nonneg.mpr (n.flow.increasing.monotone
      (show x ≤ z+32*l by linarith))),abs_of_nonneg (by linarith : 0 ≤ z+32*l-x)] at hv
    linarith only [hv,hs.1,hm,mul_le_mul_of_nonneg_left h₂ hj.le,hh]
  have hm := n.flow.increasing (by linarith only [h] : y < z-32*l)
  have hv := (n.band.separation n.flow hu (show |z-32*l-z| ≤ 32*l by
    rw [show z-32*l-z= -(32*l) by ring,abs_neg,abs_of_pos (by positivity)])).1
  rw [abs_of_nonneg (sub_nonneg.mpr (n.flow.increasing.monotone
    (show z-32*l ≤ x by linarith))),abs_of_nonneg (by linarith : 0 ≤ x-(z-32*l))] at hv
  linarith only [hv,hs.2,hm,mul_le_mul_of_nonneg_left h₁ hj.le,hh]

end Shaped
end DeGregorio.Material
