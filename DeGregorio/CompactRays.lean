module
public import DeGregorio.MovedPartition
public import DeGregorio.OneSidedIdentity

/-! # Lipschitz profiles on a single copy of each assigned interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Flux


namespace Division
variable {ι : Type*} {f g : ℝ → ℝ} {x y r s ε L : ℝ} {i j : ι} (d : Division ι)

theorem ray_inside (h : r ∈ Ioo 0 (d.length ε i)) :
    d.ray f ε i r = oriented ε f (d.mid i) r := ite_eq_left h

theorem ray_outside (h : r ∉ Ioo 0 (d.length ε i)) : d.ray f ε i r = 0 := ite_eq_right h

theorem ray_ne (h : d.ray f ε i r ≠ 0) : r ∈ Ioo 0 (d.length ε i) := by
  by_contra hn
  exact h (d.ray_outside hn)

theorem ray_left (h : r ≤ 0) : d.ray f ε i r = 0 := d.ray_outside (fun e => e.1.not_ge h)

theorem ray_right (h : 2*π ≤ r) : d.ray f ε i r = 0 :=
  d.ray_outside (fun e => e.2.not_ge ((d.lengths ε i).2.le.trans h))

theorem ray_le (f : ℝ → ℝ) (ε : ℝ) (i : ι) (r : ℝ) :
    |d.ray f ε i r| ≤ |oriented ε f (d.mid i) r| := by
  by_cases h : r ∈ Ioo 0 (d.length ε i)
  · rw [d.ray_inside h]
  rw [d.ray_outside h,abs_zero]
  exact abs_nonneg _

variable {d} (h : d.Fits f) (he : direction ε)
include h he

theorem Fits.nonneg (i : ι) (r : ℝ) : 0 ≤ d.ray f ε i r := by
  by_cases hm : r ∈ Ioo 0 (d.length ε i)
  · rw [d.ray_inside hm,oriented]
    rcases he with rfl|rfl
    · simp only [length,ite_true] at hm
      rw [one_mul,one_mul]
      exact h.2.2.1 i _ ⟨lt_add_of_pos_right _ hm.1,by linarith only [hm.2]⟩
    norm_num [length] at hm
    rw [neg_one_mul,neg_one_mul]
    exact neg_nonneg.mpr (h.2.1 i _ ⟨by linarith only [hm.2],by linarith only [hm.1]⟩)
  rw [d.ray_outside hm]

theorem Fits.far_zero (i : ι) : oriented ε f (d.mid i) (d.length ε i) = 0 := by
  rcases he with rfl|rfl
  · simp [oriented,length,add_sub_cancel,h.1 i]
  norm_num [oriented,length,h.1 i]

theorem Fits.clamped (i : ι) (r : ℝ) :
    d.ray f ε i r = oriented ε f (d.mid i) (max 0 (min r (d.length ε i))) := by
  rcases le_or_gt r 0 with hr|hr
  · rw [d.ray_left hr,max_eq_left ((min_le_left ..).trans hr)]
    simp [oriented,(h.1 i).2.1]
  rcases lt_or_ge r (d.length ε i) with hl|hl
  · rw [d.ray_inside ⟨hr,hl⟩,min_eq_left hl.le,max_eq_right hr.le]
  rw [min_eq_right hl,max_eq_right (d.lengths ε i).1.le,h.far_zero he,
    d.ray_outside (fun e => e.2.not_ge hl)]

theorem Fits.compact (ht : Test f L) (i : ι) : Line.Compact (d.ray f ε i) (2*π) L := by
  have hu : |ε| = 1 := by rcases he with rfl|rfl <;> norm_num
  have hl : Lip (d.ray f ε i) L := by
    intro x y
    rw [h.clamped he,h.clamped he,oriented,oriented,← mul_sub,abs_mul,hu,one_mul]
    apply (ht.lip _ _).trans
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,hu,one_mul]
    apply mul_le_mul_of_nonneg_left _ ht.nonneg
    have hv : LipschitzWith 1 (fun r => max (0:ℝ) (min r (d.length ε i))) :=
      (LipschitzWith.id.min_const _).const_max _
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hv.dist_le_mul x y
  exact ⟨⟨lip_continuous ht.nonneg hl,ht.nonneg,hl⟩,two_pi_pos,
    fun _ hx => d.ray_left hx,fun _ hx => d.ray_right hx⟩

end Division
end DeGregorio.Local
