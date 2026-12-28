module
public import DeGregorio.SameKernel
public import DeGregorio.ExternalComparison

/-! # Retaining the opposite sign and charging only the same sign -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Mixed


namespace Division

variable {ι : Type*} (d : Division ι) {g : ℝ → ℝ} {ε r s : ℝ} {i j k : ι}

def outside (g : ℝ → ℝ) (ε : ℝ) (i : ι) (η s : ℝ) :=
  max (oriented ε g (d.mid i) (η*s) - d.ray g ε i (η*s)) 0

def charge (g : ℝ → ℝ) (ε : ℝ) (i : ι) (η : ℝ) (q : ℝ × ℝ) :=
  d.ray g ε i q.1 * d.outside g ε i η q.2 * sameKernel η q.1 q.2

theorem outside_zero {η : ℝ} (hs : η*s ∈ Ioo 0 (d.length ε i)) :
    d.outside g ε i η s = 0 := by rw [outside,d.ray_inside hs,sub_self,max_self]

theorem beyond {η : ℝ} (hv : d.ray g ε i r ≠ 0) (hp : d.outside g ε i η s ≠ 0) :
    η*s ≤ 0 ∨ r < η*s := by
  rcases le_or_gt (η*s) 0 with ha|ha
  · exact .inl ha
  exact .inr ((d.ray_ne hv).2.trans_le
    (le_of_not_gt fun hh => hp (d.outside_zero ⟨ha,hh⟩)))

theorem forward_charge (hf : d.Fits g) (he : direction ε) (i : ι)
    (hr : 0 < r) (hs : 0 < s) :
    d.ray g ε i r * ((oriented ε g (d.mid i) s - d.ray g ε i s)*Ray.rawOne r s) ≤
      d.charge g ε i 1 (r,s) := by
  simp only [charge,outside,sameKernel,ite_true,one_mul]
  by_cases hv : d.ray g ε i r = 0
  · simp only [hv,zero_mul,le_refl]
  rcases lt_or_ge s (d.length ε i) with ht|ht
  · rw [d.ray_inside (show s ∈ Ioo 0 (d.length ε i) from ⟨hs,ht⟩)]
    simp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (hf.nonneg he i r)) (outer_nonneg hr ((d.ray_ne hv).2.trans_le ht))

theorem backward_charge [Fintype ι] (hf : d.Fits g) (hp : Function.Periodic g (2*π))
    (he : direction ε) (i : ι) (hr : 0 < r) (hs : 0 < s) :
    d.rowDensity g ε i (r,s) - d.charge g ε i (-1) (r,s) ≤
      d.ray g ε i r * (flipped (oriented ε g (d.mid i)) s * K r s) := by
  refine (sub_le_sub (d.row_le he hp hf i hr hs) le_rfl).trans_eq ?_
  simp only [charge,outside,sameKernel,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),
    neg_one_mul,d.ray_left (neg_nonpos.mpr hs.le),sub_zero,flipped]
  rcases le_total 0 (oriented ε g (d.mid i) (-s)) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]
    ring
  rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]
  ring

theorem charge_bound [Fintype ι] (hf : d.Fits g) (hp : Function.Periodic g (2*π))
    (he : direction ε) (i : ι) (hr : 0 < r) (hs : 0 < s) :
    d.rowDensity g ε i (r,s) - (d.charge g ε i (-1) (r,s) + d.charge g ε i 1 (r,s)) ≤
      externalPair (d.ray g ε i) (oriented ε g (d.mid i)) r s := by
  rw [← sub_sub]
  exact sub_le_sub (d.backward_charge hf hp he i hr hs) (d.forward_charge hf he i hr hs)

end Division
end DeGregorio.Local
