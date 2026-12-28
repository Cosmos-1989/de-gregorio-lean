module
public import DeGregorio.ExteriorPole
public import DeGregorio.IncomingRow

/-! # Bounds on a same-sign source on either side of the center -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Mixed Ray


def sameKernel (η r s : ℝ) := if η = 1 then rawOne r s else K r s

variable {r s η : ℝ}

theorem same_forward (hr : 0 < r) (ht : r < s) :
    rawOne r s ≤ 1/(s-r)^3 + 3/(r*s*(r+s)) := by
  have hd := sub_pos.mpr ht
  have hs := hr.trans ht
  refine (outer_le hr ht).trans ?_
  rcases le_total s (2*r) with hh|hh
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_succ,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hh]) (by linarith only [hr])
      hd.le hr.le) hd.le
  refine le_add_of_nonneg_of_le (by positivity) ?_
  field_simp
  linarith only [hh]

theorem same_bound (h : direction η) (hr : 0 < r) (hs : 0 < s)
    (ht : η*s ≤ 0 ∨ r < η*s) :
    sameKernel η r s ≤ 1/|r-η*s|^3 + 3/(r*s*(r+s)) := by
  rcases h with rfl|rfl
  · rw [one_mul] at ht
    have hx := ht.resolve_left hs.not_ge
    rw [sameKernel,ite_eq_left rfl,one_mul,abs_sub_comm,abs_of_pos (sub_pos.mpr hx)]
    exact same_forward hr hx
  rw [sameKernel,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)]
  exact (K_le hr hs).trans (le_add_of_nonneg_of_le (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

theorem same_far (h : direction η) (hr : 0 < r) (hs : 2*r ≤ s) :
    sameKernel η r s ≤ 2/(r*s^2) := by
  have hx : 0 < s := by linarith only [hr,hs]
  have ht : r < s := by linarith only [hr,hs]
  have hd := sub_pos.mpr ht
  rcases h with rfl|rfl
  · rw [sameKernel,ite_eq_left rfl]
    refine (outer_le hr ht).trans ?_
    field_simp
    linarith only [hs]
  rw [sameKernel,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)]
  refine (K_le hr hx).trans ?_
  field_simp
  linarith only [hr,hx]

theorem same_geometry (h : direction η) (hr : 0 < r) (hs : 0 < s) :
    |r-η*s| ≤ r+s := by
  refine (abs_sub _ _).trans ?_
  rcases h with rfl|rfl <;> simp [abs_of_pos hr,abs_of_pos hs]

end DeGregorio.Local
