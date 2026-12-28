module
public import DeGregorio.SplitStrain
public import DeGregorio.MomentPart

/-! # The same-side kernel beyond the end of a ray -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment


variable {r s l : ℝ}

theorem outer_formula (hr : 0 < r) (hs : r < s) :
    rawOne r s = (r/(s-r) + log ((s-r)/s))/r^3 := by
  have hd := sub_pos.mpr hs
  rw [rawOne,abs_sub_comm,abs_of_pos hd,show r-s = -(s-r) by ring]
  field_simp
  ring

theorem outer_nonneg (hr : 0 < r) (hs : r < s) : 0 ≤ rawOne r s := by
  have hd := sub_pos.mpr hs
  have ht := hr.trans hs
  have hx := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < (s-r)/s by positivity))
  rw [log_inv,show ((s-r)/s)⁻¹ - 1 = r/(s-r) by field_simp; ring] at hx
  rw [outer_formula hr hs]
  exact div_nonneg (by linarith only [hx]) (pow_pos hr 3).le

theorem outer_le (hr : 0 < r) (hs : r < s) : rawOne r s ≤ 1/(r*s*(s-r)) := by
  have hd := sub_pos.mpr hs
  have ht := hr.trans hs
  have hx := log_le_sub_one_of_pos (show 0 < (s-r)/s by positivity)
  rw [outer_formula hr hs]
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl hx) (pow_pos hr 3).le).trans_eq ?_
  field_simp
  ring

theorem exterior_le (hr : 0 < r) (hl : r < l) (hs : l ≤ s) :
    rawOne r s ≤ l/(r*(l-r)) * (s^2)⁻¹ := by
  have ht := hr.trans hl
  have hu := ht.trans_le hs
  have hd := sub_pos.mpr hl
  have hj := sub_pos.mpr (hl.trans_le hs)
  refine (outer_le hr (hl.trans_le hs)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs hr.le]

variable {v b : ℝ → ℝ} {P : ℝ}

theorem exterior_int (hb : Flux.Test b P) (hv : Continuous v)
    (he : ∀ t ∈ Ioo (0:ℝ) l, v t = b t) (hz : ∀ t, l ≤ t → v t = 0)
    (hr : 0 < r) (hl : r < l) :
    IntegrableOn (fun s => (b s-v s)*rawOne r s) (Ioi 0) := by
  have ht := hr.trans hl
  have hd := sub_pos.mpr hl
  have hp := hb.nonneg
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr (inverse_square hr)
  have hm : Measurable (fun s => (b s-v s)*rawOne r s) := by
    have hc := hb.cont
    unfold rawOne
    fun_prop
  refine (hi.const_mul (P*(l/(r*(l-r))))).integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖(b s-v s)*rawOne r s‖ ≤ P*(l/(r*(l-r))) *
    (Ioi r).indicator (fun t : ℝ => (t^2)⁻¹) s
  rw [norm_eq_abs,abs_mul]
  rcases lt_or_ge s l with hu|hu
  · rw [he s ⟨hs,hu⟩,sub_self,abs_zero,zero_mul]
    exact mul_nonneg (by positivity)
      (indicator_nonneg (fun x _ => inv_nonneg.mpr (sq_nonneg x)) s)
  have hx := hl.trans_le hu
  rw [hz s hu,sub_zero,abs_of_nonneg (outer_nonneg hr hx),indicator_of_mem hx,mul_assoc]
  exact mul_le_mul (hb.bound s) (exterior_le hr hl hu) (outer_nonneg hr hx) hp

end DeGregorio.Local
