module
public import DeGregorio.RayPrimitive

/-!
# Converting the kernel and primitive to physical radii
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Ray

theorem exp_half_log {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    exp ((log r-log s)/2) = r / √(r*s) := by
  rw [exp_half, exp_sub, exp_log hr,exp_log hs, sqrt_div hr.le, sqrt_mul hr.le]
  have hr' := sqrt_pos.mpr hr
  have hs' := sqrt_pos.mpr hs
  field_simp
  exact sq_sqrt hr.le

theorem sinh_log {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    2 * sinh ((log r-log s)/2) = (r-s) / √(r*s) := by
  rw [sinh_eq, ← neg_div, neg_sub, exp_half_log hr hs, exp_half_log hs hr, mul_comm s r]
  ring

theorem cosh_log {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    2 * cosh ((log r-log s)/2) = (r+s) / √(r*s) := by
  rw [cosh_eq, ← neg_div, neg_sub, exp_half_log hr hs, exp_half_log hs hr, mul_comm s r]
  ring

theorem primitive_log {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    primitive (log r-log s) = √(r*s)/(r-s) := by
  rw [primitive,sinh_log hr hs,inv_div]

theorem kernel_log {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    2*k (log r-log s) = √(r*s)*(r+s)/(r-s)^2 := by
  rw [k, ← mul_div_assoc, cosh_log hr hs,
    show 4 * sinh ((log r-log s)/2)^2 = (2 * sinh ((log r-log s)/2))^2 by ring,
    sinh_log hr hs, div_pow,div_div_eq_mul_div]
  have hh : 0 < √(r*s) := by positivity
  rw [show (r+s) / √(r*s) * √(r*s)^2 = √(r*s)*(r+s) by field_simp]

theorem left_cutoff {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (fun v => k (log r - v)) {v | exp v < r-a} ∧
    (∫ v in {v | exp v < r-a}, k (log r - v)) = √(r*(r-a))/a := by
  by_cases h : 0 < r-a
  · have hs : {v | exp v < r-a} = Iio (log (r-a)) := by
      ext v
      exact (lt_log_iff_exp_lt h).symm
    rw [hs]
    have he := left_tail (log_lt_log h (sub_lt_self r ha))
    exact ⟨he.1,he.2.trans (by rw [primitive_log hr h,sub_sub_cancel])⟩
  have hs : {v | exp v < r-a} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun v hv => h ((exp_pos v).trans hv))
  rw [hs,sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt h))]
  simp

theorem right_cutoff {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (fun v => k (log r - v)) {v | r+a < exp v} ∧
    (∫ v in {v | r+a < exp v}, k (log r - v)) = √(r*(r+a))/a := by
  have hm := add_pos hr ha
  have hs : {v | r+a < exp v} = Ioi (log (r+a)) := by
    ext v
    exact (log_lt_iff_lt_exp hm).symm
  rw [hs]
  have he := right_tail (log_lt_log hr (lt_add_of_pos_right _ ha))
  exact ⟨he.1,he.2.trans (by rw [primitive_log hm hr,add_sub_cancel_left,mul_comm (r+a) r])⟩

theorem cutoff_integral {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (fun v => k (log r - v)) {v | a < |r-exp v|} ∧
    (∫ v in {v | a < |r-exp v|}, k (log r - v)) =
      √(r*(r-a))/a + √(r*(r+a))/a := by
  have he : {v | a < |r-exp v|} = {v | exp v < r-a} ∪ {v | r+a < exp v} := by
    ext v
    simp only [mem_ofPred_eq, mem_union,lt_abs]
    constructor <;> rintro (h|h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hd : Disjoint {v | exp v < r-a} {v | r+a < exp v} := by
    apply disjoint_left.mpr
    intro v h₁ h₂
    simp only [mem_ofPred_eq] at h₁ h₂
    linarith
  have hm : MeasurableSet {v | r+a < exp v} := measurableSet_lt measurable_const measurable_exp
  obtain ⟨h₁,e₁⟩ := left_cutoff hr ha
  obtain ⟨h₂,e₂⟩ := right_cutoff hr ha
  rw [he,setIntegral_union hd hm h₁ h₂,e₁,e₂,integrableOn_union]
  exact ⟨⟨h₁,h₂⟩,rfl⟩

end DeGregorio.Ray
