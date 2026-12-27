module
public import DeGregorio.OddPole

/-! # The physical exclusion and its vanishing asymmetric part -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def kept (u : ℝ) := {h : ℝ | u < |exp h - 1|}

theorem kept_meas (u : ℝ) : MeasurableSet (kept u) :=
  measurableSet_lt measurable_const (continuous_exp.sub continuous_const).abs.measurable

theorem kept_split {u : ℝ} (hu : u < 1) (hp : 0 < u) :
    kept u = Iio (- -log (1-u)) ∪ Ioi (log (1+u)) := by
  ext h
  simp only [kept,mem_ofPred_eq,lt_abs,neg_neg,mem_union,mem_Iio,mem_Ioi,
    lt_log_iff_exp_lt (sub_pos.mpr hu),log_lt_iff_lt_exp (by linarith : 0 < 1+u)]
  constructor
  · rintro (hl|hr)
    · right; linarith
    · left; linarith
  · rintro (hl|hr)
    · right; linarith
    · left; linarith

theorem deleted_length {u : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/2)) :
    u/2 ≤ log (1+u) ∧ log (1+u) ≤ -log (1-u) ∧
      -log (1-u) - log (1+u) ≤ 2*u^2 := by
  obtain ⟨hp,hs⟩ := hu
  have h₁ : 0 < 1+u := by linarith
  have h₂ : 0 < 1-u := by linarith
  have h₃ : 0 < 1-u^2 := by nlinarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr h₁)
  rw [log_inv] at hl
  have he : -log (1-u) - log (1+u) = -log (1-u^2) := by
    rw [neg_sub_left, add_comm (log _), ← log_mul h₂.ne' h₁.ne',show (1-u)*(1+u) = 1-u^2 by ring]
  have hk := log_le_sub_one_of_pos (inv_pos.mpr h₃)
  rw [log_inv] at hk
  refine ⟨?_,sub_nonneg.mp ?_,?_⟩
  · have : (1+u)⁻¹ ≤ 1-u/2 := by rw [inv_le_iff_one_le_mul₀ h₁]; nlinarith
    linarith
  · rw [he]
    exact neg_nonneg.mpr (log_nonpos h₃.le (by nlinarith))
  rw [he]
  have : (1-u^2)⁻¹ ≤ 1+2*u^2 := by
    rw [inv_le_iff_one_le_mul₀ h₃]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u^2 by nlinarith)]
  linarith

theorem pole_truncated {u : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/2)) :
    IntegrableOn primitive (kept u) ∧ |∫ h in kept u, primitive h| ≤ 4*u := by
  obtain ⟨hl,ho,hb⟩ := deleted_length hu
  have hp := (half_pos hu.1).trans_le hl
  rw [kept_split (by linarith [hu.2]) hu.1]
  obtain ⟨hi,he⟩ := pole_pair hp ho
  refine ⟨hi,?_⟩
  rw [he]
  refine (pole_cost hp ho).trans ((div_le_iff₀ hp).mpr ?_)
  nlinarith only [hb,mul_le_mul_of_nonneg_left hl hu.1.le]

theorem pole_limit :
    Tendsto (fun u => ∫ h in kept u, primitive h) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0) (s := Ioi (0:ℝ)))).const_mul (4:ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with u _ hu
  rw [norm_eq_abs]
  exact (pole_truncated hu).2

end DeGregorio.Ray
