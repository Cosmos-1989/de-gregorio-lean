module
public import DeGregorio.CorrelationEdges
public import DeGregorio.FisherLimit

/-! # Integrating the differentiated correlation in the separation variable -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher

def second (f : ℝ → ℝ) (r : ℝ) := oddCorr f (deriv (deriv f)) r / r

variable {f : ℝ → ℝ} {a b : ℝ}

theorem edge_deriv (hf : SmoothDatum f) (ha : 0 < a) :
    HasDerivAt (edge f) (second f a - 4 * (imbalance f a / a^3)) a := by
  have hc := hf.1.continuous
  have hi := (even_deriv hc hf.derivative a).fun_div (hasDerivAt_id' a) ha.ne'
  have hj := (odd_deriv hc hf a).fun_div ((hasDerivAt_id' a).fun_pow 2) (pow_ne_zero _ ha.ne')
  refine (hi.fun_add hj).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,correlation_eq hf,second]
  field_simp
  ring

theorem second_int (hf : SmoothDatum f) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (second f) volume a b := by
  have hc : Continuous (oddCorr f (deriv (deriv f))) :=
    continuous_iff_continuousAt.mpr fun x =>
      (odd_deriv hf.1.continuous hf.derivative.derivative x).continuousAt
  rw [show second f = fun t => oddCorr f (deriv (deriv f)) t / t from rfl]
  refine (hc.continuousOn.div continuousOn_id ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun _ ht => (ha.trans_le ht.1).ne'

theorem second_band (hf : SmoothDatum f) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, second f t) =
      edge f b - edge f a + 4 * (∫ t in a..b, imbalance f t / t^3) := by
  have hi : IntervalIntegrable (fun t => imbalance f t / t^3) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((imbalance_int hf).mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)))
  have hj := second_int hf ha hab
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := edge f)
    (f' := fun t => second f t - 4*(imbalance f t / t^3)) (a := a) (b := b)
    (by rw [uIcc_of_le hab]; exact fun t ht => edge_deriv hf (ha.trans_le ht.1))
    (hj.sub (hi.const_mul 4))
  rw [intervalIntegral.integral_sub hj (hi.const_mul 4),intervalIntegral.integral_const_mul] at hd
  exact sub_eq_iff_eq_add.mp hd

theorem middle_limit {g : ℝ → ℝ} (hi : IntegrableOn g (Ioi 0)) :
    Tendsto (fun b => ∫ t in b⁻¹..b, g t) atTop (𝓝 (∫ t in Ioi (0:ℝ), g t)) := by
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hr : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hi.mono_set Ioc_subset_Ioi_self)
  have ht : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he := ((intervalIntegral.continuousOn_primitive_interval' hr left_mem_uIcc)
    0 left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    rw [uIcc_of_le zero_le_one]
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hb),inv_le_one_of_one_le₀ hb⟩⟩)
  rw [intervalIntegral.integral_same] at he
  have hv := hl.sub he
  rw [sub_zero] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  have hx := inv_nonneg.mpr (zero_le_one.trans hb)
  have hy := (inv_le_one_of_one_le₀ hb).trans hb
  have hu : IntervalIntegrable g volume 0 b⁻¹ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hi.mono_set Ioc_subset_Ioi_self)
  have hw : IntervalIntegrable g volume b⁻¹ b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (hi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx)))
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hu hw).symm

theorem second_limit (hf : SmoothDatum f) :
    Tendsto (fun b => ∫ t in b⁻¹..b, second f t) atTop (𝓝 (4 * interaction f)) := by
  have hi := (edge_large hf).sub ((edge_small hf).comp tendsto_inv_atTop_nhdsGT_zero)
  have hj := (middle_limit (imbalance_int hf)).const_mul 4
  have he := hi.add hj
  rw [sub_zero,zero_add,← interaction_eq hf] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  exact (second_band hf (inv_pos.mpr (zero_lt_one.trans_le hb))
    ((inv_le_one_of_one_le₀ hb).trans hb)).symm

end DeGregorio.Fisher
