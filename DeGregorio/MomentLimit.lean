module
public import DeGregorio.MomentPart
public import DeGregorio.FisherCut

/-! # The signed logarithmic subtraction at a root -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment
variable {f : ℝ → ℝ} {a : ℝ}

theorem quotient_int (hf : SmoothDatum f) (ha : 0 < a) :
    IntegrableOn (fun r => f r / r^2) (Ioi a) := by
  simp only [div_eq_mul_inv]
  exact (inverse_square ha).integrable.bdd_mul hf.1.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => by rw [norm_eq_abs]; exact supNorm_bound hf.1.continuous hf.2 x))

theorem cut_eq (hf : SmoothDatum f) (hz : f 0 = 0) (ha : a ∈ Ioc (0:ℝ) 1) :
    (∫ r in Ioi a, residual f r) =
      (∫ r in Ioi a, f r / r^2) - deriv f 0 * log (1/a) := by
  have hd : Disjoint (Ioc a 1) (Ioi (1:ℝ)) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hx.2) hy)
  have hi := residual_int hf
  have hj := quotient_int hf ha.1
  rw [← Ioc_union_Ioi_eq_Ioi ha.2,
    setIntegral_union hd measurableSet_Ioi
      (hi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.1.le)))
      (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    setIntegral_union hd measurableSet_Ioi (hj.mono_set Ioc_subset_Ioi_self)
      (quotient_int hf zero_lt_one)]
  have ht : (∫ r in Ioi (1:ℝ), residual f r) = ∫ r in Ioi (1:ℝ), f r/r^2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    rw [residual,cutoff,ite_eq_right (not_le.mpr (mem_Ioi.mp hr)),mul_zero,hz,sub_zero,sub_zero]
  have hp := Fisher.pole_left ha.1 zero_lt_one (deriv f 0)
  simp only [sub_zero,log_one,zero_sub,intervalIntegral.integral_of_le ha.2,
    intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2] at hp
  have he : (∫ r in Ioc a 1, residual f r) =
      ∫ r in Ioc a 1, f r/r^2 - deriv f 0/r := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr' := (ha.1.trans hr.1).ne'
    rw [residual,cutoff,ite_eq_left hr.2,hz,sub_zero]
    field_simp
  rw [ht,he,integral_sub (hj.mono_set Ioc_subset_Ioi_self).integrable hp.1.integrable,
    hp.2,one_div,log_inv]
  ring

theorem finite_limit (hf : SmoothDatum f) (hz : f 0 = 0) :
    Tendsto (fun a => (∫ r in Ioi a, f r / r^2) - deriv f 0 * log (1/a))
      (𝓝[>] 0) (𝓝 (finite f)) := by
  refine (((residual_int hf).continuousWithinAt_Ici_primitive_Ioi.tendsto).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)]
    with a ha hb
  exact cut_eq hf hz ⟨ha,hb⟩

end DeGregorio.Moment
