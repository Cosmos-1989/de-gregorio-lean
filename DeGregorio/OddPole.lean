module
public import DeGregorio.CorrectedKernel

/-!
# Truncating the odd pole in logarithmic coordinates

With a physical cutoff at radius r and relative width u the deleted
displacements run from log(1-u) to log(1+u). Oddness leaves a short
positive interval. We estimate its integral before taking the limit.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

theorem primitive_meas : Measurable primitive := by
  exact (show Continuous (fun x : ℝ => 2*sinh (x/2)) by fun_prop).measurable.inv

theorem primitive_int {a : ℝ} (ha : 0 < a) : IntegrableOn primitive (Ioi a) := by
  have hp : 0 < 1 - exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) a).integrable.div_const
    (1-exp (-a))).mono' primitive_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  have hl : 1 - exp (-a) ≤ 1-exp (-h) :=
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (mem_Ioi.mp hh).le)) _
  rw [norm_eq_abs,primitive_exp,abs_of_pos (div_pos (exp_pos _) (hp.trans_le hl))]
  simp only [show -h/2 = -1/2*h by ring]
  exact div_le_div_of_nonneg_left (exp_pos _).le hp hl

theorem pole_pair {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn primitive (Iio (-b) ∪ Ioi a) ∧
    (∫ h in Iio (-b) ∪ Ioi a, primitive h) = ∫ h in a..b, primitive h := by
  have hi := primitive_int ha
  have hj := primitive_int (ha.trans_le hab)
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hn : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hs : (Neg.neg : ℝ → ℝ) ⁻¹' (Iio (-b)) = Ioi b := by ext x; simp
  have hk : IntegrableOn primitive (Iio (-b)) := by
    rw [← hm.integrableOn_comp_preimage hn,hs]
    simpa only [Function.comp_def,primitive_odd] using! hj.neg
  have he := hm.setIntegral_preimage_emb hn primitive (Iio (-b))
  rw [hs] at he
  simp only [primitive_odd,integral_neg] at he
  have hd : Disjoint (Iio (-b)) (Ioi a) := disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge (show -b ≤ a by linarith)) ((mem_Ioi.mp hy).trans (mem_Iio.mp hx))
  have hd' : Disjoint (Ioc a b) (Ioi b) := disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge hx.2) hy
  refine ⟨hk.union hi,?_⟩
  rw [setIntegral_union hd measurableSet_Ioi hk hi,← he,intervalIntegral.integral_of_le hab]
  have hu := setIntegral_union hd' measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) hj
  rw [Ioc_union_Ioi_eq_Ioi hab] at hu
  rw [hu]
  ring

theorem pole_cost {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ h in a..b, primitive h| ≤ (b-a)/a := by
  rw [← norm_eq_abs,div_eq_mul_inv,mul_comm,← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro h hh
  rw [uIoc_of_le hab] at hh
  rw [norm_eq_abs]
  exact (primitive_bound (ha.trans hh.1)).trans (inv_anti₀ ha hh.1.le)

end DeGregorio.Ray
