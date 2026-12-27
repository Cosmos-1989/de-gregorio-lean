module
public import DeGregorio.CutReciprocal

/-! # Integrating the truncated transform on a finite source interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def window (f : ℝ → ℝ) (l b a x : ℝ) :=
  ∫ z in l..b, f z * pole a (x-z)

def pot (f : ℝ → ℝ) (l b x : ℝ) := ∫ z in l..b, f z * log (x-z)

def cutPot (f : ℝ → ℝ) (l b a x : ℝ) := ∫ z in l..b, f z * capped a (x-z)

theorem capped_cont {a : ℝ} (ha : 0 < a) : Continuous (capped a) :=
  (continuous_const.max continuous_id.abs).log fun _ => (lt_max_of_lt_left ha).ne'

theorem window_int {f : ℝ → ℝ} (hf : Continuous f) {l b a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntervalIntegrable (fun z => f z * pole a (x-z)) volume l b := by
  have hi := (hf.intervalIntegrable (μ := volume) l b).def'
  have hm : Measurable (fun z => pole a (x-z)) :=
    (pole_meas a).comp (measurable_const.sub measurable_id)
  rw [intervalIntegrable_iff]
  have hj := hi.integrable.bdd_mul (c := a⁻¹) hm.aestronglyMeasurable
    (Eventually.of_forall fun z => pole_bound ha _)
  simpa only [mul_comm] using! hj

theorem window_primitive {f : ℝ → ℝ} (hf : Continuous f) {l b a x y : ℝ}
    (hb : l ≤ b) (ha : 0 < a) (hx : x ≤ y) :
    (∫ t in x..y, window f l b a t) = cutPot f l b a y - cutPot f l b a x := by
  let μ := (volume : Measure ℝ).restrict (Ioc x y)
  let ν := (volume : Measure ℝ).restrict (Ioc l b)
  have hi : Integrable f ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (hf.intervalIntegrable l b)
  have hj : Integrable (fun _ => (1:ℝ)) μ := integrable_const 1
  have hm : Measurable (fun p : ℝ × ℝ => pole a (p.1-p.2)) :=
    (pole_meas a).comp (measurable_fst.sub measurable_snd)
  have hp : Integrable (Function.uncurry fun t z => f z * pole a (t-z)) (μ.prod ν) := by
    have ht := (hj.mul_prod hi).bdd_mul (c := a⁻¹) hm.aestronglyMeasurable
      (Eventually.of_forall fun p => pole_bound ha _)
    simpa only [mul_one,mul_comm] using! ht
  have hc (t : ℝ) : Continuous (fun z : ℝ => f z * capped a (t-z)) :=
    hf.mul ((capped_cont ha).comp (continuous_const.sub continuous_id))
  have ht (z : ℝ) : (∫ t in Ioc x y, f z * pole a (t-z)) =
      f z * capped a (y-z) - f z * capped a (x-z) := by
    rw [← intervalIntegral.integral_of_le hx,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right,pole_primitive ha,mul_sub]
  have he := integral_integral_swap hp
  simp only [μ,ν,ht] at he
  unfold window cutPot
  simp only [intervalIntegral.integral_of_le hx,intervalIntegral.integral_of_le hb]
  rw [he,integral_sub ((hc y).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hc x).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]

end DeGregorio.Line
