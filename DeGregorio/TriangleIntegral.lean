module
public import DeGregorio.LabelPrimitive

/-! # Fubini on a closed time triangle -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

def triangle (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}

theorem triangle_compact (T : ℝ) : IsCompact (triangle T) := by
  have he : triangle T = {p : ℝ × ℝ | p.2 ≤ p.1} ∩ (Icc 0 T ×ˢ Icc 0 T) := by
    ext ⟨t,v⟩
    simp only [triangle,mem_ofPred,mem_inter_iff,mem_prod,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,⟨h.1.trans h.2.1,h.2.2⟩,h.1,h.2.1.trans h.2.2⟩,
      fun h => ⟨h.2.2.1,h.1,h.2.1.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_left (isClosed_le continuous_snd continuous_fst)

theorem triangle_swap {T : ℝ} (ht : 0 ≤ T) {F : Field}
    (hf : ContinuousOn (Function.uncurry F) (triangle T)) :
    IntervalIntegrable (fun t => ∫ v in (0:ℝ)..t, F t v) volume 0 T ∧
    IntervalIntegrable (fun v => ∫ t in v..T, F t v) volume 0 T ∧
    (∫ t in (0:ℝ)..T, ∫ v in (0:ℝ)..t, F t v) = ∫ v in (0:ℝ)..T, ∫ t in v..T, F t v := by
  let S := {p : ℝ × ℝ | p.2 < p.1}
  have hs : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G := S.indicator (Function.uncurry F)
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have hi : Integrable G (μ.prod μ) := by
    unfold μ G
    rw [Measure.prod_restrict]
    apply (integrableOn_indicator_iff hs.nullMeasurableSet).mpr
    exact (hf.integrableOn_compact (triangle_compact _)).mono_set
      (fun _ h => ⟨h.2.2.1.le,(mem_ofPred.mp h.1).le,h.2.1.2⟩)
  have hl : EqOn (fun t => ∫ v, G (t,v) ∂μ)
      (fun t => ∫ v in (0:ℝ)..t, F t v) (Ioc 0 T) := by
    intro t h
    have he : (fun v => G (t,v)) = (Iio t).indicator (F t) := by
      ext v
      simp [G,S,indicator]
    change (∫ v in Ioc 0 T, G (t,v)) = ∫ v in (0:ℝ)..t, F t v
    rw [he,setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le h.1.le,
      integral_Ioc_eq_integral_Ioo,show Ioc 0 T ∩ Iio t = Ioo 0 t by
        ext v; simp only [mem_inter_iff,mem_Ioc,mem_Iio,mem_Ioo]; grind]
  have hr : EqOn (fun v => ∫ t, G (t,v) ∂μ)
      (fun v => ∫ t in v..T, F t v) (Ioc 0 T) := by
    intro v h
    have he : (fun t => G (t,v)) = (Ioi v).indicator (fun t => F t v) := by
      ext t
      simp [G,S,indicator]
    change (∫ t in Ioc 0 T, G (t,v)) = ∫ t in v..T, F t v
    rw [he,setIntegral_indicator measurableSet_Ioi,intervalIntegral.integral_of_le h.2,
      show Ioc 0 T ∩ Ioi v = Ioc v T by
        ext t; simp only [mem_inter_iff,mem_Ioc,mem_Ioi]; grind]
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
  refine ⟨IntegrableOn.congr_fun hi.integral_prod_left hl measurableSet_Ioc,
    IntegrableOn.congr_fun hi.integral_prod_right hr measurableSet_Ioc,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hl,← setIntegral_congr_fun measurableSet_Ioc hr]
  exact integral_integral_swap (f:=fun t v => G (t,v)) hi

theorem triangle_cont {T : ℝ} (ht : 0 ≤ T) {F : Field}
    (hf : ContinuousOn (Function.uncurry F) (triangle T)) :
    ContinuousOn (fun t => ∫ v in (0:ℝ)..t, F t v) (Icc 0 T) := by
  let k := fun t => min (max 0 t) T
  let G := fun t v => F (k t) (min (max 0 v) (k t))
  have hn (t) : 0 ≤ k t := le_min (le_max_left _ _) ht
  have hg : Continuous (Function.uncurry G) :=
    hf.comp_continuous (f:=fun p : ℝ × ℝ => (k p.1,min (max 0 p.2) (k p.1)))
      (by unfold k; fun_prop)
      (fun p => ⟨le_min (le_max_left _ _) (hn p.1),min_le_right _ _,min_le_right _ _⟩)
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) (f:=G) hg continuous_id
  refine hc.continuousOn.congr ?_
  intro t ht'
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht'.1]
  intro v hv
  simp only [G,k,max_eq_right ht'.1,min_eq_left ht'.2,max_eq_right hv.1,min_eq_left hv.2]

end DeGregorio.StrainTime
