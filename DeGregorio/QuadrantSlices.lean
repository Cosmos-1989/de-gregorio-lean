module
public import DeGregorio.CenterTail

/-! # Disintegrating the quadrant by total separation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Ray


def slice (F : ℝ × ℝ → ℝ) (d : ℝ) :=
  ∫ r in Ioo (0:ℝ) d, F (r,d-r)

theorem slices {F : ℝ × ℝ → ℝ} (hf : Integrable F quadrant) :
    Integrable (slice F) ray ∧ (∫ d, slice F d ∂ray) = ∫ p, F p ∂quadrant := by
  let S := {p : ℝ × ℝ | p.1 < p.2}
  have hs : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
  let g := fun p : ℝ × ℝ => F (p.1,p.2-p.1)
  let H := S.indicator g
  let D := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  let a := fun p : ℝ × ℝ => (p.1,p.1+p.2)
  have hp : MeasurePreserving a plane plane := measurePreserving_prod_add _ _
  have he : MeasurableEmbedding a := (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding
  have hv : a ⁻¹' (D ∩ S) = D := by
    ext p
    simp only [a,D,S,mem_preimage,mem_inter_iff,mem_prod,mem_Ioi,mem_ofPred_eq]
    constructor
    · exact fun h => ⟨h.1.1,by linarith [h.2]⟩
    exact fun h => ⟨⟨h.1,add_pos h.1 h.2⟩,lt_add_of_pos_right _ h.2⟩
  have hm : quadrant = plane.restrict D := Measure.prod_restrict _ _
  rw [hm] at hf
  have hi : Integrable H quadrant := by
    rw [hm]
    change IntegrableOn (S.indicator g) D plane
    rw [integrableOn_indicator_iff hs.nullMeasurableSet,inter_comm,
      ← hp.integrableOn_comp_preimage he,hv]
    simp only [Function.comp_def,g,a,add_sub_cancel_left,IntegrableOn]
    exact hf
  have ht (d : ℝ) : (∫ r, H (r,d) ∂ray) = slice F d := by
    have he' : (fun r => H (r,d)) = (Iio d).indicator (fun r => F (r,d-r)) := by
      ext r
      simp [H,g,S,indicator]
    rw [he',ray,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
    rfl
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall ht),?_⟩
  simp_rw [← ht]
  rw [← integral_prod_symm _ hi]
  change (∫ p, H p ∂quadrant) = ∫ p, F p ∂quadrant
  rw [hm]
  change (∫ p in D, S.indicator g p ∂plane) = _
  rw [setIntegral_indicator hs,← hp.setIntegral_preimage_emb he g (D ∩ S),hv]
  simp only [g,a,add_sub_cancel_left]

end DeGregorio.Crossing
