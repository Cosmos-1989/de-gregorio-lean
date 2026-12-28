module
public import DeGregorio.ExteriorDensity
public import DeGregorio.HardyTurns
public import DeGregorio.WeightedMass

/-! # A product bound for the distant periodic copies -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment Fisher


def quotientCut (v : ℝ → ℝ) :=
  (Ioc (0:ℝ) (8*π)).indicator (fun r => v r/r)

def weightCut (f : ℝ → ℝ) := (Ioi π).indicator (Hardy.weight f)

def tailCap (v f : ℝ → ℝ) (q : ℝ × ℝ) :=
  quotientCut v q.1 * weightCut f q.2

variable {v f : ℝ → ℝ} {R B : ℝ}

theorem quotient_cut (hv : Scale.Density v R B) :
    Integrable (quotientCut v) ray ∧ (∫ r, quotientCut v r ∂ray) ≤ 3*B*√(8*π) := by
  have hi := (hv.quotient_int (8*π)).mono_set Ioc_subset_Icc_self
  refine ⟨((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn,?_⟩
  rw [ray,quotientCut,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by positivity)]
  exact hv.quotient_second (by positivity)

theorem weight_cut (hf : SmoothDatum f) :
    Integrable (weightCut f) ray ∧ (∫ t, weightCut f t ∂ray) ≤ mass f := by
  refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr
    (Hardy.weight_int hf pi_pos)).integrableOn,?_⟩
  rw [ray,weightCut,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi pi_pos.le)]
  exact Hardy.tail hf

theorem weight_cut_nn (f : ℝ → ℝ) (s : ℝ) : 0 ≤ weightCut f s :=
  indicator_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (sq_nonneg _)) _

theorem tail_nn (hv : Scale.Density v R B) (f : ℝ → ℝ) (q : ℝ × ℝ) :
    0 ≤ tailCap v f q :=
  mul_nonneg (indicator_nonneg (fun t (ht : t ∈ Ioc (0:ℝ) (8*π)) => div_nonneg (hv.pos t ht.1) ht.1.le) _)
    (weight_cut_nn _ _)

theorem tail_integral (hv : Scale.Density v R B) (hf : SmoothDatum f) :
    Integrable (tailCap v f) quadrant ∧
      (∫ q, tailCap v f q ∂quadrant) ≤ 3*B*√(8*π)*mass f := by
  obtain ⟨hi,he⟩ := quotient_cut hv
  obtain ⟨hj,hh⟩ := weight_cut hf
  refine ⟨hi.mul_prod hj,?_⟩
  unfold tailCap
  rw [integral_prod_mul (quotientCut v) (weightCut f)]
  exact mul_le_mul he hh (integral_nonneg (weight_cut_nn _))
    (mul_nonneg (mul_nonneg (by norm_num) hv.B_nonneg) (sqrt_nonneg _))

end DeGregorio.Local
