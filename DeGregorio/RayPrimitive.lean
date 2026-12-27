module
public import DeGregorio.TwoWindows
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrating either nonsingular tail of the logarithmic kernel
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def primitive (x : ℝ) := (2*sinh (x/2))⁻¹

theorem kernel_even (x : ℝ) : k (-x) = k x := by
  rw [k,k,neg_div,cosh_neg,sinh_neg,neg_sq]

theorem primitive_odd (x : ℝ) : primitive (-x) = -primitive x := by
  rw [primitive,primitive,neg_div,sinh_neg,mul_neg,inv_neg]

theorem primitive_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt primitive (-k x) x := by
  have hs := sinh_ne_zero.mpr (div_ne_zero hx (by norm_num : (2:ℝ) ≠ 0))
  refine ((((hasDerivAt_id' x).div_const 2).sinh.const_mul 2).fun_inv
    (mul_ne_zero (by norm_num) hs)).congr_deriv ?_
  unfold k
  ring

theorem primitive_top : Tendsto primitive atTop (𝓝 0) := by
  have hs : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  exact tendsto_inv_atTop_zero.comp ((hs.comp (tendsto_id.atTop_div_const
    (by norm_num : 0 < (2:ℝ)))).const_mul_atTop (by norm_num : 0 < (2:ℝ)))

theorem right_tail {t b : ℝ} (h : t < b) :
    IntegrableOn (fun v => k (t-v)) (Ioi b) ∧
      (∫ v in Ioi b, k (t-v)) = primitive (b-t) := by
  have hd (v : ℝ) (hv : v ∈ Ici b) :
      HasDerivAt (fun s => -primitive (s-t)) (k (t-v)) v := by
    have he := (primitive_deriv (sub_pos.mpr (h.trans_le hv)).ne').comp v
      ((hasDerivAt_id' v).sub_const t)
    refine he.neg.congr_deriv ?_
    rw [mul_one,neg_neg,← kernel_even,neg_sub]
  have ht : Tendsto (fun v : ℝ => v-t) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-t) tendsto_id
  have hl := (primitive_top.comp ht).neg
  rw [neg_zero] at hl
  have hn (v : ℝ) (_ : v ∈ Ioi b) := k_nonneg (t-v)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl,
    (integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl).trans (by simp)⟩

theorem left_tail {t b : ℝ} (h : b < t) :
    IntegrableOn (fun v => k (t-v)) (Iio b) ∧
      (∫ v in Iio b, k (t-v)) = primitive (t-b) := by
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hs : (Neg.neg : ℝ → ℝ) ⁻¹' Iio b = Ioi (-b) := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_Ioi]
    constructor <;> intro h' <;> linarith
  have hh := right_tail (neg_lt_neg h)
  have hk (v : ℝ) : k (t - -v) = k (-t-v) := by
    rw [← kernel_even (t - -v), neg_sub]
    congr 1
    ring
  constructor
  · rw [← hm.integrableOn_comp_preimage he, hs]
    simp only [Function.comp_def,hk]
    exact hh.1
  rw [← hm.setIntegral_preimage_emb he, hs]
  simp only [hk]
  rw [hh.2]
  congr 1
  ring

end DeGregorio.Ray
