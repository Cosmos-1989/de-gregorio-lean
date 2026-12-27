module
public import DeGregorio.RiccatiIntegrals
public import DeGregorio.TriangleIntegral

/-! # A logarithmic antiderivative for the pressure-weighted strain kernel -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

def span (Q : ℝ → ℝ) (t v : ℝ) := (Q t)⁻¹ + (t-v)
def price (m T R : ℝ) := log (1+T) + log R + overhead m*T

namespace Curve
variable {Q P : ℝ → ℝ} {m T : ℝ} (h : Curve Q P m T)
include h

theorem span_pos {t v : ℝ} (ht : t ∈ Icc 0 T) (hv : v ≤ t) : 0 < span Q t v :=
  add_pos_of_pos_of_nonneg (h.inv_range ht).1 (sub_nonneg.mpr hv)

theorem span_cont : ContinuousOn (Function.uncurry (span Q)) (triangle T) := by
  have hc := h.continuous.inv₀ (fun _ ht => (h.positive _ ht).ne')
  exact (hc.comp continuous_fst.continuousOn (fun p (hp : p ∈ triangle T) => ⟨hp.1.trans hp.2.1,hp.2.2⟩)).add
    (continuous_fst.sub continuous_snd).continuousOn

theorem span_deriv {v t : ℝ} (ht : t ∈ Icc 0 T) (hv : v ≤ t) :
    ∃ d, HasDerivAt (fun s => log (span Q s v)) d t ∧
      second Q P t / span Q t v ≤ d + overhead m := by
  have hp := h.positive t ht
  have hh := h.span_pos ht hv
  refine ⟨_,((h.inv_law ht).fun_add ((hasDerivAt_id' t).sub_const v)).log hh.ne',?_⟩
  change _ ≤ ((P t-m^2/2)/Q t^2-1/2+1)/span Q t v + _
  rw [div_le_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne']
  have he : (1+m^2/2)/Q t^2 ≤ overhead m * span Q t v := by
    calc
      _ ≤ overhead m * (Q t)⁻¹ := by
        unfold overhead
        field_simp
        nlinarith [h.active t ht,mul_le_mul_of_nonneg_left (h.active t ht) (sq_nonneg m)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sub_nonneg.mpr hv))
        (overhead_pos m).le
  unfold second
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem integrated_kernel {v R : ℝ} (hv : v ∈ Icc 0 T) (hr : Q v ≤ R) :
    (∫ t in v..T, second Q P t / span Q t v) ≤ price m T R := by
  have hc : ContinuousOn (fun t => span Q t v) (Icc v T) :=
    h.span_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨hv.1, ht.1,ht.2⟩)
  have hs := Icc_subset_Icc_left (b:=T) hv.1
  have hi := integral_price hv.2 (f:=fun t => second Q P t / span Q t v) (g:=fun t => log (span Q t v))
    (c:=fun _ => overhead m)
    ((h.second_cont.mono hs).div hc (fun _ ht => (h.span_pos (hs ht) ht.1).ne'))
    continuousOn_const (fun _ ht => h.span_deriv (hs ht) ht.1)
  have hh := right_mem_Icc.mpr h.time
  have hu := log_le_log (h.span_pos hh hv.2) (show span Q T v ≤ 1+T by
    unfold span; linarith only [(h.inv_range hh).2,hv.1])
  rw [show span Q v v = (Q v)⁻¹ by simp [span],log_inv,
    intervalIntegral.integral_const,smul_eq_mul] at hi
  dsimp only [price]
  linarith only [hi,hu,log_le_log (h.positive v hv) hr,mul_nonneg (overhead_pos m).le hv.1]

end Curve
end DeGregorio.StrainTime
