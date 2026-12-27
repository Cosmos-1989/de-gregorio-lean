module
public import DeGregorio.StrainKernel

/-! # A continuous alternative to division into strain bands -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

def past (Q V : ℝ → ℝ) (t : ℝ) := ∫ v in (0:ℝ)..t, V v / span Q t v
def history (Q V : ℝ → ℝ) (t : ℝ) := 1 + past Q V t

namespace Curve
variable {V : ℝ → ℝ} {R : ℝ}
variable {Q P : ℝ → ℝ} {m T : ℝ} (h : Curve Q P m T)
include h

theorem integrand (hv : ContinuousOn V (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ => V p.2 / span Q p.1 p.2) (triangle T) :=
  (hv.comp continuous_snd.continuousOn (fun p (ht : p ∈ triangle T) => ⟨ht.1,ht.2.1.trans ht.2.2⟩)).div
    h.span_cont (fun _ ht => (h.span_pos ⟨ht.1.trans ht.2.1,ht.2.2⟩ ht.2.1).ne')

theorem history_cont (hv : ContinuousOn V (Icc 0 T)) :
    ContinuousOn (history Q V) (Icc 0 T) :=
  continuousOn_const.add (triangle_cont h.time (F:=fun t v => V v / span Q t v) (h.integrand hv))

theorem history_ge (hn : ∀ v ∈ Icc 0 T, 0 ≤ V v) (t : ℝ) (ht : t ∈ Icc 0 T) :
    1 ≤ history Q V t := by
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 ?_)
  exact fun v hv => div_nonneg (hn v (Icc_subset_Icc_right ht.2 hv)) (h.span_pos ht hv.2).le

theorem past_integral (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ v ∈ Icc 0 T, 0 ≤ V v)
    (hr : ∀ v ∈ Icc 0 T, Q v ≤ R) :
    (∫ t in (0:ℝ)..T, second Q P t * past Q V t) ≤ price m T R * ∫ v in (0:ℝ)..T, V v := by
  let F := fun t v => second Q P t * (V v / span Q t v)
  have hf : ContinuousOn (Function.uncurry F) (triangle T) :=
    (h.second_cont.comp continuous_fst.continuousOn (fun p (ht : p ∈ triangle T) =>
      ⟨ht.1.trans ht.2.1,ht.2.2⟩)).mul (h.integrand hv)
  obtain ⟨_,hi,he⟩ := triangle_swap h.time hf
  have hl (t : ℝ) : second Q P t * past Q V t = ∫ v in (0:ℝ)..t, F t v :=
    (intervalIntegral.integral_const_mul _ _).symm
  simp_rw [hl]
  rw [he,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h.time hi
    ((hv.intervalIntegrable_of_Icc h.time).const_mul _) ?_
  intro v hx
  have ht (t) : F t v = V v * (second Q P t / span Q t v) := by unfold F; ring
  simp_rw [ht]
  rw [intervalIntegral.integral_const_mul,mul_comm (price _ _ _)]
  exact mul_le_mul_of_nonneg_left (h.integrated_kernel hx (hr _ hx)) (hn _ hx)

theorem weighted_history (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ v ∈ Icc 0 T, 0 ≤ V v)
    (hr : ∀ v ∈ Icc 0 T, Q v ≤ R) :
    (∫ t in (0:ℝ)..T, second Q P t * history Q V t) ≤ 1 + overhead m*T +
      price m T R * ∫ v in (0:ℝ)..T, V v := by
  have hi : IntervalIntegrable (fun t => second Q P t * past Q V t) volume 0 T :=
    (h.second_cont.mul (triangle_cont h.time (F:=fun t v => V v / span Q t v)
      (h.integrand hv))).intervalIntegrable_of_Icc h.time
  simp only [history,mul_add,mul_one,intervalIntegral.integral_add
    (h.second_cont.intervalIntegrable_of_Icc h.time) hi]
  exact add_le_add h.second_integral (h.past_integral hv hn hr)

end Curve
end DeGregorio.StrainTime
