module
public import DeGregorio.SpeedCost

/-! # A single lookback integral for the improved modulus -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material StrainTime Flow


variable {Q P V : ℝ → ℝ} {m T R : ℝ} (h : Curve Q P m T)

def load (Q V : ℝ → ℝ) (T t : ℝ) :=
  1/span Q T t + (V t/span Q T t)/history Q V T

include h

theorem span_charge (ht : T ≤ 1) (hr : 1 ≤ R) (hq : Q T ≤ 48*R) :
    (∫ t in (0:ℝ)..T, 1/span Q T t) ≤ 49*L R := by
  have hf := right_mem_Icc.mpr h.time
  have hp := h.positive T hf
  have hc : ContinuousOn (fun t => 1/span Q T t) (Icc 0 T) :=
    h.fixed_cont (V:=fun _ => 1) continuousOn_const hf
  have hv := integral_le_boundary h.time (g := fun t => -log (span Q T t)) hc (by
    intro t hs
    have hd : HasDerivAt (span Q T) (-1) t :=
      ((hasDerivAt_id' t).const_sub T).const_add _
    refine ⟨_,(hd.log (h.span_pos hf hs.2).ne').neg,?_⟩
    rw [neg_div,neg_neg])
  rw [show span Q T T = (Q T)⁻¹ by simp [span],log_inv,neg_neg,sub_neg_eq_add] at hv
  have ha := log_le_log hp hq
  have hR := zero_lt_one.trans_le hr
  rw [log_mul (by norm_num) hR.ne'] at ha
  have hh : span Q T 0 ≤ 2 := by
    unfold span
    linarith only [(h.inv_range hf).2,ht]
  unfold L
  linarith only [hv,ha,log_nonneg hr,hh,log_le_sub_one_of_pos (h.span_pos hf h.time),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48)]

theorem load_cont (hv : ContinuousOn V (Icc 0 T)) :
    ContinuousOn (load Q V T) (Icc 0 T) := by
  have hf := right_mem_Icc.mpr h.time
  exact (h.fixed_cont (V:=fun _ => 1) continuousOn_const hf).add
    ((h.fixed_cont hv hf).div_const _)

theorem load_sum (ht : T ≤ 1) (hr : 1 ≤ R) (hq : Q T ≤ 48*R)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t) :
    (∫ t in (0:ℝ)..T, load Q V T t) ≤ 50*L R := by
  have hf := right_mem_Icc.mpr h.time
  have hh := h.history_ge hn T hf
  have hi := (h.fixed_cont (V:=fun _ => 1) continuousOn_const hf).intervalIntegrable_of_Icc
    (μ:=volume) h.time
  have hj := ((h.fixed_cont hv hf).div_const (history Q V T)).intervalIntegrable_of_Icc
    (μ:=volume) h.time
  have he : past Q V T / history Q V T ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hh),one_mul]
    exact le_add_of_nonneg_left zero_le_one
  unfold load
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_div]
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  unfold past at he
  linarith only [he,hl,span_charge h ht hr hq]

end DeGregorio.Boost
