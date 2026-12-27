module
public import DeGregorio.StrainAverage

/-! # All past averages longer than the strain scale are controlled -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

namespace Curve
variable {V : ℝ → ℝ}
variable {Q P : ℝ → ℝ} {m T : ℝ} (h : Curve Q P m T)
include h

theorem fixed_cont (hv : ContinuousOn V (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ContinuousOn (fun v => V v / span Q s v) (Icc 0 s) :=
  (h.integrand hv).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hv => ⟨hv.1,hv.2,hs.2⟩)

theorem lookback (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    {s : ℝ} (hs : s ∈ Icc 0 T) {l : ℝ} (hl : (Q s)⁻¹ ≤ l) :
    (∫ v in max 0 (s-l)..s, V v) / l ≤ 2 * past Q V s := by
  have hp := (h.inv_range hs).1.trans_le hl
  have ha : max 0 (s-l) ≤ s := max_le hs.1 (sub_le_self _ hp.le)
  have hd := h.fixed_cont hv hs
  have hu : (∫ v in max 0 (s-l)..s, V v / span Q s v) ≤ past Q V s := by
    apply intervalIntegral.integral_mono_interval (le_max_left _ _) ha le_rfl _
      (hd.intervalIntegrable_of_Icc hs.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v h'
    exact div_nonneg (hn v (Icc_subset_Icc_right hs.2 (Ioc_subset_Icc_self h'))) (h.span_pos hs h'.2).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num))
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_const_mul]
  have sub : Icc (max 0 (s-l)) s ⊆ Icc 0 s := Icc_subset_Icc_left (le_max_left _ _)
  have sub' := sub.trans (Icc_subset_Icc_right hs.2)
  refine intervalIntegral.integral_mono_on ha (((hv.mono sub').intervalIntegrable_of_Icc ha).div_const _)
    (((hd.mono sub).intervalIntegrable_of_Icc ha).const_mul _) ?_
  intro t ht
  have hb : s-t ≤ l := by linarith only [(le_max_right 0 (s-l)).trans ht.1]
  have hh := h.span_pos hs ht.2
  rw [← mul_div_assoc,div_le_div_iff₀ hp hh]
  calc
    _ ≤ V t * (2*l) := mul_le_mul_of_nonneg_left (by unfold span; linarith only [hl,hb])
      (hn t (sub' ht))
    _ = _ := by ring

end Curve
end DeGregorio.StrainTime
