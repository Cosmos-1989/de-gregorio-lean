module
public import DeGregorio.RayTransport

/-! # Change in the one-sided finite part under transport -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher


namespace Reparam
variable {v f φ J : ℝ → ℝ} {r a : ℝ} (h : Reparam v f φ J)
include h

theorem packet_int (ha : 0 < a) (hb : a ≤ 2*π) :
    IntervalIntegrable (packet v φ J) volume a (2*π) := by
  obtain ⟨_,hl⟩ := h.left
  apply ContinuousOn.intervalIntegrable_of_Icc hb
  unfold packet
  exact (hl.cont.continuousOn (s:=Icc a (2*π))).mul ((h.jac.continuousOn.div h.cont.continuousOn
    (fun r (hr : r ∈ Icc a (2*π)) => (h.width (ha.trans_le hr.1)).ne')).pow 2)

theorem trim (ha : 0 < a) (hb : a ≤ 2*π) :
    (∫ x in a..2*π, change v φ J x) =
      cutoff f (φ a) - cutoff v a - slope v*log (φ a/a) := by
  obtain ⟨_,hl⟩ := h.left
  unfold change
  rw [intervalIntegral.integral_sub (h.packet_int ha hb) (raw_int hl.cont ha hb),
    show packet v φ J = fun r => raw f (φ r)*J r from funext h.packet_eq,h.substitute,
    cutoff,cutoff,h.slope_eq,log_div (h.width ha).ne' ha.ne',one_div,one_div,log_inv,log_inv]
  ring

theorem increment (hi : IntegrableOn (change v φ J) (Ioc 0 (2*π))) :
    moment f = moment v + slope v*log (J 0) + ∫ r in Ioc 0 (2*π), change v φ J r := by
  obtain ⟨_,hl⟩ := h.left
  obtain ⟨_,hr⟩ := h.right
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc (0:ℝ) (2*π) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds two_pi_pos)]
      with a ha hb
    exact ⟨ha,hb⟩
  have hv := trim_limit ((intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mpr hi)
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) tendsto_const_nhds
    (he.mono fun a ha => by
      rw [uIcc_of_le two_pi_pos.le]
      exact ⟨Ioc_subset_Icc_self ha,right_mem_Icc.mpr two_pi_pos.le⟩)
  have hu := ((hr.cutoff_limit.comp h.small).sub hl.cutoff_limit).sub
    ((h.ratio.log (h.pos 0).ne').const_mul (slope v))
  have hlim := tendsto_nhds_unique hv (hu.congr' (he.mono fun _ ha => (h.trim ha.1 ha.2).symm))
  rw [intervalIntegral.integral_of_le two_pi_pos.le] at hlim
  linarith only [hlim]

end Reparam
end DeGregorio.Local
