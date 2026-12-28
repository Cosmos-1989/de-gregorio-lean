module
public import DeGregorio.ArmPart

/-! # An exact formula for the finite part at any positive splitting radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher


variable {v : ℝ → ℝ} {a b s C : ℝ}

theorem raw_int (hv : Continuous v) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (raw v) volume a b :=
  (hv.continuousOn.div (by fun_prop : ContinuousOn (fun x : ℝ => x^2) (Icc a b))
    (fun _ h => pow_ne_zero 2 (ha.trans_le h.1).ne')).intervalIntegrable_of_Icc hab

namespace Tip
variable (h : Tip v C)
include h

theorem strip (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, raw v r) = (∫ r in a..b, radialPart v r) + slope v*(log b-log a) := by
  obtain ⟨hi,he⟩ := pole_left ha (ha.trans_le hab) (slope v)
  simp only [sub_zero] at he hi
  rw [← he,← intervalIntegral.integral_add (h.integrable ha.le hab) hi]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hab] at hr
  have hp := ha.trans_le hr.1
  change raw v r = radialPart v r + slope v / r
  rw [radialPart,raw]
  field_simp
  ring

theorem at_split (ha : 0 < a) (hab : a ≤ b) :
    partTo v b = partTo v a + ∫ r in a..b, raw v r := by
  rw [partTo,partTo,h.strip ha hab,
    ← intervalIntegral.integral_add_adjacent_intervals (h.integrable le_rfl ha.le)
      (h.integrable ha.le hab)]
  ring

theorem at_stop (ha : 0 < a) (hu : a ≤ 2*π) (hz : ∀ r, a ≤ r → v r = 0) :
    moment v = partTo v a := by
  rw [moment,h.at_split ha hu]
  have he : (∫ r in a..2*π, raw v r) = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [raw,hz r hr.1.le,zero_div]; rfl
  rw [he,add_zero]

theorem cutoff_eq (ha : 0 < a) (hb : a ≤ 2*π) :
    cutoff v a = (∫ r in a..2*π, radialPart v r) + slope v*log (2*π) := by
  rw [cutoff,h.strip ha hb,one_div,log_inv]
  ring

theorem cutoff_limit :
    Tendsto (cutoff v) (𝓝[>] (0:ℝ)) (𝓝 (moment v)) := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc (0:ℝ) (2*π) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds two_pi_pos)]
      with a ha hb
    exact ⟨ha,hb⟩
  have hi := trim_limit (h.integrable le_rfl two_pi_pos.le)
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) tendsto_const_nhds
    (he.mono fun a ha => by
      rw [uIcc_of_le two_pi_pos.le]
      exact ⟨Ioc_subset_Icc_self ha,right_mem_Icc.mpr two_pi_pos.le⟩)
  exact (hi.add_const (slope v*log (2*π))).congr' (he.mono fun a ha =>
    (h.cutoff_eq ha.1 ha.2).symm)

end Tip
end DeGregorio.Local
