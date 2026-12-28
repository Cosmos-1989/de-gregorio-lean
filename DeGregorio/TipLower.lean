module
public import DeGregorio.TipKernel
public import DeGregorio.TipFamily
public import DeGregorio.HardyRay

/-! # Lower semicontinuity of the finite part across a countable collection of tips -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux

namespace Profile
variable {f : ℝ → ℝ} {B η ε : ℝ} (p : Profile f B)
include p

theorem ordered_tail (hη : 0 < η) :
    IntegrableOn (fun r => mass f r/r^4) (Ioi η) :=
  fourth_tail hη (mass_cont p.diff.continuous)
    (mass_bound (supNorm_bound p.diff.continuous p.periodic))

theorem ordered_split (hη : 0 < η) (he : η ≤ ε) :
    IntervalIntegrable (fun r => mass f r/r^4) volume η ε ∧
    ordered f η = (∫ r in η..ε, mass f r/r^4) + ordered f ε := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le he).mpr
    ((p.ordered_tail hη).mono_set Ioc_subset_Ioi_self)
  rw [p.ordered_eq hη,p.ordered_eq (hη.trans_le he)]
  exact ⟨hi,(Hardy.join_Ioi he hi (p.ordered_tail (hη.trans_le he))).2⟩

end Profile

namespace Tips
variable {f z s ρ g : ℝ → ℝ} {B ε η : ℝ} (h : Tips f z s ρ ε)
include h

/-- The logarithm of the cutoff appears with the exact initial
weight, even for radii below the current cutoff. -/
theorem finite_lower (p : Profile f B) (hη : 0 < η) (he : η ≤ ε) (hp : ε ≤ 2*π)
    (hg : ∀ a, g a ≤ s a ^ 2 / 6 * (log (ρ a) - 2)) (S : Finset ℝ) :
    (∑ a ∈ S, (g a + (s a^2/6)*log (1/η))) ≤ ordered f η - ordered f ε := by
  obtain ⟨hi,hv⟩ := p.ordered_split hη he
  rw [hv,add_sub_cancel_right]
  let F := fun a r => (s a ^ 2/6)*(ramp (ρ a) r/r)
  have hc (a) : IntervalIntegrable (F a) volume η ε :=
    (ramp_int hη he (ρ a)).const_mul _
  have hs : ContinuousOn (fun r => ∑ a ∈ S, F a r) (Icc η ε) := by
    apply continuousOn_finsetSum
    intro a _
    exact continuousOn_const.mul ((show Continuous (ramp (ρ a)) by
      unfold ramp; fun_prop).continuousOn.div continuousOn_id
        (fun r hr => (hη.trans_le hr.1).ne'))
  have hh := intervalIntegral.integral_mono_on he
    (hs.intervalIntegrable_of_Icc he) hi
    (fun r hr => h.lower S (hη.trans_le hr.1) (hr.2.trans hp))
  rw [intervalIntegral.integral_finsetSum (f := F) (fun a _ => hc a)] at hh
  refine le_trans (Finset.sum_le_sum (fun a _ => ?_)) hh
  unfold F
  rw [intervalIntegral.integral_const_mul]
  rcases (h.positive a).eq_or_lt with ha|ha
  · have hh := hg a
    simpa [← ha] using hh
  have he' := ramp_integral hη he (h.point a ha).length (h.small a ha)
  linarith only [hg a,mul_le_mul_of_nonneg_left he' (show 0 ≤ s a^2/6 by positivity)]

theorem energy_lower (p : Profile f B) (he : 0 < ε) (hp : ε ≤ 2*π)
    (hs : Summable (fun a => s a ^ 2)) (hc : logCoeff f = (∑' a, s a ^ 2)/6)
    (hi : Summable g) (hg : ∀ a, g a ≤ s a ^ 2 / 6 * (log (ρ a) - 2)) :
    (∑' a, g a) + ordered f ε ≤ energy f := by
  apply ge_of_tendsto p.energy_limit
  filter_upwards [Ioc_mem_nhdsGT he] with η hη
  have hh := (hi.add ((hs.div_const 6).mul_right (log (1/η)))).tsum_le_of_sum_le
    (h.finite_lower p hη.1 hη.2 hp hg)
  rw [hi.tsum_add ((hs.div_const 6).mul_right (log (1/η))),tsum_mul_right,tsum_div_const] at hh
  rw [hc]
  linarith only [hh]

end Tips
end DeGregorio.Flux
