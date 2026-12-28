module
public import DeGregorio.MaskedSlope

/-! # One capped integral for an assigned interval, with coefficient one -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Hardy


namespace Masked
variable {f v : ℝ → ℝ} {B b : ℝ} (h : Masked f v B b)
include h

theorem raw_le (r : ℝ) : raw v r ≤ weight f r :=
  div_le_div_of_nonneg_right (h.upper r) (sq_nonneg r)

theorem raw_nonneg (r : ℝ) : 0 ≤ raw v r :=
  div_nonneg (h.positive r) (sq_nonneg r)

theorem outer_bound :
    IntervalIntegrable (raw v) volume (start f B) b ∧
      (∫ r in start f B..b, raw v r) ≤ (∫ r in (0:ℝ)..b, capped f B r) + 4*|deriv f 0| := by
  obtain ⟨hi,hb⟩ := endpoint h.smooth h.profile h.zero h.size.1 h.start_bound
  have hu : IntervalIntegrable (raw v) volume (start f B) b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.start_bound] at hi ⊢
    refine hi.mono' ?_ (Eventually.of_forall fun r => ?_)
    · exact (h.cont.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
    rw [norm_eq_abs,abs_of_nonneg (h.raw_nonneg r)]
    exact h.raw_le _
  exact ⟨hu,(intervalIntegral.integral_mono_on h.start_bound hu hi (fun r _ => h.raw_le r)).trans hb⟩

theorem bound : moment v ≤ (∫ r in (0:ℝ)..b, capped f B r) + 14*|deriv f 0| := by
  obtain ⟨ht,hs,hq⟩ := h.asymptotics
  rw [ht.at_stop h.size.1 h.size.2 h.outside]
  have hv := h.outer_bound.2
  rcases (start_nonneg f h.profile.pos).eq_or_lt with hz|hz
  · have h₀ : |deriv f 0| = 0 := by
      rw [← start_eq h.profile,← hz,mul_zero]
    have he := le_antisymm (hq.trans h₀.le) hs
    rw [← hz,h₀,mul_zero,add_zero] at hv
    simpa only [partTo,radialPart,raw,h₀,he,zero_mul,sub_zero,mul_zero,add_zero] using hv
  have hu := ht.upper hz.le
  have hl : log (start f B) ≤ 8 :=
    (log_le_sub_one_of_pos hz).trans (by linarith only [h.start_bound,h.size.2,pi_lt_four])
  have hh := (mul_le_mul_of_nonneg_left hl hs).trans
    (mul_le_mul_of_nonneg_right hq (by norm_num))
  rw [ht.at_split hz h.start_bound]
  linarith only [hu,hv,hh,start_eq h.profile]


end Masked
end DeGregorio.Local
