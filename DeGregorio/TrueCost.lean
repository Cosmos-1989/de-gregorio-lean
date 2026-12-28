module
public import DeGregorio.FluxTime
public import DeGregorio.RootPrice
public import DeGregorio.MassCoercivity

/-! # A continuous majorant for dissipation along the true solution -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

/-- Twice the negative interior production, offset by one.
Continuity follows from the finite-part identity and the boundary series. -/
def cost (w u : Field) (t : ℝ) :=
  1 + mainTerm (w t) (dx u t) - rate (w t) (u t)

variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem advected : Transport w u 0 T :=
  ⟨h.final.hw,h.final.hu,h.final.pw,h.final.pu,by
    rw [uIcc_of_le h.time]
    exact fun t ht => (h.holds t ht).equation⟩

theorem rate_cont : ContinuousOn (fun t => rate (w t) (u t)) (Icc 0 T) := by
  simpa only [uIcc_of_le h.time] using (advected h).rate_continuous

theorem split_rate {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate (w t) (u t) + cost w u t =
      1 + (mainTerm (w 0) (down u X t) + mainTerm (w 0) (up u X t)) := by
  obtain ⟨_,p⟩ := profile_of_smooth h.profile_initial
  have hi := h.shrink ht
  rw [cost,(true_carried hi).sum hi _ (h.final.pu.space t),split h p]
  ring

theorem cost_cont : ContinuousOn (cost w u) (Icc 0 T) := by
  obtain ⟨_,p⟩ := profile_of_smooth h.profile_initial
  have hh := (((sum_cont p (down_cont h)).add (sum_cont p (up_cont h))).const_add 1)
  refine (hh.continuousOn.sub (rate_cont h)).congr ?_
  intro t ht
  exact eq_sub_of_add_eq' (split_rate h ht)

theorem cost_bounds {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 + (Ray.dissipation (w t)).toReal ≤ 2 * cost w u t ∧ 1 ≤ cost w u t := by
  have hi := h.shrink ht
  obtain ⟨_,p⟩ := profile_of_smooth hi.profile_final
  obtain ⟨_,v⟩ := test_of_smooth hi.profile_final
  have he : dx u t = Line.periodicH (w t) := v.identify
    (h.final.hu.space_smooth.space t).continuous (h.final.pu.space t) hi.final.strain.self_of_nhds
  have hv := (p.dissipative v).2
  rw [← he] at hv
  have hp : 1/4 ≤ π⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le pi_pos (by linarith [pi_lt_four])
  have hn : 0 ≤ (Ray.dissipation (w t)).toReal := ENNReal.toReal_nonneg
  have hh : cost w u t = 1 - 2*interior (w t) (dx u t) 0 := by
    rw [cost,rate]
    change 1 + _ - (2 * interior (w t) (dx u t) 0 + mainTerm (w t) (dx u t)) = _
    ring
  rw [hh]
  constructor <;> linarith only [hv,hn,mul_le_mul_of_nonneg_right hp hn]

omit h in
theorem cubic_constant (m : ℝ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ f : ℝ → ℝ, SmoothDatum f → Fourier.mean f = m →
      Fisher.mass f^3 ≤ G * (1 + (Ray.dissipation f).toReal) := by
  obtain ⟨C,hC,hc⟩ := Ray.cubic_mass |m| (abs_nonneg _)
  refine ⟨1+C,by linarith,fun f hf hm => ?_⟩
  rw [Fourier.mean_integral] at hm
  exact (hc f hf.1.continuous hf.2 (by rw [hm]) (finite_energy hf)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (add_nonneg zero_le_one ENNReal.toReal_nonneg))

theorem spend_bound {G : ℝ} (hG : 1 ≤ G)
    (hc : ∀ f : ℝ → ℝ, SmoothDatum f → Fourier.mean f = Fourier.mean (w 0) →
      Fisher.mass f^3 ≤ G*(1+(Ray.dissipation f).toReal))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    spend (w t) ≤ 2*(G+1)*cost w u t := by
  have hv := h.shrink ht
  have he := (cost_bounds h ht).1
  unfold spend
  linarith only [he,hc _ hv.profile_final hv.mean,
    mul_le_mul_of_nonneg_left he (zero_le_one.trans hG)]

end DeGregorio.Material
