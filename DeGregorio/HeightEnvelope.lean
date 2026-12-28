module
public import DeGregorio.HeightRate

/-! # The same envelope controls the whole spatial strain -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher


def envelope (w u : Field) (s : ℝ) := 1+supNorm (w s)+supNorm (dx u s)

variable {w u X : Field} {t z R S T K₀ K₁ U : ℝ}

theorem envelope_cost (h : EvolvesAt w u t) (g : LevelBounds (w t) z S K₀ K₁)
    (hr : 1 ≤ R) (he : level (w t) z K₀ K₁ ≤ R) :
    envelope w u t ≤ heightRate R S*integrand R w t := by
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have hv := g.data.strain_bound h.u_data.derivative.1.continuous h.u_data.derivative.2
    h.hilbert hr (g.available.trans he)
  have hm : supNorm (dx u t) ≤ 36*(1+supNorm (w t))*L R := by
    refine csSup_le ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr two_pi_pos.le)⟩ ?_
    rintro _ ⟨x,_,rfl⟩
    exact hv x
  have hn := sup_nonneg h.w_data
  have hb := le_mul_of_one_le_left (show 0 ≤ 1+supNorm (w t) by positivity) hl
  have hu := mul_le_mul_of_nonneg_left (height_budget g hr he) (zero_le_one.trans hl)
  unfold envelope heightRate integrand
  linarith only [hm,hb,hu,hn]

theorem integrated_envelope (h : RegularFlow w u X T) (hr : 1 ≤ R)
    (c : ℝ → ℝ) (g : ∀ t ∈ Icc 0 T, LevelBounds (w t) (c t) S K₀ K₁)
    (he : ∀ t ∈ Icc 0 T, level (w t) (c t) K₀ K₁ ≤ R) :
    (∫ t in (0:ℝ)..T, envelope w u t) ≤
      heightRate R S*(T + (∫ t in (0:ℝ)..T, mass (w t)^3)/R^(2/5:ℝ)) := by
  have hc : Continuous (fun t => mass (w t)^3) := (mass_cont h.final.hw).pow 3
  have hi : Continuous (integrand R w) := continuous_const.add (hc.div_const _)
  have ha : Continuous (envelope w u) :=
    (continuous_const.add (continuous_supNorm h.final.hw)).add
      (continuous_supNorm h.final.hu.space_smooth)
  have hb := intervalIntegral.integral_mono_on h.time (ha.intervalIntegrable (μ:=volume) _ _)
    ((hi.intervalIntegrable _ _).const_mul (heightRate R S)) (fun s hs =>
      envelope_cost (h.holds s hs).toEvolvesAt (g s hs) hr (he s hs))
  rw [intervalIntegral.integral_const_mul] at hb
  unfold integrand at hb
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hc.intervalIntegrable _ _).div_const _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,intervalIntegral.integral_div] at hb
  exact hb

theorem log_le_height {f : ℝ → ℝ} (hk : exp 1 ≤ K₀) :
    log (K₀+norm3 f) ≤ log (K₀+1) + Sobolev.height f := by
  have hp := (exp_pos _).trans_le hk
  have hh := Sobolev.square_nonneg f
  have hn := norm3_nonneg f
  rw [Sobolev.height,← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by
    nlinarith only [Sobolev.norm_sq f,sq_nonneg (norm3 f-1),mul_nonneg hp.le hh,hh])

end DeGregorio.Material
