module
public import DeGregorio.HeightDensity

/-! # The logarithmic height under a running bound -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher Sobolev


variable {w u X : Field} {t z R S T K₀ K₁ : ℝ}

def heightRate (R S : ℝ) := 2232*L R*growth S*smallHeight R

theorem height_step (h : EvolvesAt w u t) (g : LevelBounds (w t) z S K₀ K₁)
    (hr : 1 ≤ R) (he : level (w t) z K₀ K₁ ≤ R) :
    ∃ d, HasDerivAt (fun s => height (w s)) d t ∧
      |d| ≤ heightRate R S*integrand R w t := by
  let M := 36*(1+supNorm (w t))*L R
  have hn := sup_nonneg h.w_data
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have hm : supNorm (w t) ≤ M := by
    unfold M
    linarith only [hn,le_mul_of_one_le_right (show 0 ≤ 36*(1+supNorm (w t)) by positivity) hl]
  have hv := g.data.strain_bound h.u_data.derivative.1.continuous h.u_data.derivative.2
    h.hilbert hr (g.available.trans he)
  have h₀ := pairing_bound h.u_data h.w_data h.hilbert
    (fun x _ => (supNorm_bound h.w_data.1.continuous h.w_data.2 x).trans hm) (fun x _ => hv x)
  have hd : dt w t = Fourier.rhs (u t) (w t) :=
    funext fun x => eq_sub_of_add_eq (h.equation x)
  rw [← hd] at h₀
  have hp := hn.trans hm
  obtain ⟨d,h₁,h₂⟩ := logarithmic h.hw (by positivity) h₀
  refine ⟨d,h₁,h₂.trans ?_⟩
  have he' := mul_le_mul_of_nonneg_left (height_budget g hr he) (zero_le_one.trans hl)
  unfold M heightRate integrand
  linarith only [he']

theorem growth_height (h : RegularFlow w u X T) (hr : 1 ≤ R)
    (c : ℝ → ℝ) (g : ∀ t ∈ Icc 0 T, LevelBounds (w t) (c t) S K₀ K₁)
    (he : ∀ t ∈ Icc 0 T, level (w t) (c t) K₀ K₁ ≤ R) :
    height (w T) ≤ height (w 0) +
      heightRate R S*(T + (∫ t in (0:ℝ)..T, mass (w t)^3)/R^(2/5:ℝ)) := by
  have hc : Continuous (fun t => mass (w t)^3) := (mass_cont h.final.hw).pow 3
  have hi : Continuous (integrand R w) := continuous_const.add (hc.div_const _)
  have hb := integral_le_boundary h.time (f:=fun t => -(heightRate R S*integrand R w t))
    (g:=fun t => -height (w t)) ((continuous_const.mul hi).neg.continuousOn) (by
      intro t ht
      obtain ⟨d,hd,hu⟩ := height_step (h.holds t ht).toEvolvesAt (g t ht) hr (he t ht)
      exact ⟨_,hd.fun_neg,neg_le_neg ((le_abs_self d).trans hu)⟩)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hb
  unfold integrand at hb
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hc.intervalIntegrable _ _).div_const _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,intervalIntegral.integral_div] at hb
  linarith only [hb]

end DeGregorio.Material
