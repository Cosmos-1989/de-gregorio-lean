module
public import DeGregorio.TubeWindow

/-! # A quantitative lower bound for a ray of the ordered dissipation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

theorem ray_test {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, 0 ≤ f t) {a l m : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hm : 0 ≤ m) (h : m ≤ mass (2*l) f)
    (hz : ∀ t ∈ Icc (0:ℝ) a, f t = 0) {n : ℕ} (hn : log (2*l)+1-log a ≤ (n:ℝ)) :
    ENNReal.ofReal ((m / price n l)^2) ≤ D (profile (5/2) f) := by
  by_cases hd : D (profile (5/2) f) = ⊤
  · rw [hd]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hd]
  have hs := start_zero hz ((le_log_iff_exp_le ha).mp
    (show log (2*l)+1-(n:ℝ) ≤ log a by linarith))
  have he := (end_lower hf hp hl hm h n).trans
    (Window.chain (profile_cont _ hf) hd _ n)
  have h₁ : 0 ≤ m / price n l := div_nonneg hm (price_pos _ hl).le
  have h₂ : m / price n l ≤ √(D (profile (5/2) f)).toReal := by
    rw [price_eq n hl,div_mul_eq_div_div,div_le_iff₀ (by positivity)]
    linarith only [hs,he,mul_nonneg (exp_pos 1).le (sqrt_nonneg (D (profile (5/2) f)).toReal)]
  exact (pow_le_pow_left₀ h₁ h₂ 2).trans_eq (sq_sqrt ENNReal.toReal_nonneg)

theorem period_lower {F : ℝ → ℝ≥0∞} (hf : Function.Periodic F (2*π))
    {a b c : ℝ} (_hab : a ≤ b) (hw : b-a ≤ 2*π) (hc : 0 ≤ c)
    (h : ∀ t ∈ Ioc a b, ENNReal.ofReal c ≤ F t) :
    ENNReal.ofReal (c*(b-a)) ≤ ∫⁻ x in Ioc (0:ℝ) (2*π), F x := by
  let _ : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  have he (a : ℝ) : (∫⁻ x in Ioc a (a+2*π), F x) =
      ∫⁻ x : AddCircle (2*π), hf.lift x := by
    simpa only [Function.Periodic.lift_coe] using AddCircle.lintegral_preimage (2*π) a hf.lift
  have hu : (∫⁻ t in Ioc a b, ENNReal.ofReal c) ≤ ∫⁻ t in Ioc a b, F t := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h t ht
  rw [setLIntegral_const,Real.volume_Ioc,← ENNReal.ofReal_mul hc] at hu
  simpa only [zero_add] using ((hu.trans (lintegral_mono_set
    (show Ioc a b ⊆ Ioc a (a+2*π) from Ioc_subset_Ioc_right (by linarith)))).trans_eq
      ((he a).trans (he 0).symm))

end DeGregorio.Tube
