module
public import DeGregorio.SineExchange

/-!
# Dirichlet's integral and the sign of the frequency

The result is an ordinary limit over finite intervals. No
absolute integrability at infinity is asserted for the sine kernel.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

theorem cauchy_mass :
    IntegrableOn (fun s : ℝ => 1/(1+s^2)) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), 1/(1+s^2)) = π/2 := by
  have ht := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hi : IntegrableOn (fun s : ℝ => 1/(1+s^2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_arctan x)
      (fun _ _ => by positivity) ht
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_arctan 0).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_arctan x) hi ht
  rw [arctan_zero,sub_zero] at he
  exact ⟨hi,he⟩

theorem transient_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun b => transient b s) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_lt_zero.mpr hs))
  refine squeeze_zero_norm (a := fun b => exp (-s*b) * (1+s)) (fun b => ?_) ?_
  · rw [norm_eq_abs,transient,abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine (abs_add_le _ _).trans (add_le_add (abs_cos_le_one b) ?_)
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (abs_sin_le_one _)
  simpa only [Function.comp_def,id_eq,zero_mul] using he.mul_const (1+s)

theorem transient_bound {s b : ℝ} (hs : 0 < s) (hb : 1 ≤ b) :
    |laplaceSine b s| ≤ 3 * (1/(1+s^2)) := by
  have hr : 0 < 1+s^2 := by positivity
  have he : |cos b + s*sin b| ≤ 1+s := by
    refine (abs_add_le _ _).trans (add_le_add (abs_cos_le_one b) ?_)
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (abs_sin_le_one _)
  have ht : |transient b s| ≤ 1 := by
    rw [transient,abs_mul,abs_of_pos (exp_pos _),neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),
      mul_one]
    exact he.trans ((show 1+s ≤ s*b+1 by nlinarith).trans (add_one_le_exp _))
  rw [laplaceSine,abs_div,abs_of_pos hr,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (by rw [abs_one]; linarith)) hr.le

theorem sine_limit : Tendsto oscillation atTop (𝓝 (π/2)) := by
  rw [← cauchy_mass.2]
  have ht : Tendsto (fun b => ∫ s in Ioi (0:ℝ), laplaceSine b s) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), 1/(1+s^2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => 3 * (1/(1+s^2)))
      (Eventually.of_forall fun b => ?_) ?_ (cauchy_mass.1.integrable.const_mul _) ?_
    · have hc : Continuous (laplaceSine b) := by
        unfold laplaceSine transient
        fun_prop (disch := intros; positivity)
      exact hc.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with b hb
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact transient_bound hs hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [sub_zero] using! ((transient_limit hs).const_sub 1).div_const (1+s^2)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 0] with b hb
  exact (sine_exchange hb).symm

def scaledSine (n b : ℝ) := ∫ t in (0:ℝ)..b, sin (n*t) / t

theorem scaled_pos {n : ℝ} (hn : 0 < n) :
    Tendsto (scaledSine n) atTop (𝓝 (π/2)) := by
  apply (sine_limit.comp (tendsto_id.const_mul_atTop hn)).congr
  intro b
  change oscillation (n*b) = _
  have he := intervalIntegral.mul_integral_comp_mul_left
    (a := 0) (b := b) (f := fun t => sin t/t) n
  rw [mul_zero,← intervalIntegral.integral_const_mul] at he
  rw [oscillation,← he,scaledSine]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ hn.ne']

theorem scaled_neg {n : ℝ} (hn : n < 0) :
    Tendsto (scaledSine n) atTop (𝓝 (-(π/2))) := by
  apply (scaled_pos (neg_pos.mpr hn)).neg.congr
  intro b
  simp [scaledSine,neg_div]

end DeGregorio.Line
