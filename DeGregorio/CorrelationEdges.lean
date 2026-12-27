module
public import DeGregorio.PairCubic

/-!
# The boundary terms from two integrations by parts

The odd correlation vanishes to third order at zero by the flux
estimate. Its first and second derivatives at zero vanish, so both
boundary terms disappear there. Periodicity handles infinity.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio.Fisher

def edge (f : ℝ → ℝ) (t : ℝ) :=
  evenCorr f (deriv f) t / t + oddCorr f f t / t^2

theorem odd_zero (f g : ℝ → ℝ) : oddCorr f g 0 = 0 := by simp [oddCorr]

variable {f : ℝ → ℝ}

theorem corr_cubic (hf : SmoothDatum f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, |oddCorr f f r| ≤ C*r^3 := by
  obtain ⟨B,hb⟩ := Flux.profile_of_smooth hf
  obtain ⟨D,hd⟩ := Flux.profile_of_smooth (neg_data hf)
  refine ⟨2*(|Flux.massCost D|+|Flux.massCost B|),by positivity,?_⟩
  intro r hr
  have hm := (abs_sub _ _).trans (add_le_add
    ((abs_of_nonneg (Flux.mass_nonneg _ _)).le.trans (hd.small_mass hr))
    ((abs_of_nonneg (Flux.mass_nonneg _ _)).le.trans (hb.small_mass hr)))
  rw [correlation_eq hf,imbalance,abs_mul,abs_of_pos two_pos,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  rw [add_mul]
  exact hm.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hr.1.le _))
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hr.1.le _)))

theorem corr_small (hf : SmoothDatum f) :
    Tendsto (fun r => oddCorr f f r / r^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := corr_cubic hf
  apply Flux.tendsto_linear (C := C)
  intro r hr
  rw [sub_zero,abs_div,abs_of_pos (pow_pos hr.1 _),div_le_iff₀ (pow_pos hr.1 _)]
  exact (hC r hr).trans_eq (by ring)

theorem even_zero (hf : SmoothDatum f) : evenCorr f (deriv f) 0 = 0 := by
  have hi := (odd_deriv hf.1.continuous hf 0).tendsto_slope_zero_right
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (corr_small hf).mul ht
  rw [mul_zero] at he
  apply tendsto_nhds_unique hi
  refine he.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  rw [zero_add,odd_zero,sub_zero,smul_eq_mul]
  field_simp

theorem edge_small (hf : SmoothDatum f) : Tendsto (edge f) (𝓝[>] 0) (𝓝 0) := by
  have hi := (even_deriv hf.1.continuous hf.derivative 0).tendsto_slope_zero_right
  rw [odd_zero] at hi
  have he := hi.add (corr_small hf)
  rw [zero_add] at he
  refine he.congr ?_
  intro r
  rw [edge,zero_add,even_zero hf,sub_zero,smul_eq_mul,div_eq_mul_inv (evenCorr _ _ _),mul_comm]

theorem even_periodic {g : ℝ → ℝ} (hg : Function.Periodic g (2*π)) :
    Function.Periodic (evenCorr f g) (2*π) := by
  intro t
  unfold evenCorr
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← add_assoc,hg,← sub_sub,hg.sub_eq]

theorem edge_large (hf : SmoothDatum f) : Tendsto (edge f) atTop (𝓝 0) := by
  have hc : Continuous (evenCorr f (deriv f)) :=
    continuous_iff_continuousAt.mpr fun r => (even_deriv hf.1.continuous hf.derivative r).continuousAt
  have ht := supNorm_bound hc (even_periodic hf.derivative.2)
  have hv := supNorm_bound hf.1.continuous hf.2
  have hw (x : ℝ) : |(-f) x| ≤ supNorm f := by rw [Pi.neg_apply,abs_neg]; exact hv x
  have hi : Tendsto (fun r => evenCorr f (deriv f) r / r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop
      (a := supNorm (evenCorr f (deriv f))) tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [norm_eq_abs,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (ht _) hr.le
  have hj : Tendsto (fun r => oddCorr f f r / r^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop
      (a := 2*((supNorm f)^2*(2*π)+(supNorm f)^2*(2*π)))
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [norm_eq_abs,abs_div,abs_of_pos (pow_pos hr _),correlation_eq hf,
      abs_mul,abs_of_pos two_pos,imbalance]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (Flux.mass_bound hw _) (Flux.mass_bound hv _))) two_pos.le) (sq_nonneg _)
  have he := hi.add hj
  rw [add_zero] at he
  exact he

end DeGregorio.Fisher
