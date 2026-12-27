module
public import DeGregorio.DiagonalPair

/-!
# From the pointwise multiplier inequality to signed ray energies
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Spectral
open Ray Mixed

variable {F G X Y : ℝ → ℝ} {c : ℝ}

theorem cross_estimate (hf : Signal F X) (hg : Signal G Y)
    (hc : 0 ≤ 10-4*c) (hp : 24 ≤ (10-4*c)*π^2) (ξ : ℝ) :
    |weight c ξ * cross X Y ξ| ≤
      (10-4*c)/(4*π) * (spectrum F ξ + spectrum G ξ) := by
  have hw : 0 ≤ weight c ξ := div_nonneg
    (mul_nonneg pi_pos.le (add_nonneg hc (by positivity))) (cosh_pos _).le
  have ha := mul_le_mul_of_nonneg_left (cross_bound X Y ξ) hw
  rw [power_slope hf,power_slope hg,← mul_add] at ha
  have hb := mul_le_mul_of_nonneg_right (Symbol.diagonal_general hc hp (angular ξ))
    (add_nonneg (power_nonneg F ξ) (power_nonneg G ξ))
  rw [abs_mul,abs_of_nonneg hw]
  unfold spectrum
  unfold weight at ha ⊢
  linear_combination ha/2 + hb/2

theorem comparison_bound (hf : Signal F X) (hg : Signal G Y)
    (hc : 0 ≤ 10-4*c) (hp : 24 ≤ (10-4*c)*π^2) :
    |pairing X Y (comparison c 0)| ≤
      (10-4*c)/(4*π) * ((D F).toReal + (D G).toReal) := by
  obtain ⟨_,iF,eF⟩ := energy_formula hf
  obtain ⟨_,iG,eG⟩ := energy_formula hg
  obtain ⟨hi,he⟩ := diagonal_formula hf.derivative.integrable hg.derivative.integrable c
  rw [he,eF,eG,← integral_add iF iG,← integral_const_mul,← norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm ((iF.add iG).const_mul _) fun ξ => ?_)
  rw [Real.norm_eq_abs]
  exact cross_estimate hf hg hc hp ξ

theorem signed_bound (hf : Signal F X) (hg : Signal G Y) :
    |pairing X Y (comparison (3/4) 0)| ≤ 7/(4*π) * ((D F).toReal + (D G).toReal) := by
  have hp := pow_le_pow_left₀ (by norm_num) pi_gt_three.le 2
  convert comparison_bound (c := 3/4) hf hg (by norm_num) (by linarith) using 1
  ring

theorem half_diagonal (hf : Signal F X) :
    pairing X X (comparison (99/100) 0) / 2 ≤ 151/(100*π) * (D F).toReal := by
  have hp := pow_le_pow_left₀ (by norm_num) pi_gt_three.le 2
  have h := (le_abs_self _).trans
    (comparison_bound (c := 99/100) hf hf (by norm_num) (by linarith))
  linear_combination h/2

end DeGregorio.Spectral
