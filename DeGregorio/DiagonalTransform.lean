module
public import DeGregorio.SechDeriv
public import DeGregorio.Multipliers
public import DeGregorio.GradientKernel
public import DeGregorio.RayCoordinates

/-!
# The common kernel for the two diagonal comparisons
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Spectral
open Mixed

def ker (c h : ℝ) := sech h^3 + (9-4*c)/2 * sech h
def weight (c ξ : ℝ) := π * (10-4*c+4*angular ξ^2) / cosh (π*angular ξ)

theorem base_sech (x y : ℝ) : base 0 x y = sech (y-x)/2 := by
  have he := Ray.cosh_log (exp_pos y) (exp_pos x)
  rw [log_exp,log_exp,add_comm (exp y),mul_comm (exp y)] at he
  rw [base,W,add_zero,sech]
  have hp := cosh_pos ((y-x)/2)
  field_simp at he ⊢
  linarith only [he]

theorem comparison_ker (c x y : ℝ) : comparison c 0 x y = ker c (y-x) := by
  rw [comparison,base_sech,ker]
  ring

theorem ker_cont (c : ℝ) : Continuous (ker c) :=
  (sech_cont.pow 3).add (continuous_const.mul sech_cont)

theorem ker_int (c : ℝ) : Integrable (ker c) :=
  cube_int.add (sech_int.const_mul _)

theorem ker_even (c x : ℝ) : ker c (-x) = ker c x := by
  simp only [ker,sech,neg_div,cosh_neg]

theorem ker_ft (c ξ : ℝ) : ft (ker c) ξ = (weight c ξ : ℂ) := by
  let A : ℂ := ↑((10-4*c)/2)
  have hi : Integrable (fun t => phase (-ξ) t * (sech t:ℂ)) :=
    phase_mul_int sech_int.ofReal _
  have hj : Integrable (fun t => phase (-ξ) t * (accel t:ℂ)) :=
    phase_mul_int accel_int.ofReal _
  have he : ft (ker c) ξ = A * ft sech ξ - 2 * ft accel ξ := by
    rw [ft_apply,ft_apply,ft_apply,← integral_const_mul,← integral_const_mul,
      ← integral_sub (hi.const_mul A) (hj.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [ker,A,accel]
    push_cast
    ring
  rw [he,accel_ft,sech_ft,weight]
  dsimp only [A]
  push_cast
  ring

theorem quad_cosh (z : ℝ) : z^2 ≤ 2 * cosh (π*z/2) := by
  have hc := Symbol.cosh_quadratic (abs_nonneg (π*z/2))
  rw [sq_abs,cosh_abs] at hc
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) two_le_pi 2)
    (sq_nonneg z)
  linarith only [hc,hp]

theorem weight_bound (c ξ : ℝ) :
    |weight c ξ| ≤ (π*(|10-4*c|+8)) * sech (π*angular ξ) := by
  set z := angular ξ
  have hp := cosh_pos (π*z)
  have hq := cosh_pos (π*z/2)
  have hr : cosh (π*z/2)^2 ≤ cosh (π*z) := by
    have he := cosh_two_mul (π*z/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    exact he ▸ le_add_of_nonneg_right (sq_nonneg _)
  rw [weight,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hp,sech,mul_one_div,
    div_le_div_iff₀ hp hq,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ |10-4*c|+8))
  rw [sq (cosh _),← mul_assoc _ (cosh _) (cosh _)]
  apply mul_le_mul_of_nonneg_right _ hq.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*z^2),add_mul]
  exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_cosh _))
    (by linarith only [quad_cosh z])

theorem weight_int (c : ℝ) : Integrable (weight c) := by
  have hi : Integrable (fun ξ => sech (π*angular ξ)) := by
    simp only [angular,← mul_assoc]
    exact sech_int.comp_mul_left' (by positivity)
  have hc : Continuous (weight c) := by
    unfold weight angular
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => (cosh_pos _).ne')
  exact (hi.const_mul _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by rw [norm_eq_abs]; exact weight_bound c ξ)

theorem ker_ft_int (c : ℝ) : Integrable (ft (ker c)) := by
  rw [show ft (ker c) = fun ξ => (weight c ξ:ℂ) from funext (ker_ft c)]
  exact (weight_int c).ofReal

end DeGregorio.Spectral
