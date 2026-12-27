module
public import DeGregorio.RayEnergy
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Mean squares on intervals and translated windows
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Ray

theorem mean_square {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hp : 0 < h) :
    (∫ s in (0 : ℝ)..h, g s)^2 ≤ h * ∫ s in (0 : ℝ)..h, g s^2 := by
  let a := ∫ s in (0 : ℝ)..h, g s
  have hi := hg.intervalIntegrable (μ := volume) 0 h
  have hq : IntervalIntegrable (fun s => g s ^ 2) volume 0 h :=
    (hg.pow 2).intervalIntegrable _ _
  have he := intervalIntegral.integral_mono_on hp.le (hi.const_mul (2*a))
    ((hq.const_mul h).add (intervalIntegrable_const (c := a^2/h))) (fun s _ => by
      change 2*a * g s ≤ h*g s^2 + a^2/h
      rw [← sub_le_iff_le_add', le_div_iff₀ hp]
      nlinarith only [sq_nonneg (a - h*g s)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hq.const_mul h)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,mul_div_cancel₀ _ hp.ne'] at he
  change 2*a*a ≤ h * (∫ s in (0 : ℝ)..h, g s^2) + a^2 at he
  change a^2 ≤ _
  linarith only [he]

theorem translated_square {F G : ℝ → ℝ} (hg : Continuous G)
    (hd : ∀ x, HasDerivAt F (G x) x) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    (F t - F (t+h))^2 ≤ h * ∫ s in (0 : ℝ)..h, (G (t+s))^2 := by
  have hc : Continuous (fun s => G (t+s)) := hg.comp (continuous_const.add continuous_id)
  have hi := mean_square hc hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hd (t+x)).comp_const_add t x) (hc.intervalIntegrable _ _), add_zero,
    sub_sq_comm] at hi
  exact hi

theorem window_integral {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g)
    {h : ℝ} (hh : 0 < h) :
    Integrable (fun t => ∫ s in (0 : ℝ)..h, g (t+s)) ∧
    (∫ t, ∫ s in (0 : ℝ)..h, g (t+s)) = h * ∫ x, g x := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  have hc : Continuous (Function.uncurry fun t s => g (t+s)) :=
    hg.comp (continuous_fst.add continuous_snd)
  have hp : Integrable (Function.uncurry fun t s => g (t+s))
      ((volume : Measure ℝ).prod ν) := by
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun s => hi.comp_add_right s), ?_⟩
    have he (s : ℝ) : (∫ t, ‖g (t+s)‖) = ∫ t, ‖g t‖ :=
      integral_add_right_eq_self (fun t => ‖g t‖) s
    simp only [Function.uncurry_apply_pair,he]
    exact integrable_const _
  simp only [intervalIntegral.integral_of_le hh.le]
  refine ⟨hp.integral_prod_left, (integral_integral_swap hp).trans ?_⟩
  simp only [integral_add_right_eq_self g,ν, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]

end DeGregorio.Ray
