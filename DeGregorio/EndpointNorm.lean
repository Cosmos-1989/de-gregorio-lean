module
public import DeGregorio.LogarithmicStrain

/-!
# The Sobolev norm used in the Fisher budget

Use just orders zero and three. The second derivative has a zero
in each period, so a single square integral bounds its maximum.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

def curvature (f : ℝ → ℝ) := 1+3*norm3 f

theorem norm3_nonneg (f : ℝ → ℝ) : 0 ≤ norm3 f := sqrt_nonneg _

theorem curvature_ge (f : ℝ → ℝ) : 1 ≤ curvature f :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm3_nonneg _))

theorem zero_sup_square {g : ℝ → ℝ} (hg : SmoothDatum g) {z : ℝ} (hz : g z = 0)
    (x : ℝ) : (g x)^2 ≤ 2*π * energy g 0 (2*π) := by
  obtain ⟨y,hy,he⟩ := hg.2.exists_mem_Ico two_pi_pos x z
  rw [he]
  have hn := energy_nonneg g two_pi_pos.le
  rcases hy.1.eq_or_lt with h|h
  · rw [← h,hz,zero_pow (by decide)]
    exact mul_nonneg two_pi_pos.le hn
  have hd := sub_pos.mpr h
  have hu : y-z ≤ 2*π := by linarith [hy.2]
  have H := hg.derivative
  have hw := Ray.translated_square H.1.continuous
    (fun t => (hg.1.differentiable (by simp) t).hasDerivAt) z hd
  rw [intervalIntegral.integral_comp_add_left (fun t => (deriv g t)^2),add_zero,
    add_sub_cancel,hz,zero_sub,neg_sq] at hw
  have hp : Function.Periodic (fun t => (deriv g t)^2) (2*π) :=
    fun t => congrArg (fun v => v^2) (H.2 t)
  have hv := window_le_period hp (fun _ => sq_nonneg _)
    (fun _ _ _ => (H.1.continuous.pow 2).intervalIntegrable _ _) 0 h.le hu
  rw [zero_add] at hv
  exact hw.trans (mul_le_mul_of_nonneg_left hv hd.le |>.trans
    (mul_le_mul_of_nonneg_right hu hn))

theorem second_bound {f : ℝ → ℝ} (hf : SmoothDatum f) (x : ℝ) :
    |deriv (deriv f) x| ≤ 3*norm3 f := by
  have hg := hf.derivative
  have he := hg.2 0
  rw [zero_add] at he
  obtain ⟨z,_,hz⟩ := exists_deriv_eq_zero two_pi_pos hg.1.continuous.continuousOn he.symm
  have hi := zero_sup_square hg.derivative hz x
  have hh : 0 ≤ ∫ x in (0:ℝ)..2*π, (f x)^2 :=
    intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _
  have hv := energy_nonneg (deriv (deriv f)) two_pi_pos.le
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (norm3_nonneg _))
  rw [sq_abs,mul_pow,norm3,sq_sqrt (add_nonneg hh hv)]
  linarith only [hi,hh,hv,mul_le_mul_of_nonneg_right pi_lt_four.le hv]

theorem norm_profile {f : ℝ → ℝ} (hf : SmoothDatum f) : Flux.Profile f (curvature f) :=
  ⟨hf.1.differentiable (by simp),hf.2,zero_lt_one.trans_le (curvature_ge f),
    Flux.lip_of_deriv (hf.derivative.1.differentiable (by simp)) (fun x =>
      (second_bound hf x).trans (le_add_of_nonneg_left zero_le_one))⟩

end DeGregorio.Fisher
