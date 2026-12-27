module
public import DeGregorio.FisherStrain

/-! # Splitting the strain at a freely chosen short radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Fisher
open Line

theorem mid_band {f : ℝ → ℝ} {P W a : ℝ} (h : Flux.Test f P)
    (hw : ∀ u, |f u| ≤ W) (ha : 0 < a) (hu : a ≤ 1) (x : ℝ) :
    |band f 1 x - band f a x| ≤ 2*W*(-log a) := by
  have hi := pole_left ha zero_lt_one (2*W)
  rw [band,band,← intervalIntegral.integral_add_adjacent_intervals (h.regular.delta_int x 0 a)
    (h.regular.delta_int x a 1),add_sub_cancel_left]
  refine (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_
  have he := intervalIntegral.integral_mono_on hu (h.regular.delta_int x a 1).abs hi.1
    (fun t ht => by
      dsimp only [delta]
      rw [sub_zero,abs_div,abs_of_pos (ha.trans_le ht.1),two_mul]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hw _) (hw _)))
        (ha.trans_le ht.1).le)
  rwa [hi.2,sub_zero,sub_zero,log_one,zero_sub] at he

theorem energy_nonneg (f : ℝ → ℝ) {l r : ℝ} (hlr : l ≤ r) : 0 ≤ energy f l r :=
  intervalIntegral.integral_nonneg hlr (fun _ _ => sq_nonneg _)

theorem inner_period {f : ℝ → ℝ} (hf : SmoothDatum f)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (x : ℝ) :
    |band f a x| ≤ √(2*energy f 0 (2*π)) * (2*√a) := by
  have he : energy f (x-a) (x+a) ≤ energy f 0 (2*π) := by
    have hp : Function.Periodic (fun t => (deriv f t)^2) (2*π) := fun t =>
      congrArg (fun v => v^2) (periodic_deriv hf.2 t)
    have hi := window_le_period hp (fun _ => sq_nonneg _)
      (fun _ _ _ => (hf.derivative.1.continuous.pow 2).intervalIntegrable _ _) 0
      (show x-a ≤ x+a by linarith) (by linarith [pi_gt_three])
    simpa only [zero_add,energy] using hi
  exact (inner_band hf ha le_rfl le_rfl).trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left he two_pos.le)) (by positivity))

theorem split_strain {f q : ℝ → ℝ} (hf : SmoothDatum f)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert f q)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (x : ℝ) :
    |q x| ≤ √(2*energy f 0 (2*π)) * (2*√a) +
      2*supNorm f*(-log a) + 32*supNorm f := by
  obtain ⟨P,t⟩ := Flux.test_of_smooth hf
  have hw := supNorm_bound hf.1.continuous hf.2
  have hd := t.approx_of_bound hw x zero_lt_one
  rw [div_one,tailCost] at hd
  have h₁ := mid_band t hw ha hu x
  have h₂ := inner_period hf ha hu x
  apply scale_back
  rw [transform_eq t hq hp hh]
  have he := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hd h₁)) h₂)
  rw [sub_add_sub_cancel,sub_add_cancel] at he
  linarith only [he,mul_le_mul_of_nonneg_right pi_lt_four.le (sup_nonneg hf)]

end DeGregorio.Fisher
