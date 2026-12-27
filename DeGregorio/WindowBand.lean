module
public import DeGregorio.SymmetricBand

/-! # The exact error from deleting a symmetric interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

theorem window_split {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 < a) (x b : ℝ) :
    window f (x-b) (x+b) a x =
      ∫ t in (0:ℝ)..b, (f (x-t)-f (x+t))*pole a t := by
  let F := fun z => f z * pole a (x-z)
  have hl := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) F x
  have hr := intervalIntegral.integral_comp_add_left (a := 0) (b := b) F x
  simp only [F,sub_sub_cancel,sub_zero] at hl
  simp only [F,add_zero,show ∀ t : ℝ, x-(x+t) = -t by intro t; ring,
    pole_odd,mul_neg,intervalIntegral.integral_neg] at hr
  have hs : Continuous (fun t => f (x-t)) := hf.comp (continuous_const.sub continuous_id)
  have ht : Continuous (fun t => f (x+t)) := hf.comp (continuous_const.add continuous_id)
  rw [window,← intervalIntegral.integral_add_adjacent_intervals
    (window_int hf ha (l := x-b) (b := x) x) (window_int hf ha x),← hl,← hr,
    ← sub_eq_add_neg,← intervalIntegral.integral_sub
      ((pole_int ha 0 b).continuousOn_mul hs.continuousOn)
      ((pole_int ha 0 b).continuousOn_mul ht.continuousOn)]
  simp only [sub_mul]

theorem window_paired {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (x : ℝ) :
    window f (x-b) (x+b) a x = ∫ t in a..b, delta f x t := by
  let g := fun t => f (x-t) - f (x+t)
  have hc : Continuous g := by unfold g; fun_prop
  have he : (∫ t in (0:ℝ)..a, g t * pole a t) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := a) (μ := volume))
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.le]
    intro t ht
    dsimp only
    rw [pole,abs_of_nonneg ht.1,ite_eq_right ht.2.not_gt,mul_zero]
  rw [window_split hf ha,← intervalIntegral.integral_add_adjacent_intervals
    ((pole_int ha 0 a).continuousOn_mul hc.continuousOn)
    ((pole_int ha a b).continuousOn_mul hc.continuousOn),he,zero_add]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hab] at ht
  rw [pole,abs_of_pos (ha.trans ht.1),ite_eq_left ht.1,delta,div_eq_mul_inv]

theorem Regular.window_band {f : ℝ → ℝ} {L : ℝ} (h : Regular f L) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    window f (x-b) (x+b) a x = band f b x - band f a x := by
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (h.delta_int x 0 a) (h.delta_int x a b)
  rw [window_paired h.cont ha hab,band,band,← ht,add_sub_cancel_left]

end DeGregorio.Line
