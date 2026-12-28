module
public import DeGregorio.StrainSplit

/-! # A strain bound from amplitude and half-Hölder control -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux
open Line


variable {f : ℝ → ℝ} {P K W a : ℝ}

theorem Half.delta (h : Half f K) (x : ℝ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    |Line.delta f x t| ≤ 2*K*t^(-(1/2):ℝ) := by
  have he₁ : |x-t-x| = t := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht]
  have he₂ : |x-(x+t)| = t := by rw [abs_sub_comm,add_sub_cancel_left,abs_of_pos ht]
  have hi := (abs_sub_le (f (x-t)) (f x) (f (x+t))).trans (add_le_add
    (h.modulus _ _ (he₁.trans_le hu)) (h.modulus _ _ (he₂.trans_le hu)))
  rw [he₁,he₂] at hi
  rw [Line.delta,abs_div,abs_of_pos ht,rpow_neg ht.le,← sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right hi ht.le).trans_eq ?_
  have hs := sqrt_pos.mpr ht
  field_simp
  nlinarith only [congrArg (fun z => K*z) (sq_sqrt ht.le)]

theorem Test.half_band (h : Test f P) (k : Half f K) (ha : 0 < a) (hu : a ≤ 1)
    (x : ℝ) : |band f a x| ≤ 2*K*(2*√a) := by
  have hi := h.regular.delta_int x 0 a
  have hj : IntervalIntegrable (fun t => t^(-(1/2) : ℝ)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo ha.le hi.abs
    (hj.const_mul (2*K)) (fun t ht => k.delta x ht.1 (ht.2.le.trans hu))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ha.le
    (f:=fun t => t^(-(1/2) : ℝ)),root_eval ha.le] at he
  exact (intervalIntegral.abs_integral_le_integral_abs ha.le).trans he

theorem Test.half_estimate (h : Test f P) (k : Half f K)
    (hw : ∀ t, |f t| ≤ W) (ha : 0 < a) (hu : a ≤ 1) (x : ℝ) :
    |transform f x| ≤ 4*K*√a + 2*W*(-log a) + 32*W := by
  have ht := h.approx_of_bound hw x zero_lt_one
  rw [div_one,tailCost] at ht
  have hh := Fisher.mid_band h hw ha hu x
  have hb := h.half_band k ha hu x
  have he := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ht hh)) hb)
  rw [sub_add_sub_cancel,sub_add_cancel] at he
  linarith only [he,mul_le_mul_of_nonneg_right pi_lt_four.le ((abs_nonneg _).trans (hw 0))]

def stepDiff (f : ℝ → ℝ) (x y t : ℝ) := f (x+t) - f (y+t)

theorem Test.step (h : Test f P) (x y : ℝ) : Test (stepDiff f x y) (2*P) := by
  have hc := h.cont
  refine ⟨by unfold stepDiff; fun_prop,?_,mul_nonneg two_pos.le h.nonneg,?_,?_⟩
  · intro t
    rw [stepDiff,stepDiff,← add_assoc,← add_assoc,h.periodic,h.periodic]
  · intro t
    exact ((abs_sub _ _).trans (add_le_add (h.bound _) (h.bound _))).trans_eq (two_mul _).symm
  intro s t
  rw [stepDiff,stepDiff,sub_sub_sub_comm]
  have he := (abs_sub _ _).trans (add_le_add (h.lip (x+s) (x+t)) (h.lip (y+s) (y+t)))
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at he
  exact he.trans_eq (by ring)

theorem Half.step (h : Half f K) (x y : ℝ) : Half (stepDiff f x y) (2*K) := by
  have hc := h.cont
  refine ⟨by unfold stepDiff; fun_prop,mul_nonneg two_pos.le h.nonneg,?_,?_⟩
  · intro t
    exact ((abs_sub _ _).trans (add_le_add (h.bound _) (h.bound _))).trans_eq (two_mul _).symm
  intro s t hs
  rw [stepDiff,stepDiff,sub_sub_sub_comm]
  have he := (abs_sub _ _).trans (add_le_add (h.modulus (x+s) (x+t)
    (by rwa [add_sub_add_left_eq_sub])) (h.modulus (y+s) (y+t) (by rwa [add_sub_add_left_eq_sub])))
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at he
  exact he.trans_eq (by ring)

theorem Test.transform_step (h : Test f P) (x y : ℝ) :
    transform (stepDiff f x y) 0 = transform f x - transform f y := by
  refine tendsto_nhds_unique ((h.step x y).transform_limit 0)
    (((h.transform_limit x).sub (h.transform_limit y)).congr (fun b => ?_))
  dsimp only [band,Pi.sub_apply]
  rw [← intervalIntegral.integral_sub (h.regular.delta_int x 0 b)
    (h.regular.delta_int y 0 b)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Line.delta,stepDiff,zero_sub,zero_add,← sub_eq_add_neg]
  ring

end DeGregorio.Flux
