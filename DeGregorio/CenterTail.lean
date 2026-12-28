module
public import DeGregorio.TailCorrelation

/-! # Uniform control of long intervals across a chosen center -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher


variable {f : ℝ → ℝ} {r z : ℝ}

def through (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (z r : ℝ) :=
  (∫ x in z-r..z, K (f x) (f (x+r)))/r^3

theorem repeat_period {g : ℝ → ℝ} (hg : Continuous g)
    (hp : Function.Periodic g (2*π)) (hn : ∀ x, 0 ≤ g x) (hr : π ≤ r) (z : ℝ) :
    (∫ x in z-r..z, g x) ≤ 2*r*(∫ x in (0:ℝ)..2*π, g x) := by
  let k := ⌈r⌉₊
  have hk : r ≤ (k:ℝ) := Nat.le_ceil r
  have ht := pi_pos.le.trans hr
  have hl : z ≤ z-r+k*(2*π) := by
    linarith only [hk,le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) k)
      (by linarith only [pi_gt_three] : 1 ≤ 2*π)]
  have hi : (k:ℝ) ≤ 2*r := by
    linarith only [Nat.ceil_lt_add_one ht,hr,pi_gt_three]
  have hu := intervalIntegral.integral_mono_interval le_rfl (sub_le_self z ht) hl
    (Eventually.of_forall hn) (hg.intervalIntegrable (μ:=volume) _ _)
  have he := hp.intervalIntegral_add_zsmul_eq (k:ℤ) (z-r) (fun x y => hg.intervalIntegrable x y)
  simp only [zsmul_eq_mul,Int.cast_natCast] at he
  rw [hp.intervalIntegral_add_eq (z-r) 0,zero_add] at he
  exact hu.trans (he.le.trans (mul_le_mul_of_nonneg_right hi
    (intervalIntegral.integral_nonneg two_pi_pos.le (fun x _ => hn x))))

theorem through_far (hf : SmoothDatum f) {K : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry K)) (hk : ∀ x y, K x y ≤ |x| * |y|)
    (hr : π ≤ r) (z : ℝ) : through K f z r ≤ 2*(trace f r/r^2) := by
  have hp := pi_pos.trans_le hr
  have hi : Continuous (fun x => K (f x) (f (x+r))) :=
    hc.comp (hf.1.continuous.prodMk (hf.1.continuous.comp (continuous_id.add continuous_const)))
  have he := intervalIntegral.integral_mono_on (sub_le_self z hp.le)
    (hi.intervalIntegrable (μ:=volume) _ _) ((product_cont hf r).intervalIntegrable _ _)
    (fun _ _ => hk _ _)
  have hh := repeat_period (product_cont hf r) (product_periodic hf r) (product_nn f r) hr z
  apply (div_le_div_of_nonneg_right (he.trans hh) (show 0 ≤ r^3 by positivity)).trans_eq
  unfold trace
  field_simp

end DeGregorio.Crossing
