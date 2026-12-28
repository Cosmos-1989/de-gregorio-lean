module
public import DeGregorio.FisherGrowth

/-! # Summable linear bounds on individual sign intervals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher


def endCost (f : ℝ → ℝ) (a b : ℝ) := entropy |deriv f a| + entropy |deriv f b|
def arcPrice (f : ℝ → ℝ) (B a b : ℝ) :=
  (∫ x in a..b, capped f B x) + 4*endCost f a b

theorem endCost_le (f : ℝ → ℝ) (a b : ℝ) :
    |deriv f a| + |deriv f b| ≤ endCost f a b :=
  add_le_add (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))
    (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))

theorem endCost_nonneg (f : ℝ → ℝ) (a b : ℝ) : 0 ≤ endCost f a b :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (endCost_le ..)

namespace Control
variable {f : ℝ → ℝ} {a b B c S x y l r : ℝ} (h : Control f B c S) (p : SignArc f a b)

include h in
theorem prices :
    HasSum (fun z : Arcs f c => arcPrice f B z.val.1 z.val.2)
      ((∫ t in c..(c+2*π), capped f B t) + 4*chargeSum f c) := by
  have hi := capped_int h.smooth.1.continuous h.profile.pos.le (le_add_of_nonneg_right
    (a:=c) two_pi_pos.le)
  exact (sum_integrals h.smooth.1.continuous h.smooth.2 h.root hi
    (fun _ hz => capped_zero h.profile.pos.le hz)).add ((endpoints_sum h.smooth c).hasSum.mul_left 4)

include h p

theorem price_nonneg : 0 ≤ arcPrice f B a b :=
  add_nonneg (intervalIntegral.integral_nonneg p.length.le
    (fun _ _ => capped_nonneg _ h.profile.pos.le _))
    (mul_nonneg (by norm_num) (endCost_nonneg ..))

theorem arc_young (hx : x ∈ Ioo a b) {t : ℝ} (ht : 0 ≤ t) :
    2*t*|deriv f x| ≤ t^2*|f x| + capped f B x + 4*t*endCost f a b := by
  have hn := capped_nonneg f h.profile.pos.le x
  have hs := endCost_nonneg f a b
  rcases le_or_gt (density f x) (4*B) with he|he
  · have ho : (deriv f x)^2 = |f x| * capped f B x := by
      rw [capped,min_eq_left he,density,mul_div_cancel₀ _ (abs_ne_zero.mpr (p.interior _ hx))]
    have hm : (2*t * |deriv f x|)^2 ≤ (t^2 * |f x| + capped f B x)^2 := by
      rw [mul_pow,sq_abs,ho]
      nlinarith only [sq_nonneg (t^2 * |f x| - capped f B x)]
    exact (le_of_sq_le_sq hm (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hl : |deriv f x| ≤ 2*endCost f a b := by
    rcases p.close_endpoint h.profile hx he with hh|hh
    · have hi := (abs_sub_abs_le_abs_sub (deriv f x) (deriv f a)).trans (h.profile.lip x a)
      rw [abs_of_pos (sub_pos.mpr hx.1)] at hi
      linarith only [hi,hh,endCost_le f a b,abs_nonneg (deriv f b)]
    have hi := (abs_sub_abs_le_abs_sub (deriv f x) (deriv f b)).trans (h.profile.lip x b)
    rw [abs_of_neg (sub_neg.mpr hx.2),neg_sub] at hi
    linarith only [hi,hh,endCost_le f a b,abs_nonneg (deriv f a)]
  linarith only [mul_le_mul_of_nonneg_left hl ht,hn,mul_nonneg (sq_nonneg t) (abs_nonneg (f x))]

theorem arc_growth (ha : a ≤ l) (hb : r ≤ b) (hy : y ∈ Icc l r) (he : f y = 0)
    (hx : x ∈ Icc l r) : |f x| ≤ (r-l)*arcPrice f B a b := by
  refine (h.from_root hy he hx).trans ?_
  rcases (hy.1.trans hy.2).eq_or_lt with hl|hl
  · subst r; simp [variation]
  let t := 1/(r-l)
  have ht : 0 < t := div_pos one_pos (sub_pos.mpr hl)
  have hv := h.deriv_cont.abs.intervalIntegrable (μ:=volume) l r
  have hw := h.profile.diff.continuous.abs.intervalIntegrable (μ:=volume) l r
  have hi := capped_int h.profile.diff.continuous h.profile.pos.le hl.le
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo hl.le (hv.const_mul (2*t))
    (((hw.const_mul (t^2)).add hi).add (intervalIntegrable_const (c:=4*t*endCost f a b)))
    (fun _ hm => h.arc_young p ⟨ha.trans_lt hm.1,hm.2.trans_le hb⟩ ht.le)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hw.const_mul (t^2)).add hi) intervalIntegrable_const,
    intervalIntegral.integral_add (hw.const_mul (t^2)) hi,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hu
  have hs := intervalIntegral.integral_mono_on hl.le hw
    (intervalIntegrable_const (c:=variation f l r)) (fun _ hu => h.from_root hy he hu)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hs
  have hd := intervalIntegral.integral_mono_interval ha hl.le hb
    (Eventually.of_forall (capped_nonneg f h.profile.pos.le))
    (capped_int h.smooth.1.continuous h.profile.pos.le p.length.le)
  exact absorb (sub_pos.mpr hl) (hu.trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) hd) le_rfl))

end Control
end DeGregorio.Fisher
