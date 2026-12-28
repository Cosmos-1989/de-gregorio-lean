module
public import DeGregorio.ArcPrice
public import DeGregorio.FisherLevel
public import DeGregorio.PairMass

/-! # Cubic separation bound without any restriction on the zero set -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher
open Flux


namespace Control
variable {f : ℝ → ℝ} {a b B c S x r : ℝ} (h : Control f B c S)
include h

theorem marginal_point (p : SignArc f a b) (hx : x ∈ Ioo a b)
    (hr : 0 < r) (hd : r ≤ 2*π) (hp : 0 < f x) (hn : f (x+r) < 0) :
    b ≤ x+r ∧ pair f r x ≤ arcPrice f B a b * ((budget f B c+4*S)*r^2) := by
  have hb : b ≤ x+r := by
    by_contra! he
    have hs := p.same_sign h.smooth.1.continuous hx
      ⟨by linarith only [hr,hx.1],he⟩ (by linarith : x ≤ x+r)
    rw [sign_of_pos hp,sign_of_neg hn] at hs
    norm_num at hs
  have h₁ := h.arc_growth p hx.1.le (le_refl b) (right_mem_Icc.mpr hx.2.le)
    p.right (left_mem_Icc.mpr hx.2.le)
  have h₂ := h.growth p.right (by
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith only [hd,hx.2] : |x+r-b| ≤ 2*π)
  have h₃ := h.price_nonneg p
  have ht : 0 ≤ budget f B c+4*S := add_nonneg h.nonneg (mul_nonneg (by norm_num) h.S_nonneg)
  rw [abs_of_nonneg (sub_nonneg.mpr hb)] at h₂
  refine ⟨hb,?_⟩
  rw [pair,max_eq_left hp.le,max_eq_left (neg_nonneg.mpr hn.le)]
  have hl := (le_abs_self _).trans (h₁.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb] : b-x ≤ r) h₃))
  have hu := (neg_le_abs _).trans (h₂.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hx.2] : x+r-b ≤ r) ht))
  exact (mul_le_mul hl hu (neg_nonneg.mpr hn.le) (by positivity)).trans_eq (by ring)

theorem marginal_arc (p : SignArc f a b) (hr : 0 < r) (hd : r ≤ 2*π) :
    (∫ x in a..b, pair f r x) ≤ arcPrice f B a b * ((budget f B c+4*S)*r^3) := by
  have hi := pair_cont h.smooth.1.continuous r
  let y := max a (b-r)
  have ha : a ≤ y := le_max_left _ _
  have hb : y ≤ b := max_le p.length.le (by linarith)
  have he : (∫ x in a..y, pair f r x) = 0 := by
    rw [intervalIntegral.integral_of_le ha,integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
    rcases le_or_gt (f x) 0 with hp|hp
    · rw [pair,max_eq_right hp,zero_mul]
    rcases le_or_gt 0 (f (x+r)) with hn|hn
    · rw [pair,max_eq_right (neg_nonpos.mpr hn),mul_zero]
    have hh := (h.marginal_point p ⟨hx.1,hx.2.trans_le hb⟩ hr hd hp hn).1
    exact (not_lt.mpr (max_le hx.1.le (by linarith) : y ≤ x) hx.2).elim
  have ht := h.price_nonneg p
  have hs := h.S_nonneg
  have hv := h.nonneg
  let A := arcPrice f B a b * ((budget f B c+4*S)*r^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hc := intervalIntegral.integral_mono_on_of_le_Ioo hb (hi.intervalIntegrable (μ:=volume) _ _)
    (intervalIntegrable_const (c:=A)) (by
      intro x hx
      rcases le_or_gt (f x) 0 with hp|hp
      · rwa [pair,max_eq_right hp,zero_mul]
      rcases le_or_gt 0 (f (x+r)) with hn|hn
      · rwa [pair,max_eq_right (neg_nonpos.mpr hn),mul_zero]
      exact (h.marginal_point p ⟨ha.trans_lt hx.1,hx.2⟩ hr hd hp hn).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ:=volume) a y) (hi.intervalIntegrable (μ:=volume) _ _),he,zero_add]
  have hy : b-y ≤ r := by linarith only [show b-r ≤ y from le_max_right ..]
  exact (hc.trans (mul_le_mul_of_nonneg_right hy hA)).trans_eq (by unfold A; ring)

theorem short_pairs (hr : 0 < r) (hd : r ≤ 2*π) :
    Flux.mass f r ≤ (budget f B c+4*chargeSum f c) * ((budget f B c+4*S)*r^3) := by
  have hp : Function.Periodic (pair f r) (2*π) := by
    intro x
    rw [pair,pair,add_right_comm x (2*π),h.smooth.2,h.smooth.2]
  have hi := (pair_cont h.smooth.1.continuous r).intervalIntegrable
    (μ:=volume) c (c+2*π)
  have he := sum_integrals h.smooth.1.continuous h.smooth.2 h.root hi
    (fun _ hz => by simp [pair,hz])
  have hh := h.prices.mul_right ((budget f B c+4*S)*r^3)
  have hu := he.summable.tsum_le_tsum (fun z => h.marginal_arc z.property.1 hr hd) hh.summable
  rw [he.tsum_eq,hh.tsum_eq,← hp.intervalIntegral_add_eq 0 c,zero_add] at hu
  have hs := h.S_nonneg
  have hv := h.nonneg
  exact hu.trans (mul_le_mul_of_nonneg_right (add_le_add
    (capped_budget h.smooth h.profile h.root) le_rfl) (by positivity))

end Control
end DeGregorio.Fisher
