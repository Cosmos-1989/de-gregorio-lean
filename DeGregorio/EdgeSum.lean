module
public import DeGregorio.EdgeIntegral
public import DeGregorio.LogWeight

/-! # Summing the endpoint strips over the countable zero complement -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {f : ℝ → ℝ} {c S W Y r s K₀ K₁ : ℝ}
  (g : LevelBounds f c S K₀ K₁) (hu : level f c K₀ K₁ ≤ Y)

include g

theorem k_one : 1 ≤ K₁ := by
  have he := g.factor
  unfold coefficient at he
  linarith only [he,g.data.S_nonneg,charges_nonneg f c]

include hu

theorem funds_le :
    budget f (curvature f) c + 4*chargeSum f c ≤ 2*K₁*Y := by
  have he := g.factor
  have ht := g.one.trans hu
  have hn := g.data.S_nonneg
  have hb := g.available.trans hu
  have hk := k_one g
  unfold coefficient at he
  linarith only [he,ht,hn,hb,hk,charges_nonneg f c,
    le_mul_of_one_le_right (zero_le_one.trans hk) ht,
    le_mul_of_one_le_left (zero_le_one.trans ht) hk]

theorem hit_period (hw : 1 ≤ W) (hs : |s| ≤ r) :
    (∫ x in (0:ℝ)..2*π, hit W f s x) ≤
      8*K₁*Y*W*weight Y r*r^3 := by
  have h := g.data
  have hi := (hit_cont h.smooth.1.continuous W s).intervalIntegrable (μ:=volume) c (c+2*π)
  have he := sum_integrals h.smooth.1.continuous h.smooth.2 h.root hi
    (fun _ hz => by simp [hit,clipped,hz])
  have hh := h.prices.mul_right (2*r^2 * min (Y*r) W)
  have hv := he.summable.tsum_le_tsum (fun z => hit_arc h z.property.1 (zero_le_one.trans hw)
    (g.available.trans hu) hs) hh.summable
  rw [he.tsum_eq,hh.tsum_eq,← (hit_periodic h.smooth.2 W s).intervalIntegral_add_eq 0 c,
    zero_add] at hv
  apply hv.trans
  have hy := g.one.trans hu
  have hp := zero_lt_one.trans_le hy
  have hk := zero_lt_one.trans_le (k_one g)
  have hr := (abs_nonneg _).trans hs
  have ht := zero_lt_one.trans_le hw
  have ha := (add_le_add (capped_budget h.smooth h.profile h.root) le_rfl).trans (funds_le g hu)
  exact (mul_le_mul ha (mul_le_mul_of_nonneg_left (clip_weight hy hw hr)
    (show 0 ≤ 2*r^2 by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

theorem two_edges (hw : 1 ≤ W) (hr : 0 < r) :
    (∫ x in (0:ℝ)..2*π, hit W f r x + hit W f (-r) (x+r)) ≤
      16*K₁*Y*W*weight Y r*r^3 := by
  have hf := g.data.smooth
  have hi := hit_cont hf.1.continuous W r
  have hj := hit_cont hf.1.continuous W (-r)
  have hj' : Continuous (fun x => hit W f (-r) (x+r)) := by fun_prop
  have ht := (hit_periodic hf.2 W (-r)).intervalIntegral_add_eq r 0
  rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _)
    (hj'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (hit W f (-r)),zero_add,add_comm (2*π) r,ht,zero_add]
  linarith only [hit_period g hu hw (abs_of_pos hr).le,
    hit_period g hu hw (show |-r| ≤ r by rw [abs_neg,abs_of_pos hr])]

end DeGregorio.Crossing
