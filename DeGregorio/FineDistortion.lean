module
public import DeGregorio.IntegratedCharge

/-! # A material interval controlled by the history at its endpoint -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material StrainTime Flow


variable {w u X : Field} {V : ℝ → ℝ} {T z R C k r : ℝ}

theorem small_radius {N : ℝ} (hn : 1 ≤ N) (hk : 4 ≤ k) :
    0 < radius N k ∧ radius N k ≤ 1/16 := by
  have hp := zero_lt_one.trans_le hn
  have ht : 0 < k := by linarith
  unfold radius
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  exact (show (16:ℝ) ≤ k^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg k) hn)

theorem span_denom {Q : ℝ → ℝ} (hq : 0 < Q T) (t : ℝ) :
    Q T * span Q T t ≤ 2*U T (Q T) t := by
  rw [span,mul_add,mul_inv_cancel₀ hq.ne',U]
  linarith only

theorem fine (e : Expansion w u X T z) (hz : w 0 z = 0)
    (i : Improved u X T z R C V) (hr : 1024 ≤ R) (hq : dx u T (X T z) ≤ 48*R)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hc : 1 ≤ C) (hk : 8192*C*L R^3 ≤ k) (hk' : 4 ≤ k)
    (ha : 0 ≤ r) (hd : dx X T z * r ≤
      radius (inverseScale (base R) (along X (dx u) z) V T) k) :
    Band X T z r := by
  let Q := along X (dx u) z
  let N := inverseScale (base R) Q V T
  have h := from_flow e.flow hz e.active
  have hT := e.flow.time
  have hf := right_mem_Icc.mpr hT
  have hs := inverse_bounds h (by linarith : 1 ≤ R) hn
  have hb := small_radius hs.1 hk'
  have hp : 0 < Q T := h.positive T hf
  have hj := e.flow.jac_pos z
  have hg := zero_lt_one.trans_le (h.history_ge hn T hf)
  have hm := e.flow.final.hu.space_smooth.along e.flow.final.smooth
  refine (transfer e.flow ha ?_).1
  intro y hy hx
  refine le_trans (intervalIntegral.integral_mono_on hT
    (((hm y).sub (hm z)).abs.intervalIntegrable _ _)
    ((toll_cont h hv R C k).intervalIntegrable_of_Icc hT) ?_)
    (toll_integral h (by linarith only [e.brief]) hr hq hv hn hc hk)
  intro t ht
  have hu := U_one hp.le ht.2
  have hh := e.estimate ht ((mul_le_mul_of_nonneg_left hy hj.le).trans hd) (hx t ht)
  have he : |X t y-X t z| ≤ 1/4 := by
    have hle := div_le_self (zero_le_one : (0:ℝ) ≤ 1) (one_le_pow₀ hu (n:=2))
    have hp' : 0 < radius N k := hb.1
    have hx' := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*radius N k by positivity)
    change _ ≤ 4*radius N k*(1/U T (Q T) t^2) at hh
    linarith only [hh,hx',show radius N k ≤ 1/16 from hb.2]
  apply (i t ht _ he).trans
  unfold toll load
  rw [mul_assoc (C*L R^2)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (zero_le_one.trans hc)
    (sq_nonneg _))) le_rfl
  exact charge (by linarith only [hk']) hu hs.1 hp (h.span_pos hf ht.2)
    (span_denom hp t) (abs_nonneg _) hh (by linarith only [hr]) (hn t ht) hg hs.2.2

end DeGregorio.Boost
