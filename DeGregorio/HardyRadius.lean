module
public import DeGregorio.HardyLine
public import DeGregorio.FisherLevel

/-! # Returning to the Sobolev cutoff at a possibly degenerate zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher

def radius (H s : ℝ) := min 1 s / H^4

variable {s B H : ℝ}

theorem radius_properties (hh : 0 < H) (hb : 0 < B) (hm : B ≤ H^4) (hs : 0 ≤ s) :
    0 ≤ radius H s ∧ radius H s ≤ s/B ∧ (radius H s = 0 → s = 0) := by
  refine ⟨div_nonneg (le_min zero_le_one hs) (by positivity),?_,?_⟩
  · exact div_le_div₀ hs (min_le_right _ _) hb hm
  · intro he
    by_contra h
    have : 0 < radius H s := div_pos (lt_min one_pos (hs.lt_of_ne (Ne.symm h))) (by positivity)
    exact this.ne' he

theorem entropy_low (hs : 0 < s) (hl : s ≤ 1) : s * |log s| ≤ 1 := by
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hu
  rw [abs_of_nonpos (log_nonpos hs.le hl)]
  apply (mul_le_mul_of_nonneg_left (hu.trans (sub_le_self _ zero_le_one)) hs.le).trans_eq
  exact mul_inv_cancel₀ hs.ne'

theorem entropy_high (hs : 0 < s) :
    s * |log s| ≤ 1+s^2 ∧ s * |log (min 1 s)| ≤ 1 := by
  rcases le_total s 1 with hl|hl
  · rw [min_eq_right hl]
    exact ⟨(entropy_low hs hl).trans (le_add_of_nonneg_right (sq_nonneg _)),entropy_low hs hl⟩
  · rw [min_eq_left hl,log_one,abs_zero,mul_zero,abs_of_nonneg (log_nonneg hl)]
    refine ⟨?_,zero_le_one⟩
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hs) hs.le]

theorem radius_log (hs : 0 ≤ s) (hh : 1 ≤ log H) (hh' : 0 < H)
    (hb : 1 ≤ B) (hl : log B ≤ 25*log H) :
    2*s*(5+|log (s/B)|+|log (radius H s)|) ≤ 4+2*s^2+68*s*log H := by
  rcases hs.eq_or_lt with h|hs
  · rw [← h]; norm_num
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hn := lt_min one_pos hs
  rw [radius,log_div hs.ne' hb'.ne',log_div hn.ne' (pow_ne_zero 4 hh'.ne'),log_pow,
    Nat.cast_ofNat]
  have hp := abs_sub (log s) (log B)
  rw [abs_of_nonneg (log_nonneg hb)] at hp
  have hq := abs_sub (log (min 1 s)) (4*log H)
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*log H)] at hq
  linarith only [mul_le_mul_of_nonneg_left hp hs.le,mul_le_mul_of_nonneg_left hq hs.le,
    entropy_high hs,mul_le_mul_of_nonneg_left hl hs.le,mul_le_mul_of_nonneg_left hh hs.le]

theorem norm_power {f : ℝ → ℝ} {K₀ : ℝ} (hk : exp 1 ≤ K₀) :
    curvature f ≤ (K₀+norm3 f)^4 ∧ log (curvature f) ≤ 25*log (K₀+norm3 f) := by
  have ho : 2 ≤ K₀ := by linarith [add_one_le_exp 1]
  have hh : 2 ≤ K₀+norm3 f := ho.trans (le_add_of_nonneg_right (norm3_nonneg f))
  have ht : 2^3 ≤ (K₀+norm3 f)^3 := pow_le_pow_left₀ (by norm_num) hh 3
  constructor
  · rw [pow_succ,curvature]
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ K₀+norm3 f by linarith),
      ho,norm3_nonneg f]
  · have hu := log_le_log (show 0 < curvature f by linarith [curvature_ge f])
      (show curvature f ≤ 8*curvature f by linarith [curvature_ge f])
    linarith only [log_payment hk f,hu,le_abs_self (log (8*curvature f))]

end DeGregorio.Hardy
