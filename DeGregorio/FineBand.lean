module
public import DeGregorio.Contraction

/-! # A scale-dependent distortion estimate at a possibly contracting center -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

structure Fine (R b : ℝ) : Prop where
  level : 0 ≤ R
  pos : 0 < b
  cap : b ≤ 1/16
  small : 32768*R*√b ≤ 1

variable {w u X : Field} {T z R b τ a : ℝ}

/-- The relative Jacobian error improves as the square root of
the relative length, independently of the accumulated contraction. -/
theorem fine_band (h : RegularFlow w u X T) (ht : T ≤ 1)
    (m : Modulus u X T z R) (k : Fine R b)
    (htau : τ ∈ Icc 0 1) (ha : 0 ≤ a)
    (he : ∀ t ∈ Icc 0 T, dx X t z*a ≤ 2*b*τ^2) :
    Band X T z a ∧ ∀ y, |y-z| ≤ a →
      |dx X T y - dx X T z| ≤ τ/16*dx X T z := by
  have hp := k.pos
  have hr := k.level
  have hv := htau.1
  have hu : τ^2 ≤ 1 := pow_le_one₀ htau.1 htau.2
  have hh (y : ℝ) (hy : |y-z| ≤ a)
      (hx : ∀ t ∈ Icc 0 T, |X t y-X t z| ≤ 2 * dx X t z * |y-z|) :
      (∫ t in (0:ℝ)..T, |dx u t (X t y)-dx u t (X t z)|) ≤ τ/32 := by
    have hl (t : ℝ) (hd : t ∈ Icc 0 T) :
        |dx u t (X t y)-dx u t (X t z)| ≤ τ/32 := by
      have hj := (h.shrink hd).jac_pos z
      have hs : |X t y-X t z| ≤ 4*b*τ^2 := by
        linarith only [hx t hd,he t hd,mul_le_mul_of_nonneg_left hy hj.le]
      have hs' : |X t y-X t z| ≤ 1/4 := by
        linarith only [hs,k.cap,mul_le_mul_of_nonneg_left hu hp.le]
      have h₁ := sqrt_le_sqrt hs
      rw [sqrt_mul (by positivity),sqrt_mul (by norm_num),sqrt_sq hv,
        show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq two_pos.le]] at h₁
      linarith only [m.half hr hd hs',mul_le_mul_of_nonneg_left h₁ hr,
        mul_le_mul_of_nonneg_right k.small hv]
    have hc := h.final.hu.space_smooth.along h.final.smooth
    have hi := intervalIntegral.integral_mono_on h.time
      (((hc y).sub (hc z)).abs.intervalIntegrable (μ:=volume) 0 T) intervalIntegrable_const hl
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
    exact hi.trans (mul_le_of_le_one_left (by positivity) ht)
  have hb := (transfer h ha (z:=z) (fun y hy hx =>
    (hh y hy hx).trans (by linarith only [htau.2]))).1
  refine ⟨hb,fun y hy => ?_⟩
  have hs := hh y hy (by
    intro t hd
    exact ((hb.shrink hd.2 ha le_rfl).image (h.shrink hd) hy).2)
  have hl := h.jac_close (by positivity : 0 ≤ τ/32) (by linarith only [htau.2])
    ((h.log_separation z y).trans hs)
  linarith only [hl]

end DeGregorio.Material
