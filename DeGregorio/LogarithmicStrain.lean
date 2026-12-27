module
public import DeGregorio.StrainSplit

/-! # Global strain bound with logarithmic dependence on the budget -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

theorem strain_algebra {E S W R Y : ℝ} (hw : 0 ≤ W) (hs : 0 ≤ S)
    (hy : 0 ≤ Y) (hr : 1 ≤ R) (hu : Y+4*S ≤ R) (he : E ≤ W*Y + 8*π*S^2) :
    √(2*E) ≤ 2*(1+W)*R := by
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 4*S) (by linarith : 4*S ≤ R) 2
  have hd : Y ≤ R^2 := by nlinarith only [hu,hs,hr]
  have hm : E ≤ W*R^2 + 2*R^2 := by
    linarith only [he,ht,mul_le_mul_of_nonneg_left hd hw,
      mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg S)]
  rw [sqrt_le_iff]
  exact ⟨by positivity,by linarith only [hm,mul_nonneg hw (sq_nonneg R),sq_nonneg (W*R)]⟩

theorem Control.strain_bound {f q : ℝ → ℝ} {B c S R : ℝ} (h : Control f B c S)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert f q)
    (hr : 1 ≤ R) (hu : budget f B c+4*S ≤ R) (x : ℝ) :
    |q x| ≤ 36*(1+supNorm f)*(1+log R) := by
  have hw := sup_nonneg h.smooth
  have hv := strain_algebra hw h.S_nonneg h.nonneg hr hu h.square_period
  have hR := zero_lt_one.trans_le hr
  have ha : R⁻¹^2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
  have hd := split_strain h.smooth hq hp hh (by positivity) ha x
  rw [sqrt_sq (by positivity),log_pow,log_inv,Nat.cast_ofNat] at hd
  have he := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2*R⁻¹ by positivity)
  rw [show 2*(1+supNorm f)*R*(2*R⁻¹) = 4*(1+supNorm f) by field_simp; ring] at he
  linarith only [he,hd,log_nonneg hr,mul_nonneg hw (log_nonneg hr)]

end DeGregorio.Fisher
