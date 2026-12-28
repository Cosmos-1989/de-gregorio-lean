module
public import DeGregorio.HalfBand
public import DeGregorio.MassScale

/-! # A quarter power suffices to integrate the error -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Line Flux


variable {f q : ℝ → ℝ} {P K R W : ℝ}

theorem quarter (h : Test f P) (k : Half f K)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert f q)
    (x y : ℝ) (hd : |x-y| ≤ 1) :
    |q x - q y| ≤ 80*K*√(√|x-y|) := by
  by_cases he : x = y
  · simp [he]
  have hr := abs_pos.mpr (sub_ne_zero.mpr he)
  have hi := (h.step x y).half_estimate (k.step x y)
    (W:=K*√|x-y|) (fun t => by
      rw [stepDiff]
      simpa only [add_sub_add_right_eq_sub] using
        k.modulus (x+t) (y+t) (by rwa [add_sub_add_right_eq_sub]))
    hr hd 0
  rw [h.transform_step] at hi
  have hs := sqrt_log (sqrt_pos.mpr hr) (sqrt_le_one.mpr hd)
  rw [log_sqrt hr.le,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos hr.le hd) two_pos.le)] at hs
  apply Fisher.scale_back
  rw [mul_sub,Fisher.transform_eq h hq hp hh,Fisher.transform_eq h hq hp hh]
  have hl := mul_nonneg (sqrt_nonneg |x-y|) (neg_nonneg.mpr (log_nonpos hr.le hd))
  linarith only [hi,mul_le_mul_of_nonneg_left hs k.nonneg,mul_nonneg k.nonneg hl]

theorem uniform (h : Test f P) (hr : 1 ≤ R) (k : Half f (K*R))
    (hwa : 0 ≤ W) (hw : ∀ x, |f x| * L R ≤ W)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert f q)
    (x : ℝ) : |q x| ≤ 4*K + 36*W := by
  have hr' := zero_lt_one.trans_le hr
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have ht := zero_lt_one.trans_le hl
  have hi := h.half_estimate k (fun t => (le_div_iff₀ ht).mpr (hw t))
    (a:=(R^2)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hr)) x
  rw [sqrt_inv,sqrt_sq hr'.le,log_inv,neg_neg,log_pow] at hi
  norm_num at hi
  apply Fisher.scale_back
  rw [Fisher.transform_eq h hq hp hh]
  refine hi.trans ?_
  have h₁ : W/L R ≤ W := div_le_self hwa hl
  have h₂ : W/L R * (1+log R) = W := div_mul_cancel₀ W ht.ne'
  have h₃ : 4*(K*R)*R⁻¹ = 4*K := by field_simp
  linarith only [h₁,h₂,h₃,hwa]

theorem bracket_quarter (h : Test f P) (k : Half f K)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert f q)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    |bracket q x r| ≤ 2*(80*K*√(√r)) := by
  refine bracket_estimate hq hr.1 (fun b hb => ?_)
  have hi {a : ℝ} (ha : |a-b| ≤ r) : |q a-q b| ≤ 80*K*√(√r) :=
    (quarter h k hq hp hh a b (ha.trans hr.2)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sqrt_le_sqrt ha))
        (mul_nonneg (by norm_num) k.nonneg))
  have hl := hr.1
  exact ⟨hi (abs_le.mpr ⟨by linarith [hb.1,hb.2],by linarith [hb.1]⟩),
    hi (abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩)⟩

theorem bracket_uniform (hq : Continuous q) (hb : ∀ x, |q x| ≤ P)
    {r : ℝ} (hr : 0 < r) (x : ℝ) : |bracket q x r| ≤ 2*(P+P) :=
  bracket_estimate hq hr (fun _ _ =>
    ⟨(abs_sub _ _).trans (add_le_add (hb _) (hb _)),
      (abs_sub _ _).trans (add_le_add (hb _) (hb _))⟩)

end DeGregorio.Material
