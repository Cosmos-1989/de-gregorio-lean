module
public import DeGregorio.TrueBalance
public import DeGregorio.MassScale

/-! # Uniform constants from the data at the restart time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

/-- The seven constants here depend only on the initial datum and
an initial strain bound. None depend on the terminal time. -/
structure Plan (f : ℝ → ℝ) (U : ℝ) where
  B : ℝ
  C : ℝ
  a : ℝ
  S : ℝ
  H : ℝ
  G : ℝ
  P : ℝ
  profile : Profile f B
  constant : 65536 ≤ C
  seed : 0 < a
  small : 2*B*a ≤ 1
  strain : 2*U^2 ≤ a*C
  slopes : ∀ z, f z = 0 → |deriv f z| ≤ S
  slope_one : 1 ≤ S
  slope_price : 8*S ≤ H
  test : testConstant C ≤ H
  pay : Tariff (Fourier.mean f) B G P

variable {f : ℝ → ℝ} {U R : ℝ}

theorem plan (hf : SmoothDatum f) (U : ℝ) : Nonempty (Plan f U) := by
  obtain ⟨B,p⟩ := profile_of_smooth hf
  obtain ⟨G,P,hp⟩ := tariff (Fourier.mean f) B
  let a := (2*B)⁻¹
  let C := max 65536 (2*U^2/a)
  let S := max 1 (supNorm (deriv f))
  let H := max (8*S) (testConstant C)
  have hb := p.pos
  have ha : 0 < a := inv_pos.mpr (mul_pos two_pos hb)
  refine ⟨⟨B,C,a,S,H,G,P,p,le_max_left _ _,ha,?_,?_,?_,le_max_left _ _,
    le_max_left _ _,le_max_right _ _,hp⟩⟩
  · exact (mul_inv_cancel₀ (mul_pos two_pos hb).ne').le
  · rw [mul_comm a C]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  intro z _
  exact (supNorm_bound hf.derivative.1.continuous hf.derivative.2 z).trans (le_max_right _ _)

namespace Plan

def threshold (p : Plan f U) := max (8192*p.C) (32*p.B)
def price (p : Plan f U) :=
  |energy f| + (10*(p.B*(2*π))^2 + p.B*(2*π))/6 + (1+fee p.P p.S * p.H)

variable (p : Plan f U)

theorem H_one : 1 ≤ p.H := by linarith only [p.slope_one,p.slope_price]
theorem threshold_ge : 1024 ≤ p.threshold := by
  exact le_trans (by linarith only [p.constant]) (le_max_left _ _)

theorem price_pos : 0 < p.price := by
  have hb := p.profile.pos
  have hf := fee_pos p.pay.constant p.slope_one
  have hh := zero_lt_one.trans_le p.H_one
  unfold price
  positivity

theorem price_le (hr : p.threshold ≤ R) {T : ℝ} (ht : T ≤ 1) :
    energy f + allowance f (cutoff R) + T*(1+fee p.P p.S*(p.H*size R)) ≤
      p.price * size R := by
  have h₀ := p.threshold_ge.trans hr
  have h₁ : 1 ≤ R := by linarith
  have hv := size_one h₁
  have h₂ := log_le_size h₁
  unfold L at h₂
  have hk := cutoff_fine h₀
  have h₃ := allowance_le p.profile p.profile.slopes.2
    (show cutoff R ∈ Icc 0 1 from ⟨hk.pos.le,by linarith only [hk.cap]⟩)
  rw [cutoff_log] at h₃
  have h₄ : 2-log (cutoff R) ≤ 10*size R := by
    rw [cutoff_log]
    linarith only [h₂]
  rw [cutoff_log] at h₄
  have hf := fee_pos p.pay.constant p.slope_one
  have hb := mul_pos p.profile.pos two_pi_pos
  have hh := zero_lt_one.trans_le p.H_one
  have hl := zero_lt_one.trans_le hv
  have ha := mul_le_of_le_one_left
    (show 0 ≤ 1+fee p.P p.S*(p.H*size R) by positivity) ht
  unfold price
  linarith only [ha,hv,h₃,le_abs_self (energy f),
    le_mul_of_one_le_right (abs_nonneg (energy f)) hv,
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg (p.B*(2*π))),le_mul_of_one_le_right hb.le hv]

end Plan
end DeGregorio.Material
