module
public import DeGregorio.SobolevEnergy

/-! # A logarithmic continuation estimate without assumptions on the zero set -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Energy Fourier

theorem average_derivative {f : ℝ → ℝ} (hf : SmoothDatum f) :
    (∫ x in (0:ℝ)..2*π, deriv f x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
      ((contDiff_infty_iff_deriv.mp hf.1).1 x).hasDerivAt)
    (hf.derivative.1.continuous.intervalIntegrable _ _),
    show f (2*π) = f 0 by simpa using hf.2 0, sub_self]

theorem lower_order {f : ℝ → ℝ} (hf : SmoothDatum f) :
    Fisher.energy f 0 (2*π) ≤ square f :=
  (poincare hf.derivative (average_derivative hf)).trans
    ((poincare hf.derivative.derivative (average_derivative hf.derivative)).trans
      (le_add_of_nonneg_left (nonneg f)))

def cost (f : ℝ → ℝ) := 36*(1+supNorm f)*(1+height f)

theorem cost_sup {f : ℝ → ℝ} (hf : SmoothDatum f) : supNorm f ≤ cost f := by
  have h := Fisher.sup_nonneg hf
  unfold cost
  linarith only [mul_nonneg h (height_ge f),height_ge f,h]

theorem strain {f q : ℝ → ℝ} (hf : SmoothDatum f)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert f q) (x : ℝ) :
    |q x| ≤ cost f := by
  have hn := square_nonneg f
  have h := add_pos_of_pos_of_nonneg one_pos hn
  have h' : 1 ≤ 1+square f := by linarith
  have e := Fisher.split_strain hf hq hp hh (inv_pos.mpr h) (inv_le_one_of_one_le₀ h') x
  rw [log_inv,neg_neg] at e
  have b : √(2*Fisher.energy f 0 (2*π)) * (2*√(1+square f)⁻¹) ≤ 4 := by
    rw [← mul_assoc, mul_comm _ (2:ℝ), mul_assoc, ← sqrt_mul
      (mul_nonneg (by norm_num) (Fisher.energy_nonneg f two_pi_pos.le))]
    have v : 2*Fisher.energy f 0 (2*π)*(1+square f)⁻¹ ≤ 2^2 := by
      rw [← div_eq_mul_inv,div_le_iff₀ h]
      linarith only [lower_order hf,hn]
    linarith only [(sqrt_le_iff.mpr ⟨by norm_num,v⟩)]
  have hw := Fisher.sup_nonneg hf
  unfold cost height
  linarith only [e,b,hw,log_nonneg h',mul_nonneg hw (log_nonneg h')]

theorem on_slice {w u : Field} {t : ℝ} (hw : Smooth w) (hu : Smooth u)
    (pw : Periodic w) (pu : Periodic u)
    (he : ∀ x, material u w t x = dx u t x*w t x) (hh : Hilbert (w t) (dx u t)) :
    ∃ d, HasDerivAt (fun s => log (1+height (w s))) d t ∧
      |d| ≤ 2232*(1+supNorm (w t)) := by
  have hf : SmoothDatum (w t) := ⟨hw.space t,pw t⟩
  have hg : SmoothDatum (u t) := ⟨hu.space t,pu t⟩
  have e : dt w t = rhs (u t) (w t) := funext fun x => eq_sub_of_add_eq (he x)
  have b := pairing_bound hg hf hh (fun r _ => (supNorm_bound hf.1.continuous hf.2 r).trans
    (cost_sup hf)) (fun r _ => strain hf hg.derivative.1.continuous hg.derivative.2 hh r)
  rw [← e] at b
  have hn := (Fisher.sup_nonneg hf).trans (cost_sup hf)
  obtain ⟨d,hd,bd⟩ := logarithmic hw (by positivity) b
  have hp := add_pos_of_pos_of_nonneg one_pos (height_ge (w t))
  refine ⟨_,(hd.const_add 1).log hp.ne',?_⟩
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  unfold cost at bd
  linarith only [bd]

end DeGregorio.Sobolev
