module
public import DeGregorio.CenterCover
public import DeGregorio.StrainBounds

/-! # A common spatial coefficient for all the tests at one root -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


theorem factor_bound (m : ℝ) {R : ℝ} (hr : 1 ≤ R) :
    Shell.factor m (48*R) ≤ (|m|+32)*L R := by
  have hp := zero_lt_one.trans_le hr
  have hm := log_le_log (show 0 < 1+2*(48*R) by positivity)
    (show 1+2*(48*R) ≤ 97*R by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hm
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 97)
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have hu : √(2*(1+2*log (1+2*(48*R)))) ≤ 30*L R := by
    rw [sqrt_le_iff]
    unfold L
    constructor
    · linarith only [log_nonneg hr]
    nlinarith only [hm,he,log_nonneg hr,sq_nonneg (log R)]
  unfold Shell.factor
  linarith only [hu,le_mul_of_one_le_right (abs_nonneg m) hl,hl]

theorem rescale_test {w v : ℝ → ℝ} {z K R b γ σ H N : ℝ}
    (h : Tube.AtZero w v z K R b γ σ)
    (hk : 48*K ≤ H) (he : Tube.cost b γ ≤ H*N) :
    Shell.Test w z H (48*R) (3*b) (Ray.dissipation v).toReal N := by
  intro t ht hd
  have hr := h.r
  have hu := h.tested hd.le (by linarith only [ht.2])
  have hv := mul_le_mul_of_nonneg_right he
    (show 0 ≤ √(Ray.dissipation v).toReal*t^2*√t by positivity)
  have hb : K*(t^2/R) ≤ H*(t^2/(48*R)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg t)]
  linarith only [hu,hv,hb]

namespace Seed

section
variable {f : ℝ → ℝ} {U z R : ℝ} {p : Plan f U} (d : Seed p z)

def weight (W : ℝ) (n : ℕ) :=
  48*d.outer + d.outer/√(gamma (f:=f) (z:=z)) + |W| +
    2*(n:ℝ)*(|Fourier.mean f|+32)

theorem weight_bounds (W : ℝ) (n : ℕ) :
    48*d.outer ≤ d.weight W n ∧
    d.outer/√(gamma (f:=f) (z:=z)) ≤ d.weight W n ∧
    |W|+2*(n:ℝ)*(|Fourier.mean f|+32) ≤ d.weight W n := by
  have hp := zero_lt_one.trans_le d.outer_one
  have hj : 0 ≤ d.outer/√(gamma (f:=f) (z:=z)) := by positivity
  have hk : 0 ≤ 2*(n:ℝ)*(|Fourier.mean f|+32) := by positivity
  unfold weight
  constructor
  · linarith only [hj,hk,abs_nonneg W]
  exact ⟨by linarith only [hk,abs_nonneg W,hp],by linarith only [hp,hj]⟩

theorem lift_cover (hr : d.threshold ≤ R) (W : ℝ) (n : ℕ) :
    48*(d.outer*L R^3) ≤ d.weight W n * L R^3 ∧
    W+2*(n:ℝ)*Shell.factor (Fourier.mean f) (48*R) ≤ d.weight W n * L R^3 := by
  have hs := d.scale hr
  have hl := hs.log_one
  have hp := hs.log_pos
  have hu := d.weight_bounds W n
  refine ⟨?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu.1 (by positivity)
  have hv := factor_bound (Fourier.mean f) (by linarith only [hs.big] : 1 ≤ R)
  have hn : 0 ≤ 2*(n:ℝ) := by positivity
  have hb := mul_le_mul_of_nonneg_left hv hn
  have h₁ := mul_le_mul_of_nonneg_right hu.2.2 hp.le
  have hw := zero_lt_one.trans_le d.outer_one
  have h₂ := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 3 ≠ 0))
    (show 0 ≤ d.weight W n by linarith only [hu.1,hw])
  linarith only [hb,h₁,h₂,le_abs_self W,le_mul_of_one_le_right (abs_nonneg W) hl]

end
end Seed
end DeGregorio.Material
