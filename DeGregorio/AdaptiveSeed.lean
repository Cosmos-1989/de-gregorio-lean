module
public import DeGregorio.FineDistortion
public import DeGregorio.ShellTrial

/-! # Placing the new interval inside both cutoffs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow Boost StrainTime


namespace Seed

section
variable {f : ℝ → ℝ} {U z R C N q J : ℝ} {p : Plan f U} (d : Seed p z)
    (hr : d.threshold ≤ R) (hc : 1 ≤ C)

def gain (C : ℝ) := d.C + 8192*C
def divisor (C R : ℝ) := d.gain C*L R^3

include hr hc

theorem divisor_bounds :
    8192*C*L R^3 ≤ d.divisor C R ∧ 4 ≤ d.divisor C R ∧
    d.C ≤ d.divisor C R ∧ L R ≤ d.divisor C R := by
  have hs := d.scale hr
  have hl := hs.log_one
  have hp := hs.constant
  have hg : 1 ≤ d.gain C := by unfold gain; linarith only [hc,hp]
  have h₁ : d.gain C ≤ d.divisor C R :=
    le_mul_of_one_le_right (zero_le_one.trans hg) (one_le_pow₀ hl)
  have h₂ : L R^3 ≤ d.divisor C R :=
    le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hl) _) hg
  have h₃ : L R ≤ L R^3 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ (3:ℕ))
  refine ⟨mul_le_mul_of_nonneg_right (show 8192*C ≤ d.gain C by unfold gain; linarith)
    (pow_nonneg (zero_le_one.trans hl) _),?_,?_,h₃.trans h₂⟩ <;>
    unfold gain at h₁ <;> linarith only [h₁,hc,hp]

theorem adaptive_fits (hn : 1 ≤ N) (hq : R ≤ N*q^2)
    (hj : 0 < J) (hu : q^2 ≤ 2*U^2*J) :
    let b := Boost.radius N (d.divisor C R)
    b / J ≤ d.a/R ∧ b ≤ 1/L R^2 := by
  have hs := d.scale hr
  have ha := hs.level
  have hl := hs.log_pos
  have hp := d.pos
  have hk := d.divisor_bounds hr hc
  have ht : 1 ≤ d.divisor C R := by linarith only [hk.2.1]
  have hK := zero_lt_one.trans_le ht
  have hN := zero_lt_one.trans_le hn
  have hg : d.C ≤ d.divisor C R^2 :=
    hk.2.2.1.trans (by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ (2:ℕ)))
  have hb := d.first.trans (mul_le_mul_of_nonneg_left hg hp.le)
  have he := hq.trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right hb hj.le)) hN.le)
  unfold Boost.radius
  dsimp only
  constructor
  · field_simp
    linarith only [he]
  exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ hl.le hk.2.2.2 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) hn))

end
end Seed
end DeGregorio.Material
