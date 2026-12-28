module
public import DeGregorio.AdaptiveTest
public import DeGregorio.RoughSource

/-! # Paying for the history with a rough bound on the total signal -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow StrainTime


def fineSize (R : ℝ) := R^(134/135:ℝ) * L R^50

namespace Seed

variable {f : ℝ → ℝ} {U z R W C B : ℝ} {n : ℕ} {p : Plan f U} (d : Seed p z)

def fineBudget (B R : ℝ) := (d.allowance+B)*L R^18

def fineConstant (W C B : ℝ) (n : ℕ) :=
  108*d.fineWeight W C n^2*(d.allowance+B)^2

theorem fine_nonneg (W C B : ℝ) (n : ℕ) : 0 ≤ d.fineConstant W C B n := by
  unfold fineConstant
  positivity

theorem budget_lift (hr : d.threshold ≤ R) (hb : 0 ≤ B) :
    d.budget R ≤ d.fineBudget B R ∧ B*roughSize R ≤ d.fineBudget B R * base R^144 := by
  have hh := d.scale hr
  have hl := hh.log_pos
  have hp := zero_lt_one.trans_le d.allowance_one
  have ht : 1 ≤ R := by linarith only [hh.big]
  refine ⟨mul_le_mul (le_add_of_nonneg_right hb) (pow_le_pow_right₀ hh.log_one (by decide))
    (by positivity) (by positivity),?_⟩
  rw [show base R^144 = R^(16/15:ℝ) by rw [base_pow ht]; norm_num, fineBudget,roughSize]
  have hu := hh.level
  linarith only [show 0 ≤ d.allowance*L R^18*R^(16/15:ℝ) by positivity]

theorem fine_size (hr : d.threshold ≤ R) (hb : 0 ≤ B) :
    let H := d.fineBudget B R
    12*(d.fineWeight W C n*L R^7)^2*(2*H+(6*H+H^2))*base R^134 ≤
      d.fineConstant W C B n*fineSize R := by
  intro H
  have ha : 1 ≤ H := (d.budget_one hr).trans (d.budget_lift hr hb).1
  have he : 2*H+(6*H+H^2) ≤ 9*H^2 := by nlinarith only [ha]
  have ht : 1 ≤ R := by linarith only [(d.scale hr).big]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 12*(d.fineWeight W C n*L R^7)^2 by positivity))
    (pow_nonneg (zero_le_one.trans (base_one ht)) 134)).trans_eq ?_
  rw [base_pow ht 134,Nat.cast_ofNat]
  unfold fineConstant fineSize H fineBudget
  ring

end Seed
end DeGregorio.Material
