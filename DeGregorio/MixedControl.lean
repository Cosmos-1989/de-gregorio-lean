module
public import DeGregorio.AppliedCost

/-! # The mixed comparison for a separated family of physical profiles -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Mixed Material


structure Family {ι : Type*} (d : Division ι) (f : ℝ → ℝ)
    (G : ℝ × ℝ → ℝ) (r C A V : ℝ) : Prop where
  separated : d.Separation f G (2*A)
  period : Function.Periodic f (2*π)
  high : 1 ≤ r
  cost : 1 ≤ A
  signal : 0 ≤ V
  compact : ∀ ε, direction ε → ∀ i,
    Scale.Compact (d.ray f ε i) r (4*C*L r*√V) (8*π)

namespace Family
variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
  {r C A V ε : ℝ} (h : Family d f G r C A V)
include h

theorem profiles (he : direction ε) :
    Scale.Family d.center (d.ray f ε) r (4*C*L r*√V) (2*A) (8*π) :=
  h.separated.family h.period he (h.compact _ he)

variable [Fintype ι] [DecidableEq ι]

theorem comparison :
    rectangular d.center (d.ray f (-1)) (d.ray f 1) ≤
      151/(100*π) * (localD (d.ray f (-1)) + localD (d.ray f 1)) +
      multiplicity (Fintype.card ι)*fee C * Closure.error r A V := by
  have he := Scale.terminal_comparison (f:=d.ray f (-1)) (g:=d.ray f 1) (A:=2*A) (U:=1) (C:=4*C*L r) d.center_mem h.high length_ge
    h.signal (by rw [one_mul]; exact h.profiles left) (by rw [one_mul]; exact h.profiles right)
  rw [mul_assoc (multiplicity _)]
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (applied_cost h.high h.cost h.signal C) (multiplicity_nn _)))

theorem absorbed :
    rectangular d.center (d.ray f (-1)) (d.ray f 1) -
      99/100 * (localD (d.ray f (-1)) + localD (d.ray f 1)) ≤
        multiplicity (Fintype.card ι)*fee C * Closure.error r A V := by
  have hn (v : ι → ℝ → ℝ) : 0 ≤ localD v :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hh : 151/(100*π) ≤ (99:ℝ)/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pi_gt_three]
  have hv := mul_le_mul_of_nonneg_right hh
    (add_nonneg (hn (d.ray f (-1))) (hn (d.ray f 1)))
  linarith only [h.comparison,hv]

end Family
end DeGregorio.Local
