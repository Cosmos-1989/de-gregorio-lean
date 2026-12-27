module
public import DeGregorio.TubeTransfer

/-! # Local mass tests from the actual ordered dissipation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

def steps (a : ℝ) := ⌈log 4+1-log a⌉₊

def cost (a γ : ℝ) := 2*factor (steps a)/(a*√γ)

theorem cost_pos {a γ : ℝ} (ha : 0 < a) (hg : 0 < γ) : 0 < cost a γ :=
  div_pos (mul_pos two_pos (factor_pos _)) (mul_pos ha (sqrt_pos.mpr hg))

structure AtZero (w v : ℝ → ℝ) (z K R a γ σ : ℝ) : Prop where
  true_cont : Continuous w
  test_cont : Continuous v
  per : Function.Periodic v (2*π)
  finite : dissipation v ≠ ⊤
  core : Core (current v z) a γ σ
  short : a ≤ 2*π
  k : 0 ≤ K
  r : 0 < R
  loss : Loss w v z K R

namespace AtZero
variable {w v : ℝ → ℝ} {z K R a γ σ : ℝ} (h : AtZero w v z K R a γ σ)
include h

theorem tested {l : ℝ} (hl : 3*a ≤ l) (hu : l ≤ 2) :
    Shell.testedMass w z l ≤ cost a γ*√(dissipation v).toReal * l^2*√l + K*(l^2/R) := by
  have ha := h.core.length
  have hl' : 0 < l := by linarith
  have hn : log (2*l)+1-log a ≤ (steps a:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    linarith only [log_le_log (by positivity : 0 < 2*l) (by linarith only [hu] : 2*l ≤ 4)]
  have hb := mass_bound h.per h.finite h.core h.short hl hn
  refine (mass_loss h.true_cont h.test_cont h.k h.r ⟨hl',hu⟩ h.loss).trans
    (add_le_add_left (hb.trans_eq ?_) _)
  unfold cost price
  ring

theorem test {d D N : ℝ} (hd : 3*a ≤ d) (he : (dissipation v).toReal ≤ D)
    (hc : cost a γ ≤ K*N) : Shell.Test w z K R d D N := by
  intro t ht hh
  have hp := cost_pos h.core.length h.core.slope
  have hi := mul_le_mul hc (sqrt_le_sqrt he) (sqrt_nonneg _) (hp.le.trans hc)
  have hv := mul_le_mul_of_nonneg_right hi (mul_nonneg (sq_nonneg t) (sqrt_nonneg t))
  linarith only [h.tested (hd.trans hh.le) (by linarith [ht.2]),hv]

end AtZero

theorem steps_log {a R : ℝ} (hr : 1 ≤ R) (hs : (R^4)⁻¹ ≤ a) :
    (steps a:ℝ) ≤ 5+4*log R := by
  have hp := zero_lt_one.trans_le hr
  have hl := log_le_log (by positivity : 0 < (R^4)⁻¹) hs
  rw [log_inv,log_pow,Nat.cast_ofNat] at hl
  by_cases hn : 0 ≤ log 4 + 1 - log a
  · have he := Nat.ceil_lt_add_one hn
    unfold steps
    linarith only [he,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  rw [steps,Nat.ceil_eq_zero.mpr (not_le.mp hn).le,Nat.cast_zero]
  linarith [log_nonneg hr]

end DeGregorio.Tube
