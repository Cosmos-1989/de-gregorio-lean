module
public import DeGregorio.TubeMass

/-! # Transfer from the auxiliary profile to the true tested mass -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

def Loss (w v : ℝ → ℝ) (z K R : ℝ) :=
  ∀ x, |x-z| ≤ 2 → min (|w x|) (|w x - v x|) ≤ K * |x-z| / R ∨
    (max (w x) 0 ≤ max (v x) 0 ∧ max (-w x) 0 ≤ max (-v x) 0)

theorem signed_loss {x y A : ℝ} (ha : 0 ≤ A)
    (h : min (|x|) (|x-y|) ≤ A ∨ (max x 0 ≤ max y 0 ∧ max (-x) 0 ≤ max (-y) 0)) :
    max x 0 ≤ max y 0+A ∧ max (-x) 0 ≤ max (-y) 0+A := by
  rcases h with h|h
  · have hp := le_max_left y (0:ℝ)
    have hn := le_max_left (-y) (0:ℝ)
    have ht := le_max_right y (0:ℝ)
    have hu := le_max_right (-y) (0:ℝ)
    rcases min_le_iff.mp h with he|he <;> obtain ⟨hl,hr⟩ := abs_le.mp he <;>
      constructor <;> apply max_le <;> linarith
  exact ⟨h.1.trans (le_add_of_nonneg_right ha),h.2.trans (le_add_of_nonneg_right ha)⟩

theorem mass_loss {w v : ℝ → ℝ} {z K R l : ℝ} (hw : Continuous w) (hv : Continuous v)
    (hk : 0 ≤ K) (hr : 0 < R) (hl : l ∈ Ioc (0:ℝ) 2) (h : Loss w v z K R) :
    Shell.testedMass w z l ≤ Shell.testedMass v z l + K*(l^2/R) := by
  have he (t : ℝ) (ht : t ∈ Icc 0 l) :
      Shell.neg (current w z) t + Shell.neg (turn (current w z)) t ≤
        (Shell.neg (current v z) t + Shell.neg (turn (current v z)) t) + (2*K/R)*t := by
    have hn : 0 ≤ K*t/R := div_nonneg (mul_nonneg hk ht.1) hr.le
    have h₁ : |z+t-z| = t := by rw [add_sub_cancel_left,abs_of_nonneg ht.1]
    have h₂ : |z+ -t-z| = t := by rw [add_sub_cancel_left,abs_neg,abs_of_nonneg ht.1]
    have ha := h (z+t) (h₁.le.trans (ht.2.trans hl.2))
    have hb := h (z+ -t) (h₂.le.trans (ht.2.trans hl.2))
    rw [h₁] at ha
    rw [h₂] at hb
    simp only [Shell.neg,current,turn,neg_neg]
    refine (add_le_add (signed_loss hn ha).2 (signed_loss hn hb).1).trans_eq ?_
    ring
  have hc {f : ℝ → ℝ} (hf : Continuous f) : Continuous (current f z) :=
    hf.comp (continuous_const.add continuous_id)
  have hd {f : ℝ → ℝ} (hf : Continuous f) : Continuous (turn (current f z)) :=
    ((hc hf).comp continuous_id.neg).neg
  have hi := (Shell.neg_cont (hc hw)).intervalIntegrable (μ:=volume) 0 l
  have hj := (Shell.neg_cont (hd hw)).intervalIntegrable (μ:=volume) 0 l
  have hu := (Shell.neg_cont (hc hv)).intervalIntegrable (μ:=volume) 0 l
  have ht := (Shell.neg_cont (hd hv)).intervalIntegrable (μ:=volume) 0 l
  have hm : IntervalIntegrable (fun t : ℝ => 2*K/R*t) volume 0 l :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hx := intervalIntegral.integral_mono_on hl.1.le (hi.add hj) ((hu.add ht).add hm) he
  rw [tested_eq,tested_eq]
  unfold mass
  rw [← intervalIntegral.integral_add hi hj,← intervalIntegral.integral_add hu ht]
  refine hx.trans_eq ?_
  rw [intervalIntegral.integral_add (hu.add ht) hm,intervalIntegral.integral_const_mul,integral_id]
  ring

end DeGregorio.Tube
