module
public import DeGregorio.TubeTest
public import DeGregorio.ShellCenter

/-! # The sign and gap on the testing segment -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

/- The sign on the right may be negative. The strip is placed on the
positive side, between two and three times the chosen gap length. -/
structure Core (f : ℝ → ℝ) (a γ σ : ℝ) : Prop where
  cont : Continuous f
  length : 0 < a
  slope : 0 < γ
  direction : Moment.direction σ
  plus : ∀ t ∈ Icc 0 (4*a), γ*t ≤ f (σ*t)
  minus : ∀ t ∈ Icc 0 (4*a), f (-(σ*t)) ≤ -(γ*t)

def turn (f : ℝ → ℝ) (x : ℝ) := -f (-x)
def density (f : ℝ → ℝ) (x : ℝ) := ENNReal.ofReal (Shell.pos f x) * D (outgoing f x)

namespace Core
variable {f : ℝ → ℝ} {a γ σ t l : ℝ} (h : Core f a γ σ)
include h

theorem reverse : Core (turn f) a γ σ := by
  refine ⟨(h.cont.comp continuous_id.neg).neg,h.length,h.slope,h.direction,?_,?_⟩
  · exact fun x hx => le_neg.mpr (h.minus x hx)
  intro x hx
  rw [turn,neg_neg]
  exact neg_le_neg (h.plus x hx)

theorem test_height (ht : t ∈ Icc (2*a) (3*a)) : γ*a ≤ Shell.pos f (σ*t) := by
  have ha := h.length
  have hi : a ≤ t := by linarith [ht.1]
  exact (mul_le_mul_of_nonneg_left hi h.slope.le).trans
    ((h.plus t ⟨by linarith,by linarith [ht.2]⟩).trans (le_max_left _ _))

theorem gap (ht : t ∈ Icc (2*a) (3*a)) {u : ℝ} (hu : u ∈ Icc 0 a) :
    Shell.neg f (σ*t+u) = 0 := by
  have he : σ*t+u = σ*(t+σ*u) := by rcases h.direction with rfl|rfl <;> ring
  have hx : t+σ*u ∈ Icc 0 (4*a) := by
    have ha := h.length
    rcases h.direction with rfl|rfl <;> constructor <;> linarith [hu.1,hu.2,ht.1,ht.2]
  have hp := (mul_nonneg h.slope.le hx.1).trans (h.plus _ hx)
  rw [he,Shell.neg,max_eq_right (neg_nonpos.mpr hp)]

theorem tested (ht : t ∈ Icc (2*a) (3*a)) (hl : 3*a ≤ l) :
    mass l (Shell.neg f) ≤ mass (2*l) (fun r => Shell.neg f (σ*t+r)) := by
  have ha := h.length
  have hi : -l ≤ σ*t ∧ σ*t ≤ l := by
    rcases h.direction with rfl|rfl <;> constructor <;> linarith [ht.1,ht.2]
  have hc := Shell.neg_cont h.cont
  have he : (∫ r in (0:ℝ)..σ*t, Shell.neg f r) ≤ 0 := by
    rcases h.direction with rfl|rfl
    · rw [one_mul]
      refine le_of_eq ((intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans
        intervalIntegral.integral_zero)
      rw [uIcc_of_le (by linarith [ht.1] : 0 ≤ t)]
      intro x hx
      have hp := h.plus x ⟨hx.1,by linarith [hx.2,ht.2]⟩
      rw [one_mul] at hp
      exact max_eq_right (neg_nonpos.mpr ((mul_nonneg h.slope.le hx.1).trans hp))
    rw [intervalIntegral.integral_symm]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg (by linarith [ht.1])
      (fun _ _ => le_max_right _ _))
  rw [mass,mass,intervalIntegral.integral_comp_add_left (Shell.neg f),add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (σ*t))
      (hc.intervalIntegrable _ l)]
  exact (add_le_of_nonpos_left he).trans (intervalIntegral.integral_mono_interval
    le_rfl hi.2 (by linarith [hi.1]) (Eventually.of_forall (fun _ => le_max_right _ _))
    (hc.intervalIntegrable _ _))

end Core
end DeGregorio.Tube
