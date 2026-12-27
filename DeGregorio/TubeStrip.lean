module
public import DeGregorio.TubeCore

/-! # Paying for a tested mass with a single directional dissipation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

def incomingDensity (f : ℝ → ℝ) (x : ℝ) :=
  ENNReal.ofReal (Shell.neg f x) * D (incoming f x)

theorem periodic_out {v : ℝ → ℝ} (hp : Function.Periodic v (2*π)) :
    Function.Periodic (density v) (2*π) := by
  intro x
  have he : outgoing v (x+2*π) = outgoing v x := by
    unfold outgoing
    congr 1
    funext t
    rw [add_right_comm,hp]
  rw [density,density,he,Shell.pos,Shell.pos,hp]

theorem periodic_in {v : ℝ → ℝ} (hp : Function.Periodic v (2*π)) :
    Function.Periodic (incomingDensity v) (2*π) := by
  intro x
  have he : incoming v (x+2*π) = incoming v x := by
    unfold incoming
    congr 1
    funext t
    rw [add_sub_right_comm,hp]
  rw [incomingDensity,incomingDensity,he,Shell.neg,Shell.neg,hp]

theorem strip {F : ℝ → ℝ≥0∞} (hf : Function.Periodic F (2*π)) {z a c σ : ℝ}
    (ha : 0 < a) (hw : a ≤ 2*π) (hc : 0 ≤ c) (hs : Moment.direction σ)
    (h : ∀ t ∈ Icc (2*a) (3*a), ENNReal.ofReal c ≤ F (z+σ*t)) :
    ENNReal.ofReal (c*a) ≤ ∫⁻ x in Ioc (0:ℝ) (2*π), F x := by
  rcases hs with rfl|rfl
  · have he : z+3*a-(z+2*a) = a := by ring
    refine (le_of_eq (congrArg (fun r => ENNReal.ofReal (c*r)) he.symm)).trans
      (period_lower hf (by linarith) (by linarith) hc ?_)
    intro x hx
    simpa only [one_mul,add_sub_cancel] using
      h (x-z) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have he : z-2*a-(z-3*a) = a := by ring
  refine (le_of_eq (congrArg (fun r => ENNReal.ofReal (c*r)) he.symm)).trans
    (period_lower hf (by linarith) (by linarith) hc ?_)
  intro x hx
  simpa only [neg_one_mul,← sub_eq_add_neg,sub_sub_cancel] using
    h (z-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem Core.density_lower {f : ℝ → ℝ} {a γ σ t l : ℝ} (h : Core f a γ σ)
    (ht : t ∈ Icc (2*a) (3*a)) (hl : 3*a ≤ l) {n : ℕ}
    (hn : log (2*l)+1-log a ≤ (n:ℝ)) :
    ENNReal.ofReal (γ*a * (mass l (Shell.neg f) / price n l)^2) ≤ density f (σ*t) := by
  have ha := h.length
  have hl' : 0 < l := by linarith
  have hg := h.slope
  have hm : 0 ≤ mass l (Shell.neg f) :=
    intervalIntegral.integral_nonneg hl'.le (fun _ _ => le_max_right _ _)
  rw [ENNReal.ofReal_mul (show 0 ≤ γ*a by positivity),density]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h.test_height ht))
    (ray_test ((Shell.neg_cont h.cont).comp (continuous_const.add continuous_id))
      (fun _ => le_max_right _ _) ha hl' hm (h.tested ht hl) (fun _ hx => h.gap ht hx) hn)

end DeGregorio.Tube
