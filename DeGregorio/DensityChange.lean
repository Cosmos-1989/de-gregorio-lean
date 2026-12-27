module
public import DeGregorio.LogPairing
public import DeGregorio.Laplace

/-!
# Changing variables for a mixed density

The factor exp(3(x+y)/2) accounts for both Jacobians and the two
half powers in the transformed densities. It applies equally to a
shifted kernel and to coincident centers.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

def mass (x y : ℝ) := exp ((3/2)*(x+y))

def lifted (L : ℝ → ℝ → ℝ) (x y : ℝ) := mass x y * L (exp x) (exp y)

def physical (f g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) :=
  ∫ z, tensor f g L z ∂Ray.quadrant

theorem mass_eq (x y : ℝ) : mass x y = exp x * exp y * √(exp x * exp y) := by
  rw [mass,← exp_add,← exp_half,← exp_add]
  congr 1
  ring

theorem mass_pos (x y : ℝ) : 0 < mass x y := exp_pos _

theorem lifted_meas {L : ℝ → ℝ → ℝ} (h : Measurable (Function.uncurry L)) :
    Measurable (Function.uncurry (lifted L)) := by
  have hm : Measurable (Function.uncurry mass) := by unfold Function.uncurry mass; fun_prop
  exact hm.mul (h.comp ((measurable_exp.comp measurable_fst).prodMk
    (measurable_exp.comp measurable_snd)))

theorem lifted_bound {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hm : Measurable (Function.uncurry L)) (hc : 0 ≤ C)
    (h : ∀ r s : ℝ, 0 < r → 0 < s → |L r s| ≤ C/(r*s*(r+s))) : Controlled (lifted L) := by
  refine ⟨lifted_meas hm,C*(1/2),fun x y => ?_⟩
  rw [lifted,abs_mul,abs_of_pos (mass_pos _ _)]
  refine (mul_le_mul_of_nonneg_left (h _ _ (exp_pos x) (exp_pos y)) (mass_pos _ _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (W_le_half
    (exp_pos x) (exp_pos y) (le_refl (0:ℝ))) hc)
  rw [mass_eq,W,add_zero]
  field_simp

theorem pull_tensor (f g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) :
    Ray.pull (tensor f g L) =
      tensor (Ray.transformed (3/2) f) (Ray.transformed (3/2) g) (lifted L) := by
  funext z
  rcases z with ⟨x,y⟩
  have he : exp x * exp y = exp ((1-3/2)*x) * exp ((1-3/2)*y) * mass x y := by
    rw [mass,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  simp only [Ray.pull,tensor,Ray.transformed,lifted,← mul_assoc]
  rw [he]
  ring

theorem density_change {f g : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (hf : Ray.Admissible (3/2) f) (hg : Ray.Admissible (3/2) g)
    (hm : Measurable (Function.uncurry L)) (h : Controlled (lifted L)) :
    Integrable (tensor f g L) Ray.quadrant ∧
      physical f g L = pairing (Ray.transformed (3/2) f) (Ray.transformed (3/2) g) (lifted L) := by
  have hi := h.integral hf.value.integrable hg.value.integrable
  have ht := tensor_meas hf.cont.measurable hg.cont.measurable hm
  rw [← pull_tensor] at hi
  exact ⟨(Ray.pull_iff ht).mp hi,(Ray.pull_integral ht hi).symm.trans
    (congrArg (fun W => ∫ z, W z ∂plane) (pull_tensor f g L))⟩

end DeGregorio.Mixed
