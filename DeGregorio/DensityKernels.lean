module
public import DeGregorio.DensityChange
public import DeGregorio.OppositeRay

/-!
# The cubic interaction and the two shifted moment kernels

All three densities have one majorant on the positive quadrant.
The same argument covers signed, noncompact and unshifted inputs.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

def cubic (h r s : ℝ) := 1 / (r+s+h)^3
def offset (h r s : ℝ) := K r (s+h)
def dual (h r s : ℝ) := K s (r+h)
def mixed (c h r s : ℝ) := 8*cubic h r s - 2*c*(offset h r s + dual h r s)

structure Kernel (L : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry L)
  logBound : Controlled (lifted L)

variable {h : ℝ} {L M : ℝ → ℝ → ℝ}

theorem cubic_kernel (hh : 0 ≤ h) : Kernel (cubic h) := by
  have hm : Measurable (Function.uncurry (cubic h)) := by unfold Function.uncurry cubic; fun_prop
  refine ⟨hm,lifted_bound (C := 1) hm zero_le_one ?_⟩
  intro r s hr hs
  rw [cubic,abs_of_pos (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hs.le (by positivity))
    (by linarith) (by positivity) (by positivity)

theorem offset_kernel (hh : 0 ≤ h) : Kernel (offset h) := by
  have hm : Measurable (Function.uncurry (offset h)) :=
    K_meas.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  refine ⟨hm,lifted_bound (C := 1) hm zero_le_one ?_⟩
  intro r s hr hs
  have hp := add_pos_of_pos_of_nonneg hs hh
  rw [offset,abs_of_nonneg (K_nonneg hr hp)]
  refine (K_le hr hp).trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hr.le) (by linarith)
    (by positivity) (by positivity)

namespace Kernel
variable (k : Kernel L)
include k

theorem flip : Kernel (fun r s => L s r) := by
  refine ⟨k.meas.comp measurable_swap,?_⟩
  have he : lifted (fun r s => L s r) = fun x y => lifted L y x := by
    funext x y
    simp only [lifted,mass,add_comm x y]
  rw [he]
  exact k.logBound.flip

theorem add (j : Kernel M) : Kernel (fun r s => L r s + M r s) := by
  refine ⟨k.meas.add j.meas,?_⟩
  unfold lifted
  simpa only [lifted,mul_add] using! k.logBound.add j.logBound

theorem sub (j : Kernel M) : Kernel (fun r s => L r s - M r s) := by
  refine ⟨k.meas.sub j.meas,?_⟩
  unfold lifted
  simpa only [lifted,mul_sub] using! k.logBound.sub j.logBound

theorem scale (c : ℝ) : Kernel (fun r s => c * L r s) := by
  refine ⟨measurable_const.mul k.meas,?_⟩
  have he : lifted (fun r s => c * L r s) = fun x y => c * lifted L x y :=
    funext fun _ => funext fun _ => mul_left_comm _ _ _
  rw [he]
  exact k.logBound.scale c

theorem integral {f g : ℝ → ℝ} (hf : Ray.Admissible (3/2) f) (hg : Ray.Admissible (3/2) g) :
    Integrable (tensor f g L) Ray.quadrant :=
  (density_change hf hg k.meas k.logBound).1

end Kernel

theorem dual_kernel (hh : 0 ≤ h) : Kernel (dual h) := (offset_kernel hh).flip

theorem mixed_kernel (c : ℝ) (hh : 0 ≤ h) : Kernel (mixed c h) :=
  ((cubic_kernel hh).scale 8).sub (((offset_kernel hh).add (dual_kernel hh)).scale (2*c))

end DeGregorio.Mixed
