module
public import DeGregorio.DensityKernels
public import DeGregorio.MixedDerivative

/-!
# Bounds for the two stages of differentiation in physical variables

Each logarithmic derivative comes with its radius. The resulting
terms remain bounded after the same change of measure used for the
original densities.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

def cubeFirst (h r s : ℝ) := 3*s/(r+s+h)^4
def cubeBoth (h r s : ℝ) := 12*r*s/(r+s+h)^5
def nearFirst (h r s : ℝ) := -s * Ky r (s+h)
def farFirst (h r s : ℝ) := -s * Kx s (r+h)
def nearBoth (h r s : ℝ) := r*s*Kxy r (s+h)

variable {h : ℝ}

theorem kernel_of_le {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hm : Measurable (Function.uncurry L)) (hc : 0 ≤ C)
    (h : ∀ r s : ℝ, 0 < r → 0 < s → 0 ≤ L r s ∧ L r s ≤ C/(r*s*(r+s))) :
    Kernel L := by
  refine ⟨hm,lifted_bound hm hc ?_⟩
  intro r s hr hs
  rw [abs_of_nonneg (h r s hr hs).1]
  exact (h r s hr hs).2

theorem cubeFirst_kernel (hh : 0 ≤ h) : Kernel (cubeFirst h) := by
  refine kernel_of_le (C := 3) (by unfold Function.uncurry cubeFirst; fun_prop)
    (by norm_num) ?_
  intro r s hr hs
  unfold cubeFirst
  refine ⟨by positivity,?_⟩
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem cubeBoth_kernel (hh : 0 ≤ h) : Kernel (cubeBoth h) := by
  refine kernel_of_le (C := 12) (by unfold Function.uncurry cubeBoth; fun_prop)
    (by norm_num) ?_
  intro r s hr hs
  unfold cubeBoth
  refine ⟨by positivity,?_⟩
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem nearFirst_kernel (hh : 0 ≤ h) : Kernel (nearFirst h) := by
  refine kernel_of_le (C := 1) (by unfold Function.uncurry nearFirst Ky; fun_prop)
    (by norm_num) ?_
  intro r s hr hs
  rw [nearFirst,Ky,neg_div,neg_mul_neg]
  refine ⟨by positivity,?_⟩
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem nearBoth_kernel (hh : 0 ≤ h) : Kernel (nearBoth h) := by
  refine kernel_of_le (C := 3) (by unfold Function.uncurry nearBoth Kxy; fun_prop)
    (by norm_num) ?_
  intro r s hr hs
  unfold nearBoth Kxy
  refine ⟨by positivity,?_⟩
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem farFirst_kernel (hh : 0 ≤ h) : Kernel (farFirst h) := by
  let L := fun r s => 1/(s*(s+(r+h))^2)
  have hi : Kernel L := by
    refine kernel_of_le (C := 1) (by unfold Function.uncurry L; fun_prop) (by norm_num) ?_
    intro r s hr hs
    unfold L
    refine ⟨by positivity,?_⟩
    field_simp
    nlinarith
  have he : farFirst h = fun r s => 3*dual h r s - L r s := by
    funext r s
    unfold farFirst dual L Kx K
    by_cases hs : s = 0
    · simp [hs]
    field_simp
    ring
  rw [he]
  exact ((dual_kernel hh).scale 3).sub hi

end DeGregorio.Mixed
