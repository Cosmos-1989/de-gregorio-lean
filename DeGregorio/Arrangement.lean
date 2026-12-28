module
public import DeGregorio.DirectedFaces

/-! # The data needed to cover the ordered interaction -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher


structure Arrangement {ι : Type*} (d : Division ι) (f : ℝ → ℝ) (E : Set ℝ) (W : ℝ) : Prop where
  assigned : Assignment d f E
  seam : f d.start = 0
  cover : 1 ≤ W
  omitted : ∀ x, |rest f E x| ≤ W

namespace Arrangement

variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {E : Set ℝ}
    {W ε : ℝ} (h : Arrangement d f E W)
local notation "g" => core f E
include h

theorem smooth : SmoothDatum f := h.assigned.pattern.smooth

theorem masked (he : direction ε) (i : ι) :
    Masked (oriented ε f (d.mid i)) (d.ray g ε i) (curvature f) (d.length ε i) :=
  h.assigned.assigned (norm_profile h.smooth) he i

theorem test : ∃ P, Flux.Test g P := by
  obtain ⟨P,hp⟩ := Flux.test_of_smooth h.smooth
  exact ⟨P,(masked_test h.assigned.pattern hp).1⟩

theorem period : Function.Periodic g (2*π) := h.test.choose_spec.periodic

theorem admissible (ε : ℝ) (he : direction ε) (i : ι) : Ray.Admissible (3/2) (d.ray g ε i) := by
  obtain ⟨P,hp⟩ := h.test
  have ht := h.assigned.fits.compact he hp i
  apply Ray.compact_profile (M:=P) ht.cont two_pi_pos ht.right
  intro r hr
  simpa only [ht.left 0 le_rfl,sub_zero,abs_of_nonneg hr] using ht.lip r 0

theorem level_set : ∃ S K₀ K₁, LevelBounds f d.start S K₀ K₁ := by
  let S := supNorm (deriv f)
  have hd := h.smooth.derivative
  exact ⟨S,exp 1,coefficient f d.start S,
    ⟨h.smooth,norm_profile h.smooth,h.seam,fun x _ => supNorm_bound hd.1.continuous hd.2 x⟩,
    le_rfl,le_rfl⟩

end Arrangement
end DeGregorio.Local
