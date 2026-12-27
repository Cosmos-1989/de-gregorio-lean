module
public import DeGregorio.RayVelocity
public import DeGregorio.MomentLine

/-! # The signed source as two diagonal energies and two opposite-ray terms -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Moment
open Line

def cost (f g : ℝ → ℝ) := ∫ r in Ioi (0:ℝ), f r * cross g r

def energy (f : ℝ → ℝ) := Ray.D (Ray.profile (3/2) f)

variable {ε z : ℝ} {f u : ℝ → ℝ}

theorem ray_cost (h : direction ε) (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (hz : f z = 0) :
    let n := oriented ε f z
    let g := oriented (-ε) f z
    energy n ≠ ⊤ ∧ IntegrableOn (fun r => n r * cross g r) (Ioi 0) ∧
      π * (2 * ∫ r in Ioi (0:ℝ), work n (relative ε u z) r) =
        (energy n).toReal + 2 * cost n g := by
  intro n g
  obtain ⟨P,hp⟩ := Flux.test_of_smooth (oriented_data h hf z)
  obtain ⟨hD,hi,he⟩ := ray_strain hp (oriented_zero hz)
  simp only [mul_sub,oriented_flip,endpoint_work h hf hu hh] at hi he
  have hj := (work_int (oriented_data h hf z) (relative_data h hu z)
    (oriented_zero hz) (relative_zero _ _)).integrable.const_mul π
  have hk : IntegrableOn (fun r => n r * cross g r) (Ioi 0) := by
    refine (hj.sub hi.integrable).congr (Eventually.of_forall fun r => ?_)
    exact sub_sub_cancel _ _
  refine ⟨hD,hk,?_⟩
  rw [integral_sub hj hk.integrable,integral_const_mul] at he
  change 2 * (π * (∫ r in Ioi (0:ℝ), work n (relative ε u z) r) -
    cost n g) = (energy n).toReal at he
  linarith only [he]

theorem source_cost (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (hz : f z = 0) :
    let n := oriented 1 f z
    let g := oriented (-1) f z
    energy n ≠ ⊤ ∧ energy g ≠ ⊤ ∧ Integrable (bracket f u z) ∧
    π * (2 * ∫ x, bracket f u z x) =
      (energy n).toReal + (energy g).toReal + 2 * (cost n g + cost g n) := by
  have hi := ray_cost right hf hu hh hz
  have hj := ray_cost left hf hu hh hz
  simp only [neg_neg] at hj
  obtain ⟨ha,hb⟩ := bracket_int hf hu hz
  refine ⟨hi.1,hj.1,ha,?_⟩
  rw [← hb]
  linarith only [hi.2.2,hj.2.2]

end DeGregorio.Moment
