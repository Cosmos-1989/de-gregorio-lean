module
public import DeGregorio.DensityKernels
public import DeGregorio.MomentEnergy

/-! # The signed moment and the cubic form on a common quadrant -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Mixed

variable {f g : ℝ → ℝ}

theorem physical_flip (f g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) :
    physical f g (fun r s => L s r) = physical g f L := by
  rw [physical,physical,← integral_prod_swap (tensor g f L)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [tensor,Prod.fst_swap,
    Prod.snd_swap,mul_comm (f z.1)])

theorem physical_K (hf : Ray.Admissible (3/2) f) (hg : Ray.Admissible (3/2) g) :
    physical f g (offset 0) = Moment.cost f g := by
  rw [physical,integral_prod _ ((offset_kernel le_rfl).integral hf hg)]
  simp only [tensor,offset,add_zero,mul_assoc,integral_const_mul,Moment.cost,Moment.cross,Ray.ray]

theorem expansion {h : ℝ} (hh : 0 ≤ h)
    (hf : Ray.Admissible (3/2) f) (hg : Ray.Admissible (3/2) g) (c : ℝ) :
    physical f g (mixed c h) = 8 * physical f g (cubic h) -
      2*c * (physical f g (offset h) + physical f g (dual h)) := by
  have hi := (cubic_kernel hh).integral hf hg
  have hj := (offset_kernel hh).integral hf hg
  have hk := (dual_kernel hh).integral hf hg
  have he : tensor f g (mixed c h) = fun z => 8 * tensor f g (cubic h) z -
      2*c * (tensor f g (offset h) z + tensor f g (dual h) z) := by
    funext z
    unfold tensor mixed
    ring
  have hs : Integrable (fun z => tensor f g (offset h) z + tensor f g (dual h) z)
      Ray.quadrant := hj.add hk
  unfold physical
  rw [he,integral_sub (hi.const_mul 8) (hs.const_mul (2*c)),
    integral_const_mul,integral_const_mul,integral_add hj hk]

theorem physical_cubic (hf : Ray.Admissible (3/2) f) (hg : Ray.Admissible (3/2) g) :
    physical f g (cubic 0) =
      ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), f r * g s / (r+s)^3 := by
  rw [physical,integral_prod _ ((cubic_kernel le_rfl).integral hf hg)]
  simp only [tensor,cubic,add_zero,one_mul,div_eq_mul_inv,Ray.ray]

theorem physical_mixed (hf : Ray.Admissible (3/2) f) (hg : Ray.Admissible (3/2) g) (c : ℝ) :
    physical f g (mixed c 0) =
      8 * (∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), f r * g s / (r+s)^3) -
      2*c * (Moment.cost f g + Moment.cost g f) := by
  have he : physical f g (dual 0) = physical g f (offset 0) := physical_flip f g _
  rw [expansion le_rfl hf hg,physical_cubic hf hg,he,physical_K hf hg,physical_K hg hf]

end DeGregorio.Mixed

namespace DeGregorio.Moment
variable {f u : ℝ → ℝ} {z ε : ℝ}

theorem ray_admissible (hf : SmoothDatum f) (hz : f z = 0) (h : direction ε) :
    Ray.Admissible (3/2) (oriented ε f z) := by
  obtain ⟨P,hp⟩ := Flux.test_of_smooth (oriented_data h hf z)
  exact Ray.bounded_admissible hp (oriented_zero hz)

theorem mixed_identity (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (hz : f z = 0) (c : ℝ) :
    let n := oriented 1 f z
    let g := oriented (-1) f z
    let I := 8/π * ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), n r * g s / (r+s)^3
    let J := 2 * ∫ x, bracket f u z x
    π * (I - c * J) = Mixed.physical n g (Mixed.mixed c 0)
      - c * ((energy n).toReal + (energy g).toReal) := by
  intro n g I J
  have hn := ray_admissible hf hz right
  have hg := ray_admissible hf hz left
  have hs := (source_cost hf hu hh hz).2.2.2
  rw [Mixed.physical_mixed hn hg]
  have he : π * I = 8 * ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), n r * g s / (r+s)^3 := by
    unfold I
    rw [← mul_assoc,mul_div_cancel₀ _ pi_ne_zero]
  unfold J
  dsimp only [n,g] at he ⊢
  linear_combination he - c * hs

end DeGregorio.Moment
