module
public import DeGregorio.SplitStrain
public import DeGregorio.OrientedMoment
public import DeGregorio.HilbertRepresentation

/-! # The periodic multiplier in the two frames based at a zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Moment
open Line

variable {ε : ℝ} {f u : ℝ → ℝ} {z : ℝ}

theorem oriented_band (h : direction ε) (f : ℝ → ℝ) (z b x : ℝ) :
    band (oriented ε f z) b x = band f b (z + ε*x) := by
  apply intervalIntegral.integral_congr
  intro t _
  simp only [delta,oriented]
  rcases h with rfl | rfl
  · simp [← add_assoc,← add_sub_assoc]
  simp only [neg_one_mul,neg_add,neg_sub]
  rw [show z+(t-x) = z + -x + t by ring,show z+(-x+ -t) = z + -x - t by ring]
  ring

theorem oriented_transform (h : direction ε) (f : ℝ → ℝ) (z x : ℝ) :
    transform (oriented ε f z) x = transform f (z+ε*x) := by
  simp only [transform,oriented_band h]

theorem strain_velocity (h : direction ε) (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (z : ℝ) :
    transform (oriented ε f z) = fun x => π * deriv (relative ε u z) x := by
  obtain ⟨P,hp⟩ := Flux.test_of_smooth hf
  have hi := hp.identify hu.derivative.1.continuous hu.derivative.2 hh
  funext x
  rw [oriented_transform h,relative_deriv h hu,hi,periodicH,mul_inv_cancel_left₀ pi_ne_zero]

theorem velocity_average (hu : SmoothDatum u) (hz : u 0 = 0) (r : ℝ) :
    (∫ s in (0:ℝ)..r, π * deriv u s) = π * u r := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => slope hu t)
      (hu.derivative.1.continuous.intervalIntegrable _ _),hz,sub_zero]

theorem endpoint_work (h : direction ε) (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (z r : ℝ) :
    oriented ε f z r * endpoint (transform (oriented ε f z)) r =
      π * work (oriented ε f z) (relative ε u z) r := by
  rw [strain_velocity h hf hu hh,endpoint,
    velocity_average (relative_data h hu z) (relative_zero _ _),work]
  ring

theorem oriented_flip (ε : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    flipped (oriented ε f z) = oriented (-ε) f z := by
  funext x
  rw [flipped,oriented,oriented,neg_mul,neg_mul,mul_neg]

end DeGregorio.Moment
