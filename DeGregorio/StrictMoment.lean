module
public import DeGregorio.SpectralEstimate
public import DeGregorio.MomentExpansion
public import DeGregorio.MixedTransfer

/-!
# The strict signed estimate of Lemma 7.1

No sign condition is imposed on either restriction of the vorticity.
The gap is paid for by the sum of the two nonnegative ray energies.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace DeGregorio.Moment

theorem strict_identity {w u : ℝ → ℝ} (hf : SmoothDatum w) (hv : SmoothDatum u)
    (hh : Hilbert w (deriv u)) {z : ℝ} (hz : w z = 0) :
    let n := oriented 1 w z
    let g := oriented (-1) w z
    let I := 8/π * ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), n r * g s / (r+s)^3
    let J := 2 * ∫ x, bracket w u z x
    I - 3/4 * J ≤ -(1/π * (3/4 - 7/(4*π))) * ((energy n).toReal + (energy g).toReal) := by
  intro n g I J
  have hn := ray_admissible hf hz right
  have hg := ray_admissible hf hz left
  have hi := mixed_identity hf hv hh hz (3/4)
  dsimp only at hi
  rw [Mixed.signed_transfer hn hg] at hi
  have hb := (le_abs_self _).trans (Spectral.signed_bound hn.signal hg.signal)
  apply le_of_mul_le_mul_left _ pi_pos
  rw [show π * (I - 3/4*J) = _ from hi]
  refine (sub_le_sub hb le_rfl).trans_eq ?_
  dsimp only [energy,n,g]
  have hπ := pi_pos
  field_simp
  ring

theorem strict_moment {w u : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u)
    (pw : Function.Periodic w (2*π)) (pu : Function.Periodic u (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv u x : ℝ) : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w x : ℂ)) k)
    {z : ℝ} (hz : w z = 0) :
    let n := fun r => w (z+r)
    let g := fun s => -w (z-s)
    let F := Ray.profile (3/2) n
    let G := Ray.profile (3/2) g
    let I := 8/π * ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), n r * g s / (r+s)^3
    let J := 2 * ∫ x, Real.sign x * w (z+x) / x^2 * (deriv u (z+x) - (u (z+x)-u z)/x)
    let gap := 1/π * (3/4 - 7/(4*π))
    0 < gap ∧ Ray.D F ≠ ⊤ ∧ Ray.D G ≠ ⊤ ∧
    I - 3/4 * J ≤ -gap * ((Ray.D F).toReal + (Ray.D G).toReal) := by
  intro n g F G I J gap
  have hf : SmoothDatum w := ⟨hw,pw⟩
  have hv : SmoothDatum u := ⟨hu,pu⟩
  have hn := ray_admissible hf hz right
  have hg := ray_admissible hf hz left
  have en : oriented 1 w z = n := by funext r; simp [oriented,n]
  have eg : oriented (-1) w z = g := by funext r; simp [oriented,g,sub_eq_add_neg]
  rw [en] at hn
  rw [eg] at hg
  have he := strict_identity hf hv hh hz
  dsimp only at he
  rw [en,eg] at he
  exact ⟨Symbol.signed_gap,hn.finite,hg.finite,he⟩

end DeGregorio.Moment
