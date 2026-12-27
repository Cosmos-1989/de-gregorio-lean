module
public import DeGregorio.SpectralEstimate
public import DeGregorio.MixedStatement

/-!
# Integral statements of the logarithmic Fourier estimates
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Spectral

theorem ray_spectrum (f : ℝ → ℝ) {P : ℝ} (hf : Continuous f)
    (bf : ∀ x, |f x| ≤ P) (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) :
    let F := Ray.profile (3/2) f
    let A := fun ξ : ℝ => ∫ t : ℝ,
      Complex.exp (((2*π*(-ξ)*t:ℝ):ℂ)*Complex.I) * (F t:ℂ)
    let E := fun ξ : ℝ => (2*π*(2*π*ξ)*Real.tanh (π*(2*π*ξ))) * ‖A ξ‖^2
    Ray.D F ≠ ⊤ ∧ Integrable E ∧ (Ray.D F).toReal = ∫ ξ, E ξ := by
  intro F A E
  have he : A = ft F := funext fun ξ => (ft_apply F ξ).symm
  dsimp only [E]
  rw [he]
  exact energy_formula (Ray.bounded_profile hf bf lf).signal

theorem diagonal_estimate (f : ℝ → ℝ) {P : ℝ} (hf : Continuous f)
    (bf : ∀ x, |f x| ≤ P) (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) :
    let F := Ray.profile (3/2) f
    let H := fun t : ℝ => (1 / cosh (t/2))^3 + ((9-4*(99/100))/2) / cosh (t/2)
    let Q := fun z : ℝ × ℝ => deriv F z.1 * deriv F z.2 * H (z.2-z.1)
    Ray.D F ≠ ⊤ ∧ Integrable Q (volume.prod volume) ∧
    (∫ z, Q z ∂volume.prod volume) / 2 ≤ 151 / (100*π) * (Ray.D F).toReal := by
  intro F H Q
  have h := Ray.bounded_profile hf bf lf
  have he : Q = Mixed.tensor (Mixed.grad f) (Mixed.grad f) (Mixed.comparison (99/100) 0) := by
    have df : deriv F = Mixed.grad f := funext fun x => (Ray.profile_deriv (3/2) hf x).deriv
    funext z
    simp only [Q,df,Mixed.tensor,comparison_ker,ker,sech,H,mul_one_div]
  rw [he]
  exact ⟨h.finite,(Mixed.comparison_control _ le_rfl).integral
    h.derivative.integrable h.derivative.integrable,half_diagonal h.signal⟩

end DeGregorio.Spectral
