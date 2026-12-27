module
public import DeGregorio.LocalConstruction

/-! # Local existence for arbitrary smooth data on the circle -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

/-- A time of existence depending only on the two terms in the third energy.
The fields outside this interval are smooth extensions. -/
theorem local_existence (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    {B : ℝ} (hb : ((∫ r in (0:ℝ)..2*π, f r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (f))) r ^ 2) ≤ B) :
    ∃ w u : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t, |t| ≤ (992*(1+B))⁻¹ → ∀ x, deriv (fun s => w s x) t + u t x*deriv (w t) x =
        deriv (u t) x*w t x := by
  obtain ⟨w,u,hw,hu,pw,pu,h₀,hh,hg,he⟩ := construct ⟨hf,pf⟩ hb
  rw [radius_eq] at he
  exact ⟨w,u,hw,hu,pw,pu,h₀,hg,hh,he⟩

end DeGregorio.Galerkin
