module
public import DeGregorio.CommonTime

/-! # Solutions of every Galerkin system on the same time interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

theorem common_interval (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    {B : ℝ} (hb : ((∫ r in (0:ℝ)..2*π, f r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (f))) r ^ 2) ≤ B) (N : ℕ) :
    ∃ w u : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry w) ∧
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      (∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (w 0 x : ℂ)) n =
        if -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ) then AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) n else 0) ∧
      (∀ t (n : ℤ), (N:ℤ) < |n| → AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n = 0) ∧
      (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t, |t| ≤ (496*(1+B))⁻¹ →
        ((∫ r in (0:ℝ)..2*π, w t r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w t))) r ^ 2) ≤ 2*(1+B) ∧
        ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv (fun s => w s x) t : ℝ) : ℂ)) n =
          if -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ) then AddCircle.fourierCoeffOn two_pi_pos
            (fun x => ((deriv (u t) x*w t x - u t x*deriv (w t) x : ℝ) : ℂ)) n else 0 := by
  obtain ⟨w,u,h⟩ := family N ⟨hf,pf⟩ hb
  refine ⟨w,u,h.hw,h.hu,h.pw,h.pu,?_,?_,h.gauge,h.strain,fun t ht =>
    ⟨h.bound t ht,?_⟩⟩
  · intro n
    simpa only [coeff,in_band,one_smul] using h.initial n
  · intro t n hn
    apply h.support t n
    exact fun hn' => hn.not_ge (abs_le.mpr (in_band.mp hn'))
  intro n
  simpa only [in_band,one_smul,coeff,dt,rhs] using h.equation t ht n

end DeGregorio.Galerkin
