module
public import DeGregorio.PrincipalEstimate

/-! # Theorem 1.1. Global regularity for the periodic De Gregorio equation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio

open scoped ContDiff

/-- Global existence and uniqueness in the normalized velocity gauge,
with Sobolev and accumulated strain bounds on every compact time strip. -/
theorem periodic_de_gregorio : GlobalRegularity :=
  Local.regularity_of_principal Local.principal_estimate

/-- The same theorem written entirely in terms of Mathlib objects. -/
theorem global_regularity (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π)) :
    let solves := fun (w u : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x
    ∃ w u, solves w u ∧ (∀ v r, solves v r → v = w ∧ r = u) ∧
      ∀ T : ℝ, 0 < T →
        let Q := fun s => sSup ((fun x => |deriv (u s) x|) '' Icc 0 (2*π))
        IntervalIntegrable Q volume (-T) T ∧ ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
          √(∑ j ∈ Finset.range 4, ∫ x in (0:ℝ)..2*π, iteratedDeriv j (w s) x ^ 2) +
            (∫ t in -T..T, Q t) ≤ C := by
  have result := periodic_de_gregorio f ⟨hf,pf⟩
  intro solves
  obtain ⟨w,u,h,he,hs⟩ := result
  refine ⟨w,u,⟨h.vorticity,h.velocity,h.w_periodic,h.u_periodic,h.initial,
    h.normalized,h.strain,h.equation⟩,?_,hs⟩
  rintro v r ⟨hv,hr,pv,pr,h₀,hg,hh,hv'⟩
  exact he v r ⟨hv,hr,pv,pr,h₀,hg,hh,hv'⟩

end DeGregorio
