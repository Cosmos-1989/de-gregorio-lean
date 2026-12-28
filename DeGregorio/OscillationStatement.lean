module
public import DeGregorio.AccumulatingZeros
public import DeGregorio.GlobalTransport

/-! # The oscillatory datum of Section 1 and its global evolution -/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DeGregorio
open Oscillation Characteristics

/-- The simple zeros in the introduction converge to a zero of infinite
order. Their slopes are conserved, and their limit remains flat at all times. -/
theorem oscillatory_solution :
    let f := fun x : ℝ =>
      if cos x = 1 then 0 else (2 + sin x) * exp (-1 / (1 - cos x)) * sin (cot (x/2))
    let z := fun n : ℕ => π - 2 * arctan (n*π)
    ContDiff ℝ ∞ f ∧ Function.Periodic f (2*π) ∧ (∀ k, iteratedDeriv k f 0 = 0) ∧
    StrictAnti z ∧ Tendsto z atTop (𝓝 0) ∧
    (∀ n : ℕ, 0 < n → z n ∈ Ioo 0 π ∧ cot (z n/2) = n*π ∧ f (z n) = 0 ∧ deriv f (z n) ≠ 0) ∧
    ∃ w u X : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      (∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x) ∧
      ContDiff ℝ ∞ (Function.uncurry X) ∧ (∀ a, X 0 a = a) ∧
      (∀ t a, deriv (fun s => X s a) t = u t (X t a)) ∧
      ∀ t, StrictMono (X t) ∧ (∀ a, X t (a+2*π) = X t a + 2*π) ∧
        StrictAnti (fun n => X t (z n)) ∧ Tendsto (fun n => X t (z n)) atTop (𝓝 (X t 0)) ∧
        (∀ k, iteratedDeriv k (w t) (X t 0) = 0) ∧
        ∀ n : ℕ, 0 < n → w t (X t (z n)) = 0 ∧
          deriv (w t) (X t (z n)) = deriv f (z n) ∧ deriv (w t) (X t (z n)) ≠ 0 := by
  intro f z
  have hs := datum_smooth
  have h₀ := flat_of_sequence hs continuous_id strictMono_id root_zero
  refine ⟨hs.1,hs.2,h₀,root_decreases,root_limit,fun n hn =>
    ⟨root_range hn,root_phase n,root_zero n,root_simple hn⟩,?_⟩
  obtain ⟨w,u,h,_,_⟩ := periodic_de_gregorio datum hs
  obtain ⟨X,m⟩ := global_motion h.velocity h.u_periodic
  have hx := m.smooth h.velocity
  refine ⟨w,u,X,h.vorticity,h.velocity,h.w_periodic,h.u_periodic,h.initial,h.normalized,
    h.strain,h.equation,hx,m.initial,fun t a => (m.equation t a).deriv,?_⟩
  intro t
  have hm := m.increasing h.velocity t
  have hc := (hx.space t).continuous
  have hz (n : ℕ) : w t (X t (root n)) = 0 := (h.zero_all m t _).mpr (root_zero n)
  have hw : SmoothDatum (w t) := ⟨h.vorticity.space t,h.w_periodic t⟩
  refine ⟨hm,m.lift h.velocity h.u_periodic t,fun _ _ hij => hm (root_decreases hij),
    (hc.tendsto _).comp root_limit,flat_of_sequence hw hc hm hz,?_⟩
  intro n hn
  have he := h.slope_all m t (root n) (root_zero n)
  exact ⟨hz n,he,he.trans_ne (root_simple hn)⟩

end DeGregorio
