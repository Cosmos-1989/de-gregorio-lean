module
public import DeGregorio.MassBudget

/-! # The two-fifths bound with constants fixed by the data -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

open scoped ContDiff

theorem two_fifths (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) (U : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (w u X : ℝ → ℝ → ℝ) (T : ℝ) (_hT : 0 ≤ T)
    (_hw : ContDiff ℝ ∞ (Function.uncurry w)) (_hu : ContDiff ℝ ∞ (Function.uncurry u))
    (_hx : ContDiff ℝ ∞ (Function.uncurry X))
    (_pw : ∀ t, Function.Periodic (w t) (2*π)) (_pu : ∀ t, Function.Periodic (u t) (2*π))
    (_h₀ : ∀ x, X 0 x = x)
    (_he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (_ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (_hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (_hi : w 0 = f) (_hU : ∀ z, w 0 z = 0 → |deriv (u 0) z| ≤ U)
    (m R : ℝ) (_hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (_ht : T ≤ 1/(100*(1+m^2))) (_hs : 100*(10*(1+|m|))*T ≤ 1) (_hr : A ≤ R)
    (_ha' : ∀ t ∈ Icc 0 T, ∀ z, w 0 z = 0 → deriv (u t) (X t z) ≤ 48*R)
    (_hv : ∀ z, w 0 z = 0 → ∀ t ∈ Icc 0 T, ∀ x, 0 < |x-X t z| → |x-X t z| ≤ 1/4 →
      |deriv (u t) x-deriv (u t) (X t z)| ≤ 256*R*|x-X t z| * (1+|log (|x-X t z|)|)),
    let M := fun t => 1 + ∫ x in (0:ℝ)..2*π, |w t x|
    let D := fun t => 1 + (Ray.dissipation (w t)).toReal + M t^3
    let Y := R^(2/5:ℝ) * (1 + log R)^3
    (∀ t ∈ Icc 0 T, M t^2 ≤ A*Y) ∧
    IntervalIntegrable D volume 0 T ∧ (∫ t in (0:ℝ)..T, D t) ≤ A*Y := by
  obtain ⟨p⟩ := plan ⟨hf,pf⟩ U
  refine ⟨p.limit,by linarith only [p.large],?_⟩
  intro w u X T hT hw hu hx pw pu h₀ he ho hh hi hU m R hm ht hs hr ha' hv
  subst f
  change Fourier.mean (w 0) = m at hm
  subst m
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  exact p.bounds (show Stage w u X T U R from ⟨h,⟨ht,hs⟩,hU,ha',hv⟩) hr

end DeGregorio.Material
