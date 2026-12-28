module
public import DeGregorio.ContractionCost

/-! # The lower bound for a profile transported by a different velocity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

open scoped ContDiff Classical

theorem negative_flux (w u X : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hx : ContDiff ℝ ∞ (Function.uncurry X))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    (h₀ : ∀ x, X 0 x = x)
    (he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (f v : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    (hv : ContDiff ℝ ∞ v) (pv : Function.Periodic v (2*π))
    (h : ∀ y, v (X T y) = f y * deriv (X T) y)
    (R b B : ℝ) (hr : 0 ≤ R) (ht : T ≤ 1) (hp : 0 < b) (hb : b ≤ 1/16)
    (hk : 32768*R*√b ≤ 1) (hB : 0 < B) (hs : 32*B*b ≤ 1)
    (hd : ∀ x y, |deriv f x-deriv f y| ≤ B * |x-y|) :
    let s := fun z => if z ∈ Ico 0 (2*π) ∧ f z = 0 then max (-deriv f z) 0 else 0
    let P := fun η => ∫ x in (0:ℝ)..2*π, max (v x) 0 *
      ∫ r in Ioi η, max (-v (x+r)) 0 / r^4
    let q := fun t z => min (deriv (u t) (X t z)) 0
    let A := ∑' z, s z^2
    (∀ z, 0 < s z → ∀ t ∈ Icc 0 T, ∀ x, 0 < |x-X t z| → |x-X t z| ≤ 1/4 →
      |deriv (u t) x-deriv (u t) (X t z)| ≤ 256*R*|x-X t z| * (1+|log (|x-X t z|)|)) →
    ∃ E : ℝ, Tendsto (fun η => P η - A/6 * log (1/η)) (𝓝[>] 0) (𝓝 E) ∧
      P b + (∫ t in (0:ℝ)..T, (∑' z, q t z * (s z)^2)/6) ≤
        E + ((2-log b)*A + ∑' z, s z)/6 := by
  intro s P q A hm
  have flow : RegularFlow w u X T :=
    ⟨hT,fun t ht' => ⟨⟨hw,hu,pw,pu,hh t ht',he t ht'⟩,hx,h₀,ho t ht'⟩⟩
  have c : Carried X T f v := ⟨⟨hf,pf⟩,⟨hv,pv⟩,h⟩
  have p : Flux.Profile f B := ⟨(contDiff_infty_iff_deriv.mp hf).1,pf,hB,hd⟩
  obtain ⟨_,p'⟩ := Flux.profile_of_smooth c.final
  refine ⟨Flux.energy v,?_,retained_energy flow ht ⟨hr,hp,hb,hk⟩ c p hs hm⟩
  have he' := p'.energy_limit
  rw [c.coefficient_eq flow] at he'
  exact he'

end DeGregorio.Material
