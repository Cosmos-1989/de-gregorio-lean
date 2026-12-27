module
public import DeGregorio.MomentValue

/-! # The full signed moment and its material derivative in Lemma 7.1 -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff Classical
namespace DeGregorio.Moment

theorem signed_limit {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (z : ℝ) :
    (∀ a : ℝ, 0 < a → IntegrableOn (fun x => Real.sign x * f (z+x) / x^2) {x | a < |x|}) ∧
    ∃ B : ℝ, Tendsto (fun a => (∫ x in {x | a < |x|}, Real.sign x * f (z+x) / x^2)
      - 2 * deriv f z * log (1/a)) (𝓝[>] 0) (𝓝 B) :=
  ⟨fun _ ha => (signed_integral ⟨hf,hp⟩ z ha).1, value f z, value_limit ⟨hf,hp⟩ z⟩

theorem value_deriv {w u X : Field} {t a : ℝ} (h : FlowAt w u X t) (ha : w t (X t a) = 0) :
    HasDerivAt (fun s => value (w s) (X s a))
      (2 * deriv (w t) (X t a) * deriv (u t) (X t a) +
        2 * ∫ x, bracket (w t) (u t) (X t a) x) t := by
  refine ((moving_deriv h right ha).fun_add (moving_deriv h left ha)).congr_deriv ?_
  rw [← (bracket_int ⟨h.hw.space t,h.pw t⟩ ⟨h.hu.space t,h.pu t⟩ ha).2]
  ring

theorem moment_identity (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hx : ContDiff ℝ ∞ (Function.uncurry X))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    (h₀ : ∀ x, X 0 x = x) (hc : w 0 c = 0)
    (he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n) :
    let b := fun t => X t c
    let B := fun t => limUnder (𝓝[>] (0:ℝ)) (fun a =>
      (∫ x in {x | a < |x|}, Real.sign x * w t (b t+x) / x^2)
        - 2 * deriv (w t) (b t) * log (1/a))
    let j := fun t x => Real.sign x * w t (b t+x) / x^2 *
      (deriv (u t) (b t+x) - (u t (b t+x)-u t (b t))/x)
    ∀ t ∈ Icc 0 T, Integrable (j t) ∧ HasDerivAt B
      (2 * deriv (w t) (b t) * deriv (u t) (b t) + 2 * ∫ x, j t x) t := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  intro b B j t ht
  have hz := ((h.shrink ht).zero_iff c).mpr hc
  have hh' := h.holds t ht
  refine ⟨(bracket_int ⟨hh'.hw.space t,pw t⟩ ⟨hh'.hu.space t,pu t⟩ hz).1,?_⟩
  have hb : B = fun s => value (w s) (X s c) :=
    funext fun s => limit_eq ⟨hh'.hw.space s,pw s⟩ (X s c)
  rw [hb]
  exact value_deriv hh' hz

end DeGregorio.Moment
