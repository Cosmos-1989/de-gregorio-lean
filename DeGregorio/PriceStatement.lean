module
public import DeGregorio.RootPrice

/-! # A uniform price for the positive flux over arbitrarily many crossings -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

open scoped ContDiff Classical

theorem positive_flux (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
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
    {m B C R a S K Y P : ℝ} (hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (ht : T ≤ 1 / (100 * (1 + m ^ 2))) (hs : 100 * (10 * (1 + |m|)) * T ≤ 1)
    (ha : 0 < a) (hk : 65536 ≤ C) (hr : 8192*C ≤ R) (hb : 0 < B) (hp : 1 ≤ P)
    (hl : ∀ x y, |deriv (w 0) x-deriv (w 0) y| ≤ B*|x-y|) (hd : 2*B*a ≤ 1)
    (hi : ∀ z, w 0 z = 0 → 2*deriv (u 0) z ^2 ≤ a*C)
    (hS : 1 ≤ S) (hj : ∀ z, w 0 z = 0 → |deriv (w 0) z| ≤ S)
    (hK : 8*S ≤ K)
    (hc : 98304*((2*exp 1)^(5/2:ℝ)*(3*exp 1))*C*(1+log R)^3 ≤ K)
    (hy : K ≤ Y) (hY : K^2*R^2 ≤ Y^5)
    (ha' : ∀ t ∈ Icc 0 T, ∀ z, w 0 z = 0 → deriv (u t) (X t z) ≤ 48*R)
    (hv : ∀ z, w 0 z = 0 → ∀ t ∈ Icc 0 T, ∀ x, 0 < |x-X t z| → |x-X t z| ≤ 1/4 →
      |deriv (u t) x-deriv (u t) (X t z)| ≤ 256*R*|x-X t z| * (1+|log (|x-X t z|)|)) :
    let F := fun t z => max (deriv (u t) (X t z)) 0 *
      (if z ∈ Ico 0 (2*π) ∧ w 0 z = 0 then max (-deriv (w 0) z) 0 else 0)^2
    let A := 48*P + 16*(P*S)^2 + 8*P*S + 2048*P^7*S^6
    ∀ t ∈ Icc 0 T, Summable (F t) ∧
      P * (∑' z, F t z) ≤ (A*Y +
        ((1+(∫ x in (0:ℝ)..2*π, |w t x|))^3 + (Ray.dissipation (w t)).toReal)) * (B*(2*π)) := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  change Fourier.mean (w 0) = m at hm
  subst m
  have p : Flux.Profile (w 0) B :=
    ⟨(contDiff_infty_iff_deriv.mp h.profile_initial.1).1,pw 0,hb,hl⟩
  have cfg : Setup w u X T B C R a S K Y :=
    ⟨h,⟨ht,hs⟩,⟨by linarith,hk,ha⟩,hr,p,hd,hi,hj,hS,hK,hc,hy,hY,ha',hv⟩
  exact fun t ht' => (cfg.shrink ht').sum_price hp

end DeGregorio.Material
