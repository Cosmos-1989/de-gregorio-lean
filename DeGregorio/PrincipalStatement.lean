module
public import DeGregorio.SourceSign
public import DeGregorio.FisherStrain

/-! # The source decomposition at a fixed observation radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Line


theorem principal_exterior (b v q : ℝ → ℝ) (l P r y : ℝ)
    (hb : Continuous b) (hp : Function.Periodic b (2*π)) (hn : 0 ≤ P)
    (hm : ∀ t, |b t| ≤ P) (hl : ∀ s t, |b s-b t| ≤ P*|s-t|)
    (h₀ : b 0 = 0) (hv : Continuous v) (he : ∀ t ∈ Ioo (0:ℝ) l, v t = b t)
    (hz : ∀ t, l ≤ t → v t = 0) (hr : 0 < r)
    (hq : Continuous q) (ht : Function.Periodic q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (b x : ℂ)) k) :
    let U := fun a => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    let H := fun s => -1/r^2 * (1/(r-s) - 1/r * log (|r-s|/s))
    let K := fun s => (log (1+r/s) - r/(r+s))/r^3
    let F := fun s => v r * (-b (-s)*K s) - v r * ((b s-v s)*H s)
    let Q := fun t => π*q t
    (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => v s * H s) (U a)) →
    Tendsto (fun a => ∫ s in U a, v s * H s) (𝓝[>] 0) (𝓝 y) →
    IntegrableOn F (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), F s) = v r*((Q r-(∫ t in (0:ℝ)..r, Q t)/r)/r^2) + v r*y := by
  intro U H K F Q h₁ h₂
  have ha : Flux.Test b P := ⟨hb,hp,hn,hm,hl⟩
  have hc : Q = transform b := funext (Fisher.transform_eq ha hq ht hh)
  rw [hc]
  exact internal_pole ha h₀ hv he hz hr (y:=y) ⟨h₁,h₂⟩

end DeGregorio.Local
