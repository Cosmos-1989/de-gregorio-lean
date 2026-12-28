module
public import DeGregorio.BootstrapGain

/-! # Sublinear same-sign interaction from the flow alone -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Flat Material


open scoped ContDiff

theorem sublinear_same_sign (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, ∃ W U Y : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry W) ∧ ContDiff ℝ ∞ (Function.uncurry U) ∧
      ContDiff ℝ ∞ (Function.uncurry Y) ∧ (∀ s, Function.Periodic (W s) (2 * π)) ∧
      (∀ s, Function.Periodic (U s) (2 * π)) ∧ (∀ x, Y 0 x = x) ∧
      (∀ s ∈ Icc 0 t, W s = w s ∧ U s = u s ∧ Y s = X s) ∧
      (∀ s ∈ Icc 0 t, ∀ x, deriv (fun r => W r x) s + U s x * deriv (W s) x =
        deriv (U s) x * W s x) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ x, deriv (fun v => Y v x) r = U r (Y r x)) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun y => ((deriv (U r) y : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (W r y : ℂ)) n))
    (c K₀ K₁ : ℝ) (hc : w 0 c = 0) (h₀ : exp 1 ≤ K₀)
    (h₁ : Fisher.coefficient (w 0) c (sSup ((fun x => |deriv (w 0) x|) '' Icc 0 (2*π))) ≤ K₁) (z : ℝ)
    (hz : ¬ ∃ M : ℝ, ∀ᶠ y in 𝓝 z, ∀ t ∈ Ico 0 T, |w t (X t y)| ≤ M) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let k := 10 * (1 + |m|)
    T ≤ 1 / (100 * (1 + m ^ 2)) → 100 * k * T ≤ 1 →
    let R := fun t => max (exp 1)
      (sSup ((fun v => Fisher.level (w v) (X v c) K₀ K₁) '' Icc 0 t))
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let A := fun s => ∫ p : ℝ × ℝ, max (w s (X s z+1*p.1) * w s (X s z+(-1)*p.2)) 0 /
      (p.1+p.2)^3 ∂μ
    ∃ D C : ℝ, 1024 ≤ D ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T, D ≤ R t →
      IntervalIntegrable A volume 0 t ∧
        (∫ s in (0:ℝ)..t, A s) ≤ C*(R t^(134/135:ℝ)*(1+log (R t))^50) := by
  intro m k hm hk
  have hr : Before w u X T := by
    refine ⟨hT, fun t ht => ?_⟩
    obtain ⟨W,U,Y,hw,hu,hx,pw,pu,hi,ha,he,hf,hh⟩ := h t ht
    exact ⟨W,U,Y,⟨ht.1, fun s hs => ⟨⟨hw,hu,pw,pu,hh s hs,he s hs⟩, hx, hi, hf s hs⟩⟩,
      fun s hs => (ha s hs).1, fun s hs => (ha s hs).2.1, fun s hs => (ha s hs).2.2⟩
  have em : Fourier.mean (w 0) = m := Fourier.mean_integral _
  have ht : Short w T := by unfold Short K; rw [em]; exact ⟨hm,hk⟩
  exact Crossing.improved_activity (show Restart w u X T c K₀ K₁ from ⟨hr,ht,hc,h₀,h₁⟩) z hz

end DeGregorio
