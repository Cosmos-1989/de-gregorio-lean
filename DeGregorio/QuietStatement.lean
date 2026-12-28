module
public import DeGregorio.QuietSaving

/-! # Continuation in the absence of large ordered pairs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Flat Material


open scoped ContDiff

theorem ordered_pair_criterion (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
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
    (c : ℝ) (hc : w 0 c = 0) (W₀ : ℝ)
    (hq : ∀ s ∈ Ico 0 T, ∀ x ∈ Ioo (X s c) (X s c+2*π), ∀ y ∈ Ioc x (x+π),
      w s x < -W₀ → w s y ≤ W₀) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let k := 10 * (1 + |m|)
    T ≤ 1 / (100 * (1 + m ^ 2)) → 100 * k * T ≤ 1 →
    ∃ M : ℝ, ∀ t ∈ Ico 0 T,
      √((∫ x in (0:ℝ)..2*π, (w t x)^2) +
        ∫ x in (0:ℝ)..2*π, (deriv (deriv (deriv (w t))) x)^2) ≤ M := by
  intro m k hm hk
  have hr : Before w u X T := by
    refine ⟨hT, fun t ht => ?_⟩
    obtain ⟨W,U,Y,hw,hu,hx,pw,pu,hi,ha,he,hf,hh⟩ := h t ht
    exact ⟨W,U,Y,⟨ht.1, fun s hs => ⟨⟨hw,hu,pw,pu,hh s hs,he s hs⟩, hx, hi, hf s hs⟩⟩,
      fun s hs => (ha s hs).1, fun s hs => (ha s hs).2.1, fun s hs => (ha s hs).2.2⟩
  have em : Fourier.mean (w 0) = m := Fourier.mean_integral _
  have ht : Short w T := by unfold Short K; rw [em]; exact ⟨hm,hk⟩
  have b : Restart w u X T c (exp 1) (Fisher.coefficient (w 0) c (supNorm (deriv (w 0)))) :=
    ⟨hr,ht,hc,le_rfl,le_rfl⟩
  exact Closure.quiet_bound b (le_max_left 1 W₀) fun s hs x hx y hy hn =>
    (hq s hs x hx y hy (hn.trans_le (neg_le_neg (le_max_right ..)))).trans (le_max_right ..)

end DeGregorio
