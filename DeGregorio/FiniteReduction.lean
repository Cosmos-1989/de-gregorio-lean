module
public import DeGregorio.Active

/-! # Lemma 4.1 in terms of smooth representatives on compact subintervals -/

@[expose] public section
open Real Set Filter Topology
open scoped ContDiff
namespace DeGregorio
open Flat

/-- A finite set of isolated zeros, represented in one half-open period.
A single bound holds simultaneously on all arcs whose endpoints avoid
the periodic lift of that set, throughout the half-open time interval. -/
theorem finite_reduction (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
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
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (W r y : ℂ)) n)) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let k := 10 * (1 + |m|)
    T ≤ 1 / (100 * (1 + m ^ 2)) → 100 * k * T ≤ 1 →
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ Ico 0 (2 * π) ∧
      let E := {x : ℝ | ∃ n : ℤ, x - n • (2 * π) ∈ S}
      (∀ x ∈ E, w 0 x = 0 ∧ (∀ᶠ y in 𝓝 x, w 0 y = 0 → y = x) ∧
        ∀ t ∈ Ico 0 T, 2 * k < deriv (u t) (X t x)) ∧
      ∃ M : ℝ, ∀ a b : ℝ, a < b → w 0 a = 0 → w 0 b = 0 →
        (∀ x ∈ Ioo a b, w 0 x ≠ 0) → a ∉ E → b ∉ E →
        ∀ x ∈ Ioo a b, ∀ t ∈ Ico 0 T, |w t (X t x)| ≤ M := by
  intro m k hm hk
  have hr : Before w u X T := by
    refine ⟨hT, fun t ht => ?_⟩
    obtain ⟨W,U,Y,hw,hu,hx,pw,pu,hi,ha,he,hf,hh⟩ := h t ht
    exact ⟨W,U,Y,⟨ht.1, fun s hs => ⟨⟨hw,hu,pw,pu,hh s hs,he s hs⟩, hx, hi, hf s hs⟩⟩,
      fun s hs => (ha s hs).1, fun s hs => (ha s hs).2.1, fun s hs => (ha s hs).2.2⟩
  have em : Fourier.mean (w 0) = m := Fourier.mean_integral _
  have ht : Short w T := by unfold Short K; rw [em]; exact ⟨hm,hk⟩
  obtain ⟨S,hs,hs',hE,M,hM⟩ := hr.reduction ht
  refine ⟨S,hs,hs',?_,M,?_⟩
  · intro x hx
    obtain ⟨⟨hz,hi⟩,he⟩ := hE x hx
    rw [K, em] at he
    exact ⟨hz,hi,he⟩
  · intro a b hab ha hb hi he hf x hx
    exact hM x ⟨a,b,⟨hab,ha,hb,hi⟩,he,hf,hx⟩

end DeGregorio
