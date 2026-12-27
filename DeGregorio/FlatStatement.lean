module
public import DeGregorio.FlatInterval

/-! # Lemma 3.1 with its quantifiers written in terms of real functions -/

@[expose] public section
open Set Real Filter Topology
open scoped ContDiff
namespace DeGregorio.Flat

/-- Every smooth flow with the prescribed initial fields shares the
same radius and constants. The only conditions imposed along the moving
arc are the strain inequalities on its two bounding trajectories. -/
theorem flat_interval (f q₀ : ℝ → ℝ) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), f x
    let k := 10 * (1 + |m|)
    ∃ L ∈ Ioc (0 : ℝ) 1, ∃ B > 0,
    ∀ (w u X : ℝ → ℝ → ℝ) (T a b z : ℝ),
      ContDiff ℝ ∞ (Function.uncurry w) → ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry X) →
      (∀ t, Function.Periodic (w t) (2 * π)) → (∀ t, Function.Periodic (u t) (2 * π)) →
      w 0 = f → deriv (u 0) = q₀ → (∀ x, X 0 x = x) →
      0 ≤ T → T ≤ 1 / (100 * (1 + m ^ 2)) →
      (∀ t ∈ Icc 0 T, ∀ y, deriv (fun s => w s y) t + u t y * deriv (w t) y =
        deriv (u t) y * w t y) →
      (∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x)) →
      (∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun y => ((deriv (u s) y : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (w s y : ℂ)) n) →
      a < b → b - a ≤ L → z ∈ Icc a b → (∀ n : ℕ, iteratedDeriv n f z = 0) →
      (∀ t ∈ Icc 0 T, 2 * k ≤ deriv (u t) (X t a) ∧ 2 * k ≤ deriv (u t) (X t b)) →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, k ≤ deriv (u t) (X t x) ∧
        (b-a)^50 * deriv (X t) x ≤ B ∧ |w t (X t x)| ≤ B * (b-a)^250 := by
  intro m k
  obtain ⟨L,hL,B,hB,h⟩ := uniform_expansion f q₀
  refine ⟨L,hL,B,hB,?_⟩
  intro w u X T a b z hw hu hx pw pu w₀ hu₀ h₀ ht hT he hf hh hab hl hz hv hp
  have hr : RegularFlow w u X T :=
    ⟨ht, fun t h' => ⟨⟨hw,hu,pw,pu,hh t h',he t h'⟩, hx, h₀, hf t h'⟩⟩
  have em : Fourier.mean (w 0) = m := by rw [w₀, Fourier.mean_integral]
  have ek : K w = k := by rw [K, em]; rfl
  have hs := h hr w₀ hu₀ (by rw [em]; exact hT) hab hl hz (by rw [w₀]; exact hv)
    (by unfold Endpoints; rw [ek]; exact hp)
  unfold Control at hs
  rw [ek] at hs
  exact hs

end DeGregorio.Flat
