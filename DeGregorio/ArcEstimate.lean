module
public import DeGregorio.MovingInterval

/-! # Estimates (3.3)–(3.4) applied to the periodic equation -/

@[expose] public section
open Set Real MeasureTheory Filter Topology
open scoped ContDiff
namespace DeGregorio.Flat

/-- Conditional expansion estimate on the interval where the two
bootstrap bounds on the transported fields hold. All spatial derivatives
in the conclusion are in the initial label. -/
theorem arc_estimate {a b T C M : ℝ} (hab : a < b) (hl : b - a ≤ 1) (ht : 0 ≤ T)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (w u X : ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hx : ContDiff ℝ ∞ (Function.uncurry X))
    (pw : ∀ t, Function.Periodic (w t) (2 * π)) (pu : ∀ t, Function.Periodic (u t) (2 * π))
    (h₀ : ∀ x, X 0 x = x)
    (he : ∀ t ∈ Icc 0 T, ∀ y, deriv (fun s => w s y) t + u t y * deriv (w t) y =
      deriv (u t) y * w t y)
    (hf : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv (u s) y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w s y : ℂ)) n) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let q := fun s => deriv (u s)
    let J := fun s => deriv (X s)
    T ≤ 1 / (100 * (1 + m ^ 2)) →
    (∀ x ∈ Icc a b, 6 * deriv (deriv (q 0)) x ^ 2 ≤ C ∧
      deriv (w 0) x ^ 2 / 2 - w 0 x * deriv (deriv (w 0)) x ≤ 1 / 100 ∧
      |w 0 x| ≤ M * (b - a) ^ 300) →
    (∀ s ∈ Icc 0 T, ∀ x ∈ Icc a b, 10 * (1 + |m|) ≤ q s (X s x) ∧ |w s (X s x)| ≤ 1) →
    let R := 4 * (1 + C) * (2 * π)
    (∀ x ∈ Icc a b, deriv (deriv (fun y => log (J T y))) x ≤
        C + 93 / 100 * deriv (fun y => log (J T y)) x ^ 2 ∧
      (b - a) ^ 50 * J T x ≤ R ^ 50 ∧ |w T (X T x)| ≤ M * R ^ 50 * (b - a) ^ 250) ∧
    (b - a) ^ 99 * (∫ x in a..b, |deriv (J T) x|) ≤ 4 * (1 + 2 * C) * R ^ 99 := by
  intro m q J hT hi hp
  have hr : RegularFlow w u X T :=
    ⟨ht, fun t h => ⟨⟨hw,hu,pw,pu,hh t h,he t h⟩, hx, h₀, hf t h⟩⟩
  have em : Fourier.mean (w 0) = m := Fourier.mean_integral _
  have hw' : Window w u X a b T :=
    ⟨hr, hab, hl, by rw [em]; exact hT, by
      rw [em]
      exact fun s hs x hx => (hp s hs x hx).1, fun s hs x hx => (hp s hs x hx).2⟩
  have hi' : Initial w u a b C :=
    ⟨hc, fun x hx => (hi x hx).1, fun x hx => (hi x hx).2.1⟩
  exact ⟨fun x h => ⟨hw'.differential hi' x h, hw'.expansion hi' x h,
    hw'.improved hi' hm h (hi x h).2.2⟩, hw'.variation hi'⟩

end DeGregorio.Flat
