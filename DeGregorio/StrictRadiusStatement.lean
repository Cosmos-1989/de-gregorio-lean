module
public import DeGregorio.StrictTrigger

/-! # Lemma 6.2 with the strict tests and the original transfer constant -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow


open scoped ContDiff

theorem physical_radius (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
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
    (hq : ∀ s ∈ Icc 0 T, 0 ≤ deriv (u s) (X s c))
    (h A cap : ℝ) (hs : 0 < h) (hl : h ≤ cap) (ha : h / deriv (X T) c ≤ A)
    (hg : ∀ y, |X T y-X T c| ≤ h →
      (∫ s in (0:ℝ)..T, |deriv (u s) (X s y)-deriv (u s) (X s c)|) ≤ log (5/4)) :
    let J := fun t => deriv (X t)
    let test := fun m : ℕ => ∀ t ∈ Icc 0 T,
      J t c * (A/2^m) < cap ∧ ∀ b, |b-c| ≤ 32*(A/2^m) →
        |log (J t b / J t c)| < log 2
    ∃ n : ℕ, IsLeast {m : ℕ | test m} n ∧ h/200 ≤ J T c * (A/2^n) := by
  have f : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  exact strict_radius f hq hs hl ha hg

end DeGregorio.Material
