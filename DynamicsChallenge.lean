module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth dynamics of the periodic De Gregorio equation

The multiplier is specified at every integer frequency. The transport
equation uses the spatial derivative of a normalized real velocity.
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace DeGregorio

/-- Theorem 1.1, uniqueness of smooth solutions. -/
theorem uniqueness (T : ℝ) (w u v r : ℝ → ℝ → ℝ) :
    let solves := fun (f g : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry f) ∧ ContDiff ℝ ∞ (Function.uncurry g) ∧
      (∀ t, Function.Periodic (f t) (2 * π)) ∧ (∀ t, Function.Periodic (g t) (2 * π)) ∧
      ∀ t ∈ uIcc 0 T, (∫ x in (0 : ℝ)..(2 * π), g t x) = 0 ∧
        (∀ᶠ s in nhds t, ∀ n : ℤ,
          AddCircle.fourierCoeffOn two_pi_pos (fun y => ((deriv (g s) y : ℝ) : ℂ)) n =
          (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
            AddCircle.fourierCoeffOn two_pi_pos (fun y => (f s y : ℂ)) n) ∧
        ∀ x, deriv (fun s => f s x) t + g t x * deriv (f t) x = deriv (g t) x * f t x
    solves w u → solves v r → w 0 = v 0 → w T = v T ∧ u T = r T := by sorry

end DeGregorio

namespace DeGregorio.Pressure

/-- Equation (2.1), material derivative of the strain. -/
theorem strain_evolution (w u : ℝ → ℝ → ℝ) (t x : ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pw : ∀ s, Function.Periodic (w s) (2 * π)) (pu : ∀ s, Function.Periodic (u s) (2 * π))
    (hh : ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv (u s) y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w s y : ℂ)) n)
    (he : ∀ y, deriv (fun s => w s y) t + u t y * deriv (w t) y = deriv (u t) y * w t y) :
    let U := fun n : ℕ => AddCircle.fourierCoeffOn two_pi_pos (fun y => (u t y : ℂ)) n
    let a := fun n : ℕ => (U n).re * cos (n * x) - (U n).im * sin (n * x)
    let b := fun n : ℕ => (U n).re * sin (n * x) + (U n).im * cos (n * x)
    let P := ∑' k : ℕ, 2 * (2 * (k : ℝ) + 1) *
      ((∑' n : ℕ, if k < n then a n else 0) ^ 2 + (∑' n : ℕ, if k < n then b n else 0) ^ 2)
    let q := fun s => deriv (u s)
    let m := 1 / (2 * π) * ∫ y in (0 : ℝ)..(2 * π), w t y
    deriv (fun s => q s x) t + u t x * deriv (q t) x =
      (q t x ^ 2 - w t x ^ 2 + m ^ 2) / 2 - P ∧
    HasDerivAt (fun s => ∫ y in (0 : ℝ)..(2 * π), w s y) 0 t := by sorry

end DeGregorio.Pressure

namespace DeGregorio

/-- Theorem 1.1, a single harmonic and the constant mode. -/
theorem travelling_wave {n : ℕ} (hn : 0 < n) (m A θ : ℝ) :
    let w := fun t x : ℝ => m + A * cos (n * x + (θ - m * t))
    let u := fun t x : ℝ => (-A / n) * cos (n * x + (θ - m * t))
    ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
    (∀ t, Function.Periodic (w t) (2 * π)) ∧ (∀ t, Function.Periodic (u t) (2 * π)) ∧
    (∀ x, w 0 x = m + A * cos (n * x + θ)) ∧
    ∀ t, (∫ x in (0 : ℝ)..(2 * π), u t x) = 0 ∧
      (∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun y => ((deriv (u t) y : ℝ) : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (w t y : ℂ)) k) ∧
      ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x = deriv (u t) x * w t x := by sorry

end DeGregorio

namespace DeGregorio.Flat

/-- Section 3, the differential inequality and estimates on the moving arc. -/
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
    (b - a) ^ 99 * (∫ x in a..b, |deriv (J T) x|) ≤ 4 * (1 + 2 * C) * R ^ 99 := by sorry

end DeGregorio.Flat

namespace DeGregorio.Flat

/-- Lemma 3.1, expansion at a flat label. -/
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
        (b-a)^50 * deriv (X t) x ≤ B ∧ |w t (X t x)| ≤ B * (b-a)^250 := by sorry

end DeGregorio.Flat

namespace DeGregorio

/-- Lemma 4.1, a finite set of isolated expanding zeros. -/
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
        ∀ x ∈ Ioo a b, ∀ t ∈ Ico 0 T, |w t (X t x)| ≤ M := by sorry

end DeGregorio

namespace DeGregorio

/-- Section 4, earlier strain and its integral. -/
theorem past_strain {m a b : ℝ} (Q : ℝ → ℝ) (hab : a ≤ b)
    (ht : b - a ≤ 1 / (100 * (1 + m ^ 2))) (hc : Continuous Q)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt Q d t ∧ d ≤ (Q t ^ 2 + m ^ 2) / 2)
    (hq : 2 < Q b) :
    (∀ v ∈ Icc a b, 1 < Q v ∧
      Q b / (1 + (b-v)*Q b/2) - m^2/2 * (b-v) ≤ Q v ∧
      Q b / (1 + (b-v)*Q b/2) / 2 ≤ Q v) ∧
    2 * log (1 + (b-a)*Q b/2) - m^2*(b-a)^2/4 ≤ ∫ t in a..b, Q t := by sorry

end DeGregorio

namespace DeGregorio.Flux

/-- Section 5, weighted expansion at small separation. -/
theorem crossing_expansion (f g : ℝ → ℝ) {B P : ℝ}
    (hf : Differentiable ℝ f) (hp : Function.Periodic f (2*π))
    (hb : 0 < B) (hl : ∀ x y, |deriv f x - deriv f y| ≤ B * |x-y|)
    (hg : Continuous g) (gp : Function.Periodic g (2*π))
    (gc : ∀ x, |g x| ≤ P) (gl : ∀ x y, |g x - g y| ≤ P * |x-y|) :
    let s := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then |deriv f a| else 0
    let γ := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then max (-deriv f a) 0 else 0
    Summable s ∧ ∑' a, s a ≤ B * (2*π) ∧
      Summable (fun a => g a * γ a ^ 2) ∧
      ∀ r ∈ Ioc (0 : ℝ) (2*π),
        |(∫ x in (0 : ℝ)..2*π, g x * (max (f x) 0 * max (-f (x+r)) 0)) -
          ((∑' a, g a * γ a ^ 2)/6) * r^3| ≤
          P * B^2 * (4*(2*π)+(4+2*π)*(2*π)/6) * r^4 := by sorry

end DeGregorio.Flux

namespace DeGregorio.Flux

/-- Lemma 5.1, existence of the ordered finite part. -/
theorem finite_part (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) :
    let γ := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then max (-deriv f a) 0 else 0
    Summable (fun a => γ a ^ 2) ∧ ∃ E : ℝ,
      Tendsto (fun η => (∫ x in (0 : ℝ)..2*π,
        max (f x) 0 * ∫ r in Ioi η, max (-f (x+r)) 0 / r^4) -
        ((∑' a, γ a ^ 2)/6) * log (1/η)) (𝓝[>] 0) (𝓝 E) := by sorry

end DeGregorio.Flux

namespace DeGregorio.Flux

/-- Section 5, limit of the moving boundary term. -/
theorem moving_boundary (f u : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (pf : Function.Periodic f (2*π)) (pu : Function.Periodic u (2*π)) :
    let γ := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then max (-deriv f a) 0 else 0
    Summable (fun a => deriv u a * γ a ^ 2) ∧
    Tendsto (fun η : ℝ => ∫ x in (0 : ℝ)..2*π,
      max (f x) 0 * max (-f (x+η)) 0 * (u (x+η) - u x) / η^4)
      (𝓝[>] 0) (𝓝 ((∑' a, deriv u a * γ a ^ 2)/6)) := by sorry

end DeGregorio.Flux

namespace DeGregorio.Flux

/-- Section 5, absolute convergence of the interior integral. -/
theorem bracket_integral (f Q : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hc : Continuous Q) {P : ℝ}
    (hb : ∀ x, |Q x| ≤ P)
    (hh : ∀ x y, |x-y| ≤ 1 → |Q x - Q y| ≤ P * √|x-y|) :
    let D := fun x r : ℝ =>
      (Q x + Q (x+r) - 2/r * (∫ b in x..x+r, Q b)) *
        (max (f x) 0 * max (-f (x+r)) 0) / r^4
    Integrable (Function.uncurry D)
      ((volume.restrict (Ioc (0 : ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
    Tendsto (fun a => ∫ x in (0 : ℝ)..2*π, ∫ r in Ioi a, D x r) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..2*π, ∫ r in Ioi (0 : ℝ), D x r)) := by sorry

end DeGregorio.Flux

namespace DeGregorio.Flux

/-- Lemma 5.1, transport identity before the sign decomposition. -/
theorem ordered_transport (v u : ℝ → ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pv : ∀ τ, Function.Periodic (v τ) (2*π)) (pu : ∀ τ, Function.Periodic (u τ) (2*π))
    (hd : ∀ τ ∈ Icc s t, ∀ x, deriv (fun z => v z x) τ + u τ x * deriv (v τ) x =
      deriv (u τ) x * v τ x) :
    let γ := fun τ a : ℝ => if a ∈ Ico 0 (2*π) ∧ v τ a = 0 then max (-deriv (v τ) a) 0 else 0
    let q := fun τ => deriv (u τ)
    let D := fun τ x r : ℝ =>
      (q τ x + q τ (x+r) - 2/r * (∫ b in x..x+r, q τ b)) *
        (max (v τ x) 0 * max (-v τ (x+r)) 0) / r^4
    let L := (∑' a, γ s a ^ 2)/6
    let R := fun τ => 2 * (∫ x in (0 : ℝ)..2*π, ∫ r in Ioi (0 : ℝ), D τ x r) +
      (∑' a, q τ a * γ τ a ^ 2)/6
    ∃ E : ℝ → ℝ, (∀ τ ∈ Icc s t, (∑' a, γ τ a ^ 2)/6 = L ∧
      Tendsto (fun η => (∫ x in (0 : ℝ)..2*π, max (v τ x) 0 *
        ∫ r in Ioi η, max (-v τ (x+r)) 0 / r^4) - L * log (1/η)) (𝓝[>] 0) (𝓝 (E τ))) ∧
      ContinuousOn R (Icc s t) ∧ E t - E s = (∫ τ in s..t, R τ) ∧
      ∀ τ ∈ Ioo s t, HasDerivAt E (R τ) τ := by sorry

end DeGregorio.Flux

namespace DeGregorio.Line

/-- Section 5, periodic Hilbert transform on the universal cover. -/
theorem periodic_hilbert (f : ℝ → ℝ) {P : ℝ} (hc : Continuous f)
    (hp : Function.Periodic f (2*π)) (hP : 0 ≤ P) (hb : ∀ x, |f x| ≤ P)
    (hl : ∀ x y : ℝ, |f x - f y| ≤ P * |x-y|) :
    let realizes := fun g : ℝ → ℝ => Continuous g ∧ Function.Periodic g (2*π) ∧
      ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (g x : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k
    ∃ g : ℝ → ℝ, realizes g ∧ (∀ v, realizes v → v = g) ∧
      (∀ b : ℝ, 0 < b → ∀ x : ℝ,
        |π*g x - ∫ t in (0:ℝ)..b, (f (x-t)-f (x+t))/t| ≤ 2*(2*P*(2*π))/b) ∧
      (∃ C : ℝ, 0 ≤ C ∧ (∀ x, |g x| ≤ C) ∧
        ∀ x y, |x-y| ≤ 1 → |g x - g y| ≤ C * √|x-y|) := by sorry

end DeGregorio.Line
