module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Material profiles, finite parts and global solutions -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff Classical

namespace DeGregorio.Ray

def k (h : ℝ) := cosh (h/2) / (4 * sinh (h/2)^2)

def D (F : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ∫⁻ v : ℝ, ENNReal.ofReal ((F t - F v)^2 * k (t-v))

def profile (α : ℝ) (n : ℝ → ℝ) (t : ℝ) :=
  (∫ b in (0 : ℝ)..exp t, n b) / (exp t)^α

def incoming (v : ℝ → ℝ) (y : ℝ) :=
  profile (5/2) (fun b => max (v (y-b)) 0)

def outgoing (v : ℝ → ℝ) (x : ℝ) :=
  profile (5/2) (fun b => max (-v (x+b)) 0)

def dissipation (v : ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ y in Ioc (0 : ℝ) (2*π), ENNReal.ofReal (max (-v y) 0) * D (incoming v y)) +
  (∫⁻ x in Ioc (0 : ℝ) (2*π), ENNReal.ofReal (max (v x) 0) * D (outgoing v x))

end DeGregorio.Ray

namespace DeGregorio.Material

/-- Section 6, lower bound for the ordered finite part. -/
theorem negative_flux (w u X : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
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
    (f v : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    (hv : ContDiff ℝ ∞ v) (pv : Function.Periodic v (2*π))
    (h : ∀ y, v (X T y) = f y * deriv (X T) y)
    (R b B : ℝ) (hr : 0 ≤ R) (ht : T ≤ 1) (hp : 0 < b) (hb : b ≤ 1/16)
    (hk : 32768*R*√b ≤ 1) (hB : 0 < B) (hs : 32*B*b ≤ 1)
    (hd : ∀ x y, |deriv f x-deriv f y| ≤ B * |x-y|) :
    let s := fun z => if z ∈ Ico 0 (2*π) ∧ f z = 0 then max (-deriv f z) 0 else 0
    let P := fun η => ∫ x in (0:ℝ)..2*π, max (v x) 0 *
      ∫ r in Ioi η, max (-v (x+r)) 0 / r^4
    let q := fun t z => min (deriv (u t) (X t z)) 0
    let A := ∑' z, s z^2
    (∀ z, 0 < s z → ∀ t ∈ Icc 0 T, ∀ x, 0 < |x-X t z| → |x-X t z| ≤ 1/4 →
      |deriv (u t) x-deriv (u t) (X t z)| ≤ 256*R*|x-X t z| * (1+|log (|x-X t z|)|)) →
    ∃ E : ℝ, Tendsto (fun η => P η - A/6 * log (1/η)) (𝓝[>] 0) (𝓝 E) ∧
      P b + (∫ t in (0:ℝ)..T, (∑' z, q t z * (s z)^2)/6) ≤
        E + ((2-log b)*A + ∑' z, s z)/6 := by sorry

end DeGregorio.Material

namespace DeGregorio.Material

/-- Section 6, mass and dissipation for the true solution. -/
theorem two_fifths (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) (U : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (w u X : ℝ → ℝ → ℝ) (T : ℝ) (_hT : 0 ≤ T)
    (_hw : ContDiff ℝ ∞ (Function.uncurry w)) (_hu : ContDiff ℝ ∞ (Function.uncurry u))
    (_hx : ContDiff ℝ ∞ (Function.uncurry X))
    (_pw : ∀ t, Function.Periodic (w t) (2*π)) (_pu : ∀ t, Function.Periodic (u t) (2*π))
    (_h₀ : ∀ x, X 0 x = x)
    (_he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (_ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (_hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (_hi : w 0 = f) (_hU : ∀ z, w 0 z = 0 → |deriv (u 0) z| ≤ U)
    (m R : ℝ) (_hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (_ht : T ≤ 1/(100*(1+m^2))) (_hs : 100*(10*(1+|m|))*T ≤ 1) (_hr : A ≤ R)
    (_ha' : ∀ t ∈ Icc 0 T, ∀ z, w 0 z = 0 → deriv (u t) (X t z) ≤ 48*R)
    (_hv : ∀ z, w 0 z = 0 → ∀ t ∈ Icc 0 T, ∀ x, 0 < |x-X t z| → |x-X t z| ≤ 1/4 →
      |deriv (u t) x-deriv (u t) (X t z)| ≤ 256*R*|x-X t z| * (1+|log (|x-X t z|)|)),
    let M := fun t => 1 + ∫ x in (0:ℝ)..2*π, |w t x|
    let D := fun t => 1 + (Ray.dissipation (w t)).toReal + M t^3
    let Y := R^(2/5:ℝ) * (1 + log R)^3
    (∀ t ∈ Icc 0 T, M t^2 ≤ A*Y) ∧
    IntervalIntegrable D volume 0 T ∧ (∫ t in (0:ℝ)..T, D t) ≤ A*Y := by sorry

end DeGregorio.Material

namespace DeGregorio.Material

/-- Section 6, linear insertion at an isolated degenerate label. -/
theorem artificial_tube (w u X : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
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
    (z l B K R : ℝ) (hz : w 0 z = 0) (hd : deriv (w 0) z = 0)
    (hl : 0 < l) (hc : 8*l ≤ 1) (hi : ∀ x, |x-z| ≤ 32*l → w 0 x = 0 → x = z)
    (hb : 0 < B) (hp : ∀ x y, |deriv (w 0) x-deriv (w 0) y| ≤ B*|x-y|)
    (hr : 1 ≤ R) (hk : 1 ≤ K) (ha : 128*B*l*R ≤ K) :
    ∃ v : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry v) ∧
      (∀ t, Function.Periodic (v t) (2*π)) ∧ ∀ t ∈ Icc 0 T,
      (∀ x, deriv (fun s => v s x) t + u t x * deriv (v t) x = deriv (u t) x * v t x) ∧
      (∀ x, (if x ∈ Ico 0 (2*π) ∧ v t x = 0 then max (-deriv (v t) x) 0 else 0) =
        if x ∈ Ico 0 (2*π) ∧ w t x = 0 then max (-deriv (w t) x) 0 else 0) ∧
      (let J := deriv (X t) z
       J*l ≤ 1/16 → (∀ s ∈ Icc 0 t, ∀ y, |y-z| ≤ 32*l →
         deriv (X s) z/2 ≤ deriv (X s) y ∧ deriv (X s) y ≤ 2*deriv (X s) z) →
       (∀ r ∈ Icc 0 (J*l/2), r/4 ≤ v t (X t z+r) ∧ v t (X t z-r) ≤ -(r/4)) ∧
       (∀ x, |x-X t z| ≤ 2 → v t x ≠ w t x →
         |x-X t z| ≤ 16*(J*l) ∧ |w t x| ≤ K*|x-X t z| / R)) := by sorry

end DeGregorio.Material

namespace DeGregorio.Material

/-- Section 6, error from the independent source. -/
theorem source_error (w v Q : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (pw : Function.Periodic w (2*π)) (hv : ContDiff ℝ ∞ v)
    (pv : Function.Periodic v (2*π)) (hq : Continuous Q) (pq : Function.Periodic Q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (Q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => ((w x - v x : ℝ) : ℂ)) k)
    (K R : ℝ) (hk : 1 ≤ K) (hr : 1024 ≤ R)
    (hm : ∀ r ∈ Ioc (0:ℝ) 1,
      (∫ x in (0:ℝ)..2*π, max (v x) 0 * max (-v (x+r)) 0) ≤ K*R^2*r^3)
    (ha : ∀ x, |w x-v x| * (1+log R) ≤ K)
    (he : ∀ x y, |x-y| ≤ 1 → |(w x-v x)-(w y-v y)| ≤ K*R*√|x-y|) :
    let ε := ((R^10)⁻¹)^2
    let W := fun x r => (Q x+Q (x+r)-2/r*(∫ b in x..x+r, Q b)) *
      (max (v x) 0 * max (-v (x+r)) 0)/r^4
    let P := ∫ x in (0:ℝ)..2*π, max (v x) 0 * ∫ r in Ioi ε, max (-v (x+r)) 0 / r^4
    Integrable (Function.uncurry W)
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
    |∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), W x r| ≤ 640*K^2 + 160*K*P := by sorry

end DeGregorio.Material

namespace DeGregorio

/-- Section 1, global characteristic lift and finite trajectory consequence of Theorem 1.1. -/
theorem global_characteristics (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) :
    ∃ w u X Y : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      (∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x) ∧
      (∀ t, (∫ x in (0:ℝ)..2*π, w t x) = ∫ x in (0:ℝ)..2*π, f x) ∧
      ContDiff ℝ ∞ (Function.uncurry X) ∧ ContDiff ℝ ∞ (Function.uncurry Y) ∧
      (∀ a, X 0 a = a) ∧ (∀ t a, deriv (fun s => X s a) t = u t (X t a)) ∧
      (∀ t a, X t (a+2*π) = X t a + 2*π ∧ Y t (X t a) = a ∧ X t (Y t a) = a) ∧
      (∀ t a, deriv (X t) a = exp (∫ s in (0:ℝ)..t, deriv (u s) (X s a)) ∧
        0 < deriv (X t) a ∧ w t (X t a) = f a * deriv (X t) a ∧
        (w t (X t a) = 0 ↔ f a = 0) ∧ (f a = 0 → deriv (w t) (X t a) = deriv f a)) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ (N : ℕ) (z : Fin N → ℝ),
        let Q := fun s => sSup ((fun x => |deriv (u s) x|) '' Icc 0 (2*π))
        let A := fun t => ∑ i, |deriv (u t) (X t (z i))|
        IntervalIntegrable Q volume (-T) T ∧ IntervalIntegrable A volume (-T) T ∧
          (∫ t in -T..T, A t) ≤ N * ∫ t in -T..T, Q t := by sorry

theorem smooth_operators (w : ℝ → ℝ → ℝ) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) :
    let H := fun (g : ℝ → ℝ) (x : ℝ) => π⁻¹ * limUnder atTop
      (fun b : ℝ => ∫ r in (0:ℝ)..b, (g (x-r) - g (x+r)) / r)
    let U := fun (g : ℝ → ℝ) (x : ℝ) =>
      (∫ y in (0:ℝ)..x, H g y) - (2*π)⁻¹ * ∫ z in (0:ℝ)..2*π, ∫ y in (0:ℝ)..z, H g y
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => H (w a.1) a.2) ∧
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => U (w a.1) a.2) ∧
    (∀ t x, Tendsto (fun b : ℝ => ∫ r in (0:ℝ)..b, (w t (x-r) - w t (x+r)) / r)
      atTop (𝓝 (π * H (w t) x))) ∧
    (∀ t, Function.Periodic (U (w t)) (2*π) ∧ (∫ x in (0:ℝ)..2*π, U (w t) x) = 0) ∧
    (∀ t x, HasDerivAt (U (w t)) (H (w t) x) x) ∧
    (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos (fun x => (H (w t) x : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) := by sorry

theorem vorticity_regularity (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π)) :
    let H := fun (g : ℝ → ℝ) (x : ℝ) => π⁻¹ * limUnder atTop
      (fun b : ℝ => ∫ r in (0:ℝ)..b, (g (x-r) - g (x+r)) / r)
    let U := fun (g : ℝ → ℝ) (x : ℝ) =>
      (∫ y in (0:ℝ)..x, H g y) - (2*π)⁻¹ * ∫ z in (0:ℝ)..2*π, ∫ y in (0:ℝ)..z, H g y
    let solves := fun w : ℝ → ℝ → ℝ =>
      ContDiff ℝ ∞ (Function.uncurry w) ∧ (∀ t, Function.Periodic (w t) (2*π)) ∧ w 0 = f ∧
      ∀ t x, deriv (fun s => w s x) t + U (w t) x * deriv (w t) x = H (w t) x * w t x
    ∃ w, solves w ∧ (∀ v, solves v → v = w) ∧
      ∀ T : ℝ, 0 < T →
        let Q := fun s => sSup ((fun x => |H (w s) x|) '' Icc 0 (2*π))
        IntervalIntegrable Q volume (-T) T ∧ ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
          (∀ j ∈ Finset.range 4, IntervalIntegrable
            (fun x => iteratedDeriv j (w s) x ^ 2) volume 0 (2*π)) ∧
          √(∑ j ∈ Finset.range 4, ∫ x in (0:ℝ)..2*π, iteratedDeriv j (w s) x ^ 2) +
            (∫ t in -T..T, Q t) ≤ C := by sorry

theorem classical_regularity (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π)) :
    let solves := fun (w u : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry w) ∧
      (∀ t, Differentiable ℝ (u t) ∧ Continuous (deriv (u t))) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x
    ∃ w u, solves w u ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ v r, solves v r → v = w ∧ r = u) ∧
      ∀ T : ℝ, 0 < T →
        let Q := fun s => sSup ((fun x => |deriv (u s) x|) '' Icc 0 (2*π))
        IntervalIntegrable Q volume (-T) T ∧ ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
          √(∑ j ∈ Finset.range 4, ∫ x in (0:ℝ)..2*π, iteratedDeriv j (w s) x ^ 2) +
            (∫ t in -T..T, Q t) ≤ C := by sorry

/-- The oscillatory example in Section 1 has infinitely many simple zeros
converging to a flat zero. Both properties persist under the global flow. -/
theorem oscillatory_solution :
    let f := fun x : ℝ =>
      if cos x = 1 then 0 else (2 + sin x) * exp (-1 / (1 - cos x)) * sin (cot (x/2))
    let z := fun n : ℕ => π - 2 * arctan (n*π)
    ContDiff ℝ ∞ f ∧ Function.Periodic f (2*π) ∧ (∀ k, iteratedDeriv k f 0 = 0) ∧
    StrictAnti z ∧ Tendsto z atTop (𝓝 0) ∧
    (∀ n : ℕ, 0 < n → z n ∈ Ioo 0 π ∧ cot (z n/2) = n*π ∧ f (z n) = 0 ∧ deriv f (z n) ≠ 0) ∧
    ∃ w u X : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      (∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x) ∧
      ContDiff ℝ ∞ (Function.uncurry X) ∧ (∀ a, X 0 a = a) ∧
      (∀ t a, deriv (fun s => X s a) t = u t (X t a)) ∧
      ∀ t, StrictMono (X t) ∧ (∀ a, X t (a+2*π) = X t a + 2*π) ∧
        StrictAnti (fun n => X t (z n)) ∧ Tendsto (fun n => X t (z n)) atTop (𝓝 (X t 0)) ∧
        (∀ k, iteratedDeriv k (w t) (X t 0) = 0) ∧
        ∀ n : ℕ, 0 < n → w t (X t (z n)) = 0 ∧
          deriv (w t) (X t (z n)) = deriv f (z n) ∧ deriv (w t) (X t (z n)) ≠ 0 := by sorry

/-- Compare any smooth solution defined on an open time interval with
the global solution, both for free translations and in two fixed gauges. -/
theorem global_extension (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π)) :
    let solves := fun (J : Set ℝ) (v r : ℝ → ℝ → ℝ) =>
      ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (J ×ˢ univ) ∧
      (∀ t ∈ J, Function.Periodic (v t) (2*π)) ∧ (∀ t ∈ J, Function.Periodic (r t) (2*π)) ∧
      v 0 = f ∧
      (∀ t ∈ J, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (r t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (v t x : ℂ)) n) ∧
      ∀ t ∈ J, ∀ x, deriv (fun s => v s x) t + r t x*deriv (v t) x = deriv (r t) x*v t x
    let M := fun (r : ℝ → ℝ → ℝ) (t : ℝ) => (2*π)⁻¹ * ∫ x in (0:ℝ)..2*π, r t x
    ∃ w u, solves univ w u ∧ (∀ t, M u t = 0) ∧
      (∀ J : Set ℝ, IsOpen J → OrdConnected J → 0 ∈ J → ∀ v r, solves J v r →
        (∀ t ∈ J, IntervalIntegrable (M r) volume 0 t ∧
          ∀ x, v t x = w t (x - ∫ s in (0:ℝ)..t, M r s) ∧
            r t x = u t (x - ∫ s in (0:ℝ)..t, M r s) + M r t) ∧
        ((∀ t ∈ J, M r t = 0) → EqOn v w J ∧ EqOn r u J)) ∧
      ∀ a : ℝ, ∃ W U, solves univ W U ∧ (∀ t, U t a = 0) ∧
        ∀ J : Set ℝ, IsOpen J → OrdConnected J → 0 ∈ J → ∀ v r, solves J v r →
          (∀ t ∈ J, r t a = 0) → EqOn v W J ∧ EqOn r U J := by sorry

end DeGregorio
