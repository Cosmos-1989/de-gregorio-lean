module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The full moment and localization estimates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff Classical
namespace DeGregorio

structure SignArc (f : ℝ → ℝ) (a b : ℝ) : Prop where
  length : a < b
  left : f a = 0
  right : f b = 0
  interior : ∀ y ∈ Ioo a b, f y ≠ 0

namespace Fisher

abbrev Arcs (f : ℝ → ℝ) (c : ℝ) :=
  {z : ℝ × ℝ // SignArc f z.1 z.2 ∧ z.1 ∈ Ico c (c+2*π)}

def density (f : ℝ → ℝ) (x : ℝ) := (deriv f x)^2 / |f x|

def remainder (f : ℝ → ℝ) (l r x : ℝ) :=
  density f x - |deriv f l|/(x-l) - |deriv f r|/(r-x)

def part (f : ℝ → ℝ) (l r : ℝ) :=
  (∫ t in l..r, remainder f l r t) + (|deriv f l|+|deriv f r|)*log (r-l)

def information (f : ℝ → ℝ) (c : ℝ) :=
  ∑' z : Arcs f c, part f z.val.1 z.val.2

def entropy (s : ℝ) := s * (1 + |log s|)

def chargeSum (f : ℝ → ℝ) (c : ℝ) :=
  ∑' z : Arcs f c, (entropy |deriv f z.val.1| + entropy |deriv f z.val.2|)

def mass (f : ℝ → ℝ) := 1 + ∫ x in (0:ℝ)..2*π, |f x|

def variation (f : ℝ → ℝ) (l r : ℝ) := ∫ x in l..r, |deriv f x|

def energy (f : ℝ → ℝ) (l r : ℝ) := ∫ x in l..r, (deriv f x)^2

def norm3 (f : ℝ → ℝ) :=
  √((∫ x in (0:ℝ)..2*π, (f x)^2) + energy (deriv (deriv f)) 0 (2*π))

def coefficient (f : ℝ → ℝ) (c S : ℝ) := 1 + 25*chargeSum f c + 4*S

def level (f : ℝ → ℝ) (c K₀ K₁ : ℝ) :=
  1 + mass f + information f c + K₁*log (K₀ + norm3 f)

end Fisher
end DeGregorio

namespace DeGregorio.Crossing

/-- Section 8, short pairs with a bounded endpoint. -/
theorem clipped_estimate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : Fisher.coefficient f c S ≤ K₁)
    {W : ℝ} (hw : 1 ≤ W) :
    let Y := Fisher.level f c K₀ K₁
    let H := fun a b : ℝ => min (max (-a*b) 0) (|a| * W)
    let E := fun r => (∫ x in (0:ℝ)..2*π, H (f x) (f (x+r)) + H (f (x+r)) (f x))/r^3
    IntegrableOn E (Ioc 0 π) ∧ (∫ r in Ioc 0 π, E r) ≤ 64*K₁*Y*W*(1+log Y) := by sorry

end DeGregorio.Crossing

namespace DeGregorio.Crossing

/-- Section 8, the signed source and the full centered forms. -/
theorem full_source {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : Fisher.coefficient f c S ≤ K₁)
    (Z A : Finset ℝ) (a W : ℝ) (hw : 1 ≤ W)
    (hz : ∀ z ∈ Z, f z = 0) (ha : ∀ z ∈ A, f z = 0)
    (h₁ : ∀ x ∈ Ioo a (a+2*π), ∀ y ∈ Ioc x (x+π), f x < -W → W < f y →
      ∃ i ∈ Z, i ∈ Ioo x y)
    (h₂ : ∀ i ∈ Z, ∀ x y, i ∈ Ioo x y → y-x ≤ π → 0 < f x * f y →
      W < |f x| → W < |f y| → ∃ j ∈ A, j ∈ Ioo x y) :
    let Y := Fisher.level f c K₀ K₁
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let p := fun x => max (f x) 0
    let n := fun x => max (-f x) 0
    let I := fun z => ∫ v : ℝ × ℝ, -f (z-v.2)*f (z+v.1)/(v.1+v.2)^3 ∂μ
    let D := fun z => ∫ v : ℝ × ℝ, max (f (z-v.2)*f (z+v.1)) 0/(v.1+v.2)^3 ∂μ
    (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), (n x*p (x+r)-p x*n (x+r))/r^3) ≤
      (∑ z ∈ Z, I z) + (1+(Z.card:ℝ)) *
        (64*K₁*Y*W*(1+log Y) + 2*Fisher.mass f^2 + ∑ z ∈ A, D z) := by sorry

end DeGregorio.Crossing

namespace DeGregorio

/-- Section 8, sublinear same-sign interaction. -/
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
        (∫ s in (0:ℝ)..t, A s) ≤ C*(R t^(134/135:ℝ)*(1+log (R t))^50) := by sorry

end DeGregorio

namespace DeGregorio

/-- Section 8, integrated control of all prescribed active rays. -/
theorem simultaneous_majorant (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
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
    (h₁ : Fisher.coefficient (w 0) c (sSup ((fun x => |deriv (w 0) x|) '' Icc 0 (2*π))) ≤ K₁) (Z : Finset ℝ)
    (hz : ∀ z ∈ Z, ¬ ∃ M : ℝ, ∀ᶠ y in 𝓝 z, ∀ t ∈ Ico 0 T, |w t (X t y)| ≤ M) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let k := 10 * (1 + |m|)
    T ≤ 1 / (100 * (1 + m ^ 2)) → 100 * k * T ≤ 1 →
    let R := fun t => max (exp 1)
      (sSup ((fun v => Fisher.level (w v) (X v c) K₀ K₁) '' Icc 0 t))
    let κ := fun h : ℝ => cosh (h/2)/(4*sinh (h/2)^2)
    let F := fun (z s ε v : ℝ) => (∫ r in (0:ℝ)..exp v, ε*w s (X s z+ε*r))/(exp v)^(3/2:ℝ)
    let E := fun z s ε => (∫⁻ v : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal
      ((F z s ε v-F z s ε y)^2 * κ (v-y))).toReal
    ∃ V : ℝ → ℝ, (∀ t ∈ Ico 0 T, ContinuousOn V (Icc 0 t)) ∧
      (∀ s ∈ Ico 0 T, Fisher.level (w s) (X s c) K₀ K₁ ≤ V s) ∧
      (∀ z ∈ Z, ∀ s ∈ Ico 0 T, ∀ ε, ε = 1 ∨ ε = -1 → E z s ε ≤ V s) ∧
      ∃ D C : ℝ, 1024 ≤ D ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T, D ≤ R t →
        IntervalIntegrable V volume 0 t ∧
        (∫ s in (0:ℝ)..t, V s) ≤ C*(R t*(1+log (R t))^50) := by sorry

end DeGregorio

namespace DeGregorio

/-- Section 9, case without large ordered pairs. -/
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
        ∫ x in (0:ℝ)..2*π, (deriv (deriv (deriv (w t))) x)^2) ≤ M := by sorry

end DeGregorio

namespace DeGregorio

/-- Theorem 1.1 for data of one sign. -/
theorem global_one_sign (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    (hz : ∀ x y, 0 ≤ f x * f y) :
    let solves := fun (w u : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x
    ∃ w u, solves w u ∧ (∀ v r, solves v r → v = w ∧ r = u) ∧
      ∀ T : ℝ, 0 < T →
        let Q := fun s => sSup ((fun x => |deriv (u s) x|) '' Icc 0 (2*π))
        IntervalIntegrable Q volume (-T) T ∧ ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
          √(∑ j ∈ Finset.range 4, ∫ x in (0:ℝ)..2*π, iteratedDeriv j (w s) x ^ 2) +
            (∫ t in -T..T, Q t) ≤ C := by sorry

end DeGregorio

namespace DeGregorio.Closure

/-- Sections 9 and 11, integration of the mixed remainder. -/
theorem remainder_integral (ρ F G : ℝ → ℝ) {T : ℝ}
    (hf : ∃ H B : ℝ, 1024 ≤ H ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ ρ t →
      IntervalIntegrable F volume 0 t ∧
      (∫ s in (0:ℝ)..t, F s) ≤ B*(ρ t^(134/135:ℝ)*(1+log (ρ t))^50))
    (hg : ∃ H B : ℝ, 1024 ≤ H ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ ρ t →
      IntervalIntegrable G volume 0 t ∧
      (∫ s in (0:ℝ)..t, G s) ≤ B*(ρ t*(1+log (ρ t))^50)) :
    let E := fun r s => r^(2/1000:ℝ)*(1+log r)^8*F s +
      r^(-(1/2000):ℝ)*(1+log r)^8*G s
    ∃ H B : ℝ, 1024 ≤ H ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ ρ t →
      IntervalIntegrable (E (ρ t)) volume 0 t ∧
      (∫ s in (0:ℝ)..t, E (ρ t) s) ≤ B*(ρ t^(1999/2000:ℝ)*(1+log (ρ t))^100) := by sorry

end DeGregorio.Closure
